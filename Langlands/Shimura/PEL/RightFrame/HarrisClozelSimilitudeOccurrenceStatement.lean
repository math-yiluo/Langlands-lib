import Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentStatement
import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.Unitary.ClozelCMScalarPoints
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Shimura.Coefficients.RegularHighestWeight
import Langlands.Global.Arithmetic.HarrisSetup
import Langlands.Representation.Category.Basic

/-! # Rational cohomological similitude occurrence attached to a unitary summand

Let `D` be a division datum of rank `n = r + 1` over the CM field `F` with Harris charts `C`,
`G` its similitude group and `G₀ = D.rationalUnitaryGroupScheme` its unitary group. This file
states `ClozelSimilitudeOccurrenceStatement`: a closed irreducible summand `T₀` of the `L²` of
`G₀` whose archimedean component is cohomological for every coefficient system of Clozel of a
regular weight `wt` (the property supplied by clause (ii) of
`RightFrame.ClozelUnitaryDescentStatement`) gives an automorphic representation of the
similitude group with a cohomological finite part `π_f` over a number field `K`, a coefficient
system `ρ` over `K` of regular highest weight, an algebraic central character on the scalars
of the imaginary quadratic field `L`, and, at every prime `p`, a nonzero `G₀(ℚ_p)`-equivariant
map from every local factor of `π_f` at `p` to `T₀`.

This is the passage from the unitary group to the similitude group in Clozel's argument
(*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), Lemma 5.6 and (5.18) in §5.2 and the modification of
§5.3), together with the rationality of the finite part (Clozel, *Motifs et formes
automorphes*, 1990, Proposition 3.16). The file states the result and does not prove it.
See `HarrisClozelSimilitudeOccurrenceStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

attribute [local instance 100] LieRing.ofAssociativeRing

open NumberField _root_.Algebra
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified (LocalPoints)
open Langlands.Automorphic
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

open scoped Classical in
set_option maxHeartbeats 600000 in
/-- **Rational cohomological similitude occurrence attached to a unitary summand** (Clozel 1991,
Lemma 5.6 and (5.18) in §5.2, §5.3; Clozel 1990, Proposition 3.16), on the division datum `D`
with Harris charts `C`, `3 ≤ r + 1` or a real place other than `C.distinguished`. Let `T₀` be a
closed irreducible subrepresentation of the `L²` of `G₀(ℚ)\G₀(𝔸)` and `wt` a regular weight
such that for every coefficient system `(ξK, ξ)` of Clozel for `wt` (`C.IsClozelCoefficient`)
`T₀` contains at the archimedean place an irreducible `(𝔤, K₀,∞)`-module `(ρ, π)` of
`harrisUnitaryPair` (`IsUnitaryArchimedeanEmbedding`) with `H^i(𝔤, K₀,∞; π ⊗ ξ) ≠ 0` for some
`i`. Then there are a number field `K` with `j : K → ℂ`, a representation `π_f` of the finite
adelic points of the similitude group over `K` and an algebraic representation `ρ` over `K`
such that:

* `π_f` is admissible and `ℂ ⊗_{K,j} π_f` is irreducible;
* `ρ` is irreducible over `K̄` and of regular highest weight;
* `IsCohomologicalAutomorphicFinitePart D C j π_f ρ r`;
* there is an algebraic Hecke character `ω` of `L` such that the scalar `y ∈ L_u^×` at a
  finite place `u` of `L` (through `D.clozelCMScalarIdeles L`) acts on `ℂ ⊗_{K,j} π_f` by
  `ω_u(y)`;
* for every prime `p` and every factorization `π_f ≅ π_p ⊗ π^p` along
  `G(𝔸_f) ≅ G(ℚ_p) × G(𝔸_f^p)`, there is a nonzero `G₀(ℚ_p)`-equivariant map from
  `ℂ ⊗_{K,j} π_p`, restricted along `D.unitaryLocalInclusion`, to `T₀` at the place `p`.

The statement is not proved here. -/
def ClozelSimilitudeOccurrenceStatement : Prop :=
  D.IsDivision →
  (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀)),
    IsClosedIrreducible T₀ →
  ∀ wt : ArchimedeanGL.EmbeddingIndex F → Fin (r + 1) → ℤ, (∀ i, StrictAnti (wt i)) →
    (∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        (ξK : Representation ℂ
          (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary W)
        (ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W),
        C.IsClozelCoefficient wt ξK ξ →
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
          (ρ : Representation ℂ (harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished) V)
          (π : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
          (emb : V →ₗ[ℂ] MeasureTheory.Lp ℂ 2
            (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
          (harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
          Langlands.Archimedean.IsIrreducibleGKModule ρ π ∧
          D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb ∧
          ∃ i : ℕ, Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i)) →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (V : Type) (_ : AddCommGroup V) (_ : Module K V)
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module.Finite K W)
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
    letI : Algebra K ℂ := j.toAlgebra
    Langlands.IsAdmissible πf ∧
    Representation.IsIrreducible ((Module.End.baseChangeHom K ℂ V).toMonoidHom.comp πf) ∧
    Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))) ∧
    Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ ∧
    D.IsCohomologicalAutomorphicFinitePart C j πf ρ r ∧
    (∃ ω : HeckeCharacter L, Harris.IsAlgebraic ω ∧
      ∀ (u : Langlands.Global.FinitePlace L) (y : (FiniteCompletion L u)ˣ) (v : V),
        (1 : ℂ) ⊗ₜ[K] πf (D.adelicPointsContinuousEquiv
            (D.clozelCMScalarIdeles L (finiteIdeleInclusion L u y))).2 v =
          ((ω.finiteComponent u y : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[K] v)) ∧
    ∀ (p : ℕ) [Fact p.Prime]
      (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
      (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p)),
      Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p
              (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom)))) →
      ∃ f : Representation.IntertwiningMap
          ((((Module.End.baseChangeHom K ℂ πp).toMonoidHom.comp πp.representation).comp
            (D.unitaryLocalInclusion (rationalPrimePlace p)) :
              Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme
                (.inr (rationalPrimePlace p))) (ℂ ⊗[K] πp)))
          (T₀.toRepresentation.comp (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme
            (.inr (rationalPrimePlace p)))), f ≠ 0

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
