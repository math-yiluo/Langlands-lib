import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement
import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement
import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.FiniteModels
import Langlands.Representation.Archimedean.GKModule
import Langlands.Automorphic.RegularHighestWeight

/-! # Clozel's stable descent to the unitary group of the Harris division datum

The statement of Clozel 1991, Proposition 4.11, for the division datum `D` and the Harris
charts `C`: a closed irreducible summand `T` of the `L²` of the division group, matched with a
cuspidal realization `S` of `GL_{r+1}` over the CM field and stable under the involution
`x ↦ σ(x)⁻¹`, descends to a closed irreducible summand `T₀` of the `L²` of the unitary group
`G₀ = D.rationalUnitaryGroupScheme`. At almost every prime, for the hyperspecial subgroup of a
chart attached to a given level, `T₀` contains an unramified representation associated by base
change to the local components of `S`; and at the archimedean place `T₀` contains an irreducible
`(𝔤, K₀,∞)`-module with nonzero cohomology in Clozel's coefficient system. The statement is not
proved here. See `HarrisClozelUnitaryDescentStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped TensorProduct Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

attribute [local instance 100] LieRing.ofAssociativeRing

open NumberField _root_.Algebra
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.FiniteUnitary (IsSplitPlace IsDivisionAbove IsQuasiSplitAt)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart)
open Langlands.Automorphic
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.HarrisClozel (divisionGroup IsClosedIrreducible IsDivisionLocalTransfer
  IsSplitLocalTransfer IsInfiniteTransfer IsInvolutionStable)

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

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization F m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace F} (π : LocalRealization F m p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
/-- **Clozel's stable descent to the unitary group** (Clozel 1991, Proposition 4.11), on the
division datum `D` and the Harris charts `C`. The hypotheses are those of
`ClozelStableDescentOccurrenceStatement` that do not concern the Shimura varieties: `D` is a
division algebra, `3 ≤ n` or there is a real place other than the distinguished one, `v₀` is a
finite place of `E` split in `F` above which the algebra is divided and `D` is quasi-split at
the other finite places of `E`, `S` is a cuspidal realization of `GL_n` over `F` (`n = r + 1`)
of regular highest weight with conjugate self-dual class and a presentation `P` with
irreducible admissible local components, `χ` and `b` are a unitary central character of `S` and
a unitary form computing the band inner product, `w` is a place of `F` above `v₀`, and `T` is a
closed irreducible summand of the `L²` of the division group with the output of the global
Jacquet–Langlands transfer of `S` that is stable under the involution `x ↦ σ(x)⁻¹`. Then for
every hypothesis `hG₀` that the unitary group `G₀` is connected reductive, there is a closed
irreducible subrepresentation `T₀` of the `L²` of `G₀(ℚ)\G₀(𝔸)` such that:

* (i) for every compact open subgroup `Kf` of the finite adelic points of the similitude group
  there is a finite set `S₀` of primes such that, at every prime `p ∉ S₀` at which `F` is
  unramified and for every standard unramified chart `ch` at `p` whose level is the
  `p`-component of `Kf`, `T₀` contains an irreducible admissible representation `τ_p` of
  `G₀(ℚ_p)` that is unramified for `unitaryLevel ch` and associated by base change to the local
  components of `P` at the places of `F` above `p` (`IsUnramifiedBaseChange`);
* (ii) for every regular highest weight `μ` of the infinitesimal character of `S` and every
  coefficient system `(ξK, ξ)` of Clozel for `μ` and `C` (`IsClozelCoefficient`), `T₀` contains
  at the archimedean place an irreducible `(𝔤, K₀,∞)`-module `(ρ, π)`
  (`IsUnitaryArchimedeanEmbedding`) with `H^i(𝔤, K₀,∞; π ⊗ ξ) ≠ 0` for some `i`.

The statement is not proved here. -/
def ClozelUnitaryDescentStatement : Prop :=
  ∀ [CompactSpace (AdeleQuotient F)] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)],
  D.IsDivision →
  (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ v₀ : Langlands.Global.FinitePlace E, IsSplitPlace E F v₀ →
    IsDivisionAbove (K := F) (A := A) v₀ →
    (∀ v : Langlands.Global.FinitePlace E, v ≠ v₀ →
      IsQuasiSplitAt D.toSecondKindInvolution (r + 1) v) →
  ∀ (S : CuspidalOperatorRealization F r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (w : Langlands.Global.FinitePlace F),
    w.asIdeal.LiesOver v₀.asIdeal →
    S.isoClass.HasRegularHighestWeight → S.isoClass.IsConjugateSelfDual →
    (∀ p : Langlands.Global.FinitePlace F,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible) →
  ∀ (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b),
    letI : FiniteDimensional F A := D.finite
    let G := divisionGroup (E := F) (A := A)
    let w' := Langlands.Global.Harris.conjPlace F w
    ∀ (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
      (T : Subrepresentation (canonicalL2RightAction F G hCST hG)),
      IsClosedIrreducible T →
      (∀ p : Langlands.Global.FinitePlace F,
        let πp := P.localComponent p
        ∃ (Y : ModuleCat ℂ) (τp : Representation ℂ (PlaceGroupPoints F G (.inr p)) Y),
          τp.IsIrreducible ∧ Langlands.IsAdmissible τp ∧
          (∃ f : τp.IntertwiningMap
              (T.toRepresentation.comp (AdelicGroupPoints.ofPlace F G (.inr p))),
            Function.Injective f) ∧
          ((p = w ∨ p = w') → IsDivisionLocalTransfer (A := A) p
            (ModuleCat.of ℂ πp.Space) πp.representation Y τp) ∧
          (p ≠ w → p ≠ w' → IsSplitLocalTransfer (A := A) p
            (ModuleCat.of ℂ πp.Space) πp.representation Y τp)) →
      IsInfiniteTransfer (A := A)
        (OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb).action T.toRepresentation →
      IsInvolutionStable D T.toRepresentation →
    ∀ hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme,
    ∃ T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀),
      IsClosedIrreducible T₀ ∧
      (∀ Kf : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
        ∃ S₀ : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S₀ →
          KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p) F →
          ∀ ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1),
          (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p),
            Kf.subgroup.map
                (D.rationalInvolution.finiteAdelicPointsSplit p
                  (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
              (ch.level.comap (D.rationalInvolution.dividingLocalMap p
                ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod
                Kaway) →
          ∃ (Y : ModuleCat.{0} ℂ) (τp : Representation ℂ
              (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))) Y),
            τp.IsIrreducible ∧ Langlands.IsAdmissible τp ∧
            (∃ f : τp.IntertwiningMap (T₀.toRepresentation.comp
                (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme
                  (.inr (rationalPrimePlace p)))),
              Function.Injective f) ∧
            CentralSimpleUnitaryData.IsUnramifiedBaseChange ch τp
              (fun u => P.localComponent u.1)) ∧
      (∀ (wt : ArchimedeanGL.EmbeddingIndex F → Fin (r + 1) → ℤ)
          (χInf : ArchimedeanGL.EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ),
        (∀ j, StrictAnti (wt j)) →
        ArchimedeanGL.IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) χInf →
        S.realization.HasInfinitesimalCharacter χInf →
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          (ξK : Representation ℂ
            (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary W)
          (ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W),
          C.IsClozelCoefficient wt ξK ξ →
          ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
            (ρ : Representation ℂ (harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished) V)
            (π : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
            (emb : V →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
            (harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
            Langlands.Archimedean.IsIrreducibleGKModule ρ π ∧
            D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb ∧
            ∃ i : ℕ, Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
