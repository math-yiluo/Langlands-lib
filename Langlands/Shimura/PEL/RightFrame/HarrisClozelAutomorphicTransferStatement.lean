import Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement
import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms

/-! # Clozel's automorphic similitude transfer

The automorphic part of Clozel's transfer for the Harris division datum: from a closed
irreducible summand `T` of the `L²` of the division group, matched with a cuspidal
realization of `GL_{r+1}` at all finite places and at infinity and stable under
`x ↦ σ(x)⁻¹`, stable descent to the unitary group (Clozel 1991, Proposition 4.11), the
passage to the similitude group (Lemma 5.6, §5.2–5.3), the cohomological nonvanishing
((5.18)) and the unramified comparison ((5.17), (5.24)–(5.31)) give a finite part `π_f` and
a coefficient system `ρ` with the output `RightFrame.IsClozelSimilitudeTransfer` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`, whose matching
uses the right-frame Kottwitz polynomial `IsKottwitzFramePolynomial` of the ordinary
component), a nonzero vector of `π_f` fixed by the level of a small level `U`, and the
embedding and cohomology condition `IsCohomologicalAutomorphicFinitePart` in degree `r` with
coefficients `ρ`. Together these say that `π_f` is the finite part of an automorphic
representation of the similitude group with nonzero `(𝔤, K_∞)`-cohomology in degree `r`. The hypotheses are those of
`ClozelStableDescentOccurrenceStatement` that do not involve the tower. The statement is not
proved here. See `HarrisClozelAutomorphicTransferStatement.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.FiniteUnitary (IsSplitPlace IsDivisionAbove IsQuasiSplitAt)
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
/-- **Clozel's automorphic similitude transfer** (Clozel 1991, Proposition 4.11, Lemma 5.6,
(5.17)–(5.18), (5.24)–(5.31) and §5.3), on the division datum `D` and the Harris charts `C`.
Under the hypotheses of `ClozelStableDescentOccurrenceStatement` that do not involve the
tower: `D` is a division algebra, `3 ≤ r + 1` or there is a real place other than
`C.distinguished`, `v₀` is a finite place of `E` split in `F` above which the algebra is
divided and `D` is quasi-split at the other finite places; `S` is a cuspidal realization of
`GL_{r+1}` over `F` of regular highest weight with conjugate self-dual class, `P` a
presentation of `S` with irreducible admissible local components, `χ` a unitary central
character of `S` with the unitary form `b` computing the band inner product, and `w` a place
of `F` above `v₀` with conjugate `w̄`; `T` is a closed irreducible summand of the `L²` of the
division group with the output of the global Jacquet–Langlands transfer of `S` that is stable
under the involution `x ↦ σ(x)⁻¹`. Then there are a number field `K` with `j : K → ℂ`, a
finite part `π_f` over `K`, a coefficient system `ρ` over `K` and a small level `U` such that
`RightFrame.IsClozelSimilitudeTransfer D C S.isoClass j π_f ρ U` (right-frame Kottwitz
polynomial) holds, some nonzero vector of `π_f` is
fixed by the level `(inverseOpposite U.obj).subgroup` of `U`, and
`IsCohomologicalAutomorphicFinitePart D C j π_f ρ r` holds. The statement is not proved
here. -/
def ClozelAutomorphicSimilitudeTransferStatement : Prop :=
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
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
        (V : Type) (_ : AddCommGroup V) (_ : Module K V)
        (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
        (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module.Finite K W)
        (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
        (U : SmallCMLevel D),
        IsClozelSimilitudeTransfer D C S.isoClass j πf ρ U ∧
          (∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, πf g v = v) ∧
          D.IsCohomologicalAutomorphicFinitePart C j πf ρ r

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
