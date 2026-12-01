import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement
import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement
import Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement

/-! # Stable descent, the similitude extension and the middle-degree occurrence

The cohomological part of Clozel's transfer for the Harris division datum, with the
output of the global Jacquet–Langlands transfer and its stability under the involution
as hypotheses: from a closed irreducible summand `T` of the `L²` of the division group,
matched with a cuspidal realization of `GL_{r+1}` at all finite places and at infinity
and stable under `x ↦ σ(x)⁻¹`, stable descent to the unitary group (Clozel 1991,
Proposition 4.11), the passage to the similitude group (Lemma 5.6, §5.2–5.3: a
representation of the similitude group whose restriction to the unitary group contains
the descended one), the cohomological nonvanishing ((5.18)) and the unramified
comparison ((5.17), (5.24)–(5.31)) give a
finite part `π_f` and a coefficient system `ρ` with the output `IsClozelSimilitudeTransfer`,
and Kottwitz's description of the cohomology (Kottwitz 1992, printed pp. 655 and 658)
gives the occurrence of `π_f` in the middle degree. The statement is not proved here.
See `HarrisClozelStableDescentStatement.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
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

variable
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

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
/-- **Stable descent with the middle-degree occurrence** (Clozel 1991, Proposition 4.11,
Lemma 5.6, (5.17)–(5.18), (5.24)–(5.31) and §5.3; Kottwitz 1992, printed pp. 655 and
658), on the division datum `D` and the Harris charts `C`. Under the hypotheses of
`ClozelMiddleDegreeOccurrenceStatement` on `D` and the place `v₀`, let `S` be a cuspidal
realization of `GL_{r+1}` over `F` of regular highest weight with conjugate self-dual
class, `P` a presentation of `S` with irreducible admissible local components, `χ` a
unitary central character of `S` with the unitary form `b` computing the band inner
product, and `w` a place of `F` above `v₀` with conjugate `w̄`. Let `T` be a closed
irreducible summand of the `L²` of the division group with the output of the global
Jacquet–Langlands transfer of `S` (irreducible admissible constituents at every finite
place, the division local transfer at `w` and `w̄`, the split local transfer elsewhere,
and the infinite transfer from the completion of `S`) that is stable under the
involution `x ↦ σ(x)⁻¹`. Then there are a number field `K` with `j : K → ℂ`, a finite
part `π_f`, a coefficient system `ρ` and a small level `U` with the transfer output
`IsClozelSimilitudeTransfer` for the class of `S` and the occurrence of `π_f` in the
middle degree (`CMHarrisMiddleDegreeOccurs`). The statement is not proved here. -/
def ClozelStableDescentOccurrenceStatement : Prop :=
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
          CMHarrisMiddleDegreeOccurs.{wS, wR} D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q existence geometry hRigid ρ πf U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
