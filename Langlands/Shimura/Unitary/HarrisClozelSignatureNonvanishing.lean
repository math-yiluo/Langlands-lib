import Langlands.Shimura.Unitary.HarrisClozelSignatureDetection
import Langlands.Shimura.Unitary.HarrisClozelComplexProductTrace
import Langlands.Shimura.Unitary.HarrisClozelSpectralDetection
import Langlands.Shimura.Unitary.HarrisClozelSignatureTests

/-! # Nonvanishing of the twisted signature test over the real subfield -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 350000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField
open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.Shimura.ClozelRealPlace Langlands.Global.CMConjugation
open Langlands.Automorphic.OperatorDeterminantSlice
open scoped Classical

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)
local notation "Inf" => InfiniteAdelicGroupPoints E Ge

local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)
variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  (hΦ : IsCMSection E F Φ)


attribute [local instance] complexGroup_borelSpace
attribute [local instance] complexGroup_locallyCompactSpace complexGroup_secondCountableTopology
private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable (μG : (E →+* ℝ) → Measure (ComplexGroup (r+1)))

open HarrisClozelArchimedeanTests
attribute [local instance] subgroupBorelSpace' subgroupSecondCountable'
variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]

/-- The product of twisted tests as a function on the regrouped infinite group. -/
def realBaseSignatureTest (f : (E →+* ℝ) → CompactlySupportedContinuousMap (ComplexGroup (r+1)) ℂ) :
    Inf → ℂ := complexProductTest (realBaseSignatureProduct D C hΦ) f

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG))
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
  (U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) (.inr w)))
  (μp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A))))

variable {D T hd hT hs U μp μinf}
  {B : DetectingFamily (divisionRealBaseSummand T D hd hT hs)}
  (W : RealBaseFactorization D T hd hT hs (fun v => (B.pair v).factor) U μp μinf)
namespace RealBaseFactorization
variable [IsCMField F] [CompactSpace (AdeleQuotient F)]
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

variable [∀ τ, (μG τ).IsHaarMeasure]
  {μU : Measure (noncompactInvolution (r+1)).unitary}
  {ν : {i : E →+* ℝ // i ≠ C.distinguished} → Measure (compactInvolution (r+1)).unitary}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ξK : Representation ℂ (harrisArchimedeanInvolution (r+1) (E →+* ℝ) C.distinguished).unitary V}
  {ξ : HarrisUnitaryLieAlgebra (r+1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {hξ : IsHarrisUnitaryDifferential ξK ξ}

/-- The infinite transfer and the signature test pairs give nonzero twisted trace. -/
theorem detectsInfinite_signature (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : S.realization.HasInfinitesimalCharacter ψ)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b)
    (h : IsInfiniteTransfer (A := A) (adelicCompletion S χ hχ hSχ b hb).action T.toRepresentation)
    (tests : HarrisClozelArchimedeanTests (clozelCoefficientWeight Φ wt) hξ μG μU ν)
    (hm : realBaseSignatureHaar D C hΦ μG = μinf) :
    W.DetectsInfinite (realBaseSignatureTest D C hΦ tests.twistedTest) := by
  let p := fun τ => if τ = C.distinguished then r + 1 - 1 else r + 1
  refine complexProductTest_detects (realBaseSignatureProduct D C hΦ) μG μinf hm W.σ W.norm
    W.continuous W.irreducible W.J W.bijective tests.twistedTest p (clozelCoefficientWeight Φ wt)
    (clozelCoefficientWeight_strictAnti Φ ha) ?_ ?_ ?_
  · intro τ
    by_cases ht : τ = C.distinguished
    · subst τ
      rw [twistedTest_distinguished, show p C.distinguished = r + 1 - 1 from ite_eq_left rfl]
      exact tests.distinguishedPair.2.2.2.2.1
    · rw [twistedTest_of_ne tests ht, show p τ = r + 1 from ite_eq_right ht]
      exact (tests.definitePair ⟨τ, ht⟩).2.2.1
  · intro τ g x
    exact (W.intertwine (realBaseSignatureInclusion D C hΦ τ g) x).trans
      (congrArg (fun u => W.σ u (W.J x)) (realBaseSignatureInclusion_twist D C hΦ τ g))
  · intro τ
    exact W.exists_signatureFactor C hΦ S hs ha hψ hS χ hχ hSχ b hb h τ

end RealBaseFactorization
end Langlands.Shimura.HarrisClozel
