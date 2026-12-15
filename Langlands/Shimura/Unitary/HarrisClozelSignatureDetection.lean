import Langlands.Shimura.Unitary.HarrisClozelSignatureOccurrence

/-! # Haar measure and twist in the signature coordinates over the real subfield -/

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

/-- Transport the product of complex Haar measures to the infinite group over the real subfield. -/
def realBaseSignatureHaar : Measure Inf :=
  Measure.map (realBaseSignatureProduct D C hΦ).symm (Measure.pi μG)

theorem realBaseSignatureHaar_isHaar [∀ τ, (μG τ).IsHaarMeasure] :
    (realBaseSignatureHaar D C hΦ μG).IsHaarMeasure := by
  let _ : (Measure.pi μG).IsHaarMeasure := Measure.pi.isHaarMeasure μG
  exact (realBaseSignatureProduct D C hΦ).symm.isHaarMeasure_map (Measure.pi μG)

variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]

theorem realBaseSignatureProduct_twist (x : Inf) (τ : E →+* ℝ) :
    realBaseSignatureProduct D C hΦ (divisionRealBaseInfiniteTwist D x) τ =
      (realFactorInvolution D C τ).inverseUnits (realBaseSignatureProduct D C hΦ x τ) := by
  obtain ⟨y, rfl⟩ := (regroupInf).surjective x
  rw [divisionRealBaseInfiniteTwist_apply]
  simp only [realBaseSignatureProduct, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.symm_apply_apply]
  let v := NumberField.InfinitePlace.mk (Φ τ)
  have h (z : InfiniteAdelicGroupPoints F Gd) :
      signatureInfiniteProduct D C hΦ z τ =
        signaturePlaceChart D C τ (atPlace F Gd (.inl v) (ofInfinite F Gd z)) := by
    change _ = signaturePlaceChart D C τ (atInfinitePlace F Gd v (ofInfinite F Gd z))
    rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofInfinite]
    rfl
  rw [h, h, ← divisionAdelicInvolution_ofInfinite, atPlace_divisionAdelicInvolution_real]
  exact (isRealFactorChart_signaturePlaceChart D C τ).1 _

theorem realBaseSignatureInclusion_twist (τ : E →+* ℝ) (g : ComplexGroup (r + 1)) :
    divisionRealBaseInfiniteTwist D (realBaseSignatureInclusion D C hΦ τ g) =
      realBaseSignatureInclusion D C hΦ τ ((realFactorInvolution D C τ).inverseUnits g) := by
  let e := realBaseSignatureProduct D C hΦ
  change divisionRealBaseInfiniteTwist D (e.symm (Pi.mulSingle τ g)) =
    e.symm (Pi.mulSingle τ ((realFactorInvolution D C τ).inverseUnits g))
  apply e.injective
  funext i
  rw [realBaseSignatureProduct_twist, e.apply_symm_apply, e.apply_symm_apply]
  by_cases hi : i = τ
  · subst i
    simp only [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi, map_one]

end Langlands.Shimura.HarrisClozel
