import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCoordinateQuotient
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCoarsening
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCharacter

/-! # Splitting coordinates and the archimedean field measure -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive Module MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v

namespace RootSpectrum

/-- Absolute scale per real coordinate of a complex parameter, using the real and imaginary
parts as coordinates. `complexScale` itself is relative to the standard complex character. -/
def complexLebesgueScale (a : ℂˣ) : ℝ≥0 := complexScale a * ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩

theorem complexLebesgueScale_pos (a : ℂˣ) : 0 < complexLebesgueScale a :=
  mul_pos (complexScale_pos a) (Real.sqrt_pos.mpr (by norm_num))

theorem complexLebesgueScale_pow (a : ℂˣ) (m : ℕ) :
    (complexLebesgueScale a : ℝ) ^ (2 * m) = (2 * ‖a.val‖) ^ m := by
  change (Real.sqrt ‖a.val‖ * Real.sqrt 2) ^ (2 * m) = _
  rw [pow_mul, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm]

end RootSpectrum

namespace RootBases

open RootSpectrum Wall

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S F L : ParabolicPair R} (B : RootBases S) (r : ℝ≥0) (b : WeylLift S Q)
  (w : WeylLift P Q) [MeasurableSpace w.domain] [BorelSpace w.domain]

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

/-- The change from a target chart `D` to the root normalization is the inverse absolute
coordinate determinant of the transported root frame expressed in `D`. -/
def coordinateRatio {ι : Type*} [Fintype ι] (D : Basis ι ℝ w.reverseSpace) : ℝ :=
  let A := B.inversionBasis b w
  |(LinearMap.det (D.equiv A (D.indexEquiv A)).toLinearMap)⁻¹|

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
theorem coordinateRatio_pos {ι : Type*} [Fintype ι] (D : Basis ι ℝ w.reverseSpace) :
    0 < B.coordinateRatio b w D := by
  let A := B.inversionBasis b w
  let e := D.equiv A (D.indexEquiv A)
  have he : LinearMap.det e.toLinearMap ≠ 0 := LinearEquiv.coe_det e ▸ (LinearEquiv.det e).ne_zero
  exact abs_pos.mpr (inv_ne_zero he)

theorem rootVolume_eq_smul_coordinateQuotient {ι : Type*} [Fintype ι]
    (D : Basis ι ℝ w.reverseSpace) :
    B.rootVolume r b w = ENNReal.ofReal (B.coordinateRatio b w D) • w.coordinateQuotient D r := by
  let A := B.inversionBasis b w
  let j := (D.indexEquiv A).symm
  let e := ContinuousLinearEquiv.refl ℝ w.reverseSpace
  have hf : CoordinateHaar.factor A D e j = ENNReal.ofReal (B.coordinateRatio b w D) := by
    have he : A.map e.toLinearEquiv = A := by ext i; rfl
    unfold CoordinateHaar.factor
    rw [he]
    rfl
  have hm := w.map_coordinateQuotient A r w D e j id rfl
  rw [Measure.map_id, hf] at hm
  exact hm

theorem real_rootVolume (a : ℝˣ) :
    B.rootVolume (realScale a) b w = ENNReal.ofReal (Real.sqrt |a.val| ^ finrank ℝ w.reverseSpace) •
      B.rootVolume 1 b w := by
  have he := B.rootVolume_mul b w (realScale a) 1
  rw [mul_one] at he
  exact he

theorem complex_rootVolume (a : ℂˣ) {m : ℕ} (hd : finrank ℝ w.reverseSpace = 2 * m) :
    B.rootVolume (complexLebesgueScale a) b w = ENNReal.ofReal ((2 * ‖a.val‖) ^ m) •
      B.rootVolume 1 b w := by
  have he := B.rootVolume_mul b w (complexLebesgueScale a) 1
  rwa [mul_one, hd, complexLebesgueScale_pow] at he

variable (A : RootBases F) (hs : S.splitPart ≤ F.splitPart)

/-- At a coarser split component, use all positive splitting coordinates and their Cartan
images, grouped by the restricted weights. -/
def fromSplitting : RootBases S := A.paired.coarsen hs

theorem cartanPaired_fromSplitting : (A.fromSplitting hs).CartanPaired :=
  A.paired.cartanPaired_coarsen hs A.cartanPaired_paired

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
/-- The specified positive fine basis vectors enter the chart unchanged before applying `b`. -/
theorem fromSplitting_positive {α : Dual ℝ F.splitPart} (ha : 0 < α F.regularElement)
    (i : Fin (finrank ℝ (F.rootSpace α))) (X : w.reverseSpace)
    (hx : R.ad b.rep (A.basis α i) = (X : 𝔸)) :
    X ∈ Set.range ((A.fromSplitting hs).inversionBasis b w) := by
  apply (A.paired.mem_coarsen_inversionBasis hs b w X).mpr
  refine ⟨⟨α,i⟩, ?_⟩
  change R.ad b.rep (A.paired.basis α i) = _
  rwa [A.paired_positive ha]

variable {w} {T : ParabolicPair L.zeroLevi} (a : WeylLift S P)
  (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
  [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace T.oppositePair.nilradicalSubgroup] [BorelSpace T.oppositePair.nilradicalSubgroup]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

/-- Both directions use one coefficient multiplier on the inner exponential chart. -/
theorem splitting_wall (ha : a.rep = 1) (hb : b.rep = 1) :
    let C := A.fromSplitting hs
    let E := C.wallBasis b h h' hw
    let c := ENNReal.ofReal ((r : ℝ) ^ finrank ℝ w.reverseSpace)
    C.rootVolume r b w = h.quotientMeasure h' hw (c • expVolume T E) ∧
    C.rootVolume r a w.inverseLift = h'.quotientMeasure h.twice (Refines.inverse_rep hw)
      (c • expVolume T.oppositePair (cartanBasis T E)) := by
  let C := A.fromSplitting hs
  have hf := C.wallVolume_forward r b h h' hw
  have hg := C.wallVolume_backward r a b h h' hw ha hb (A.cartanPaired_fromSplitting hs)
  rw [wallVolume, h.reverse_expVolume h' hw] at hg
  dsimp only
  rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  exact ⟨hf.symm,hg.symm⟩

end RootBases
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
