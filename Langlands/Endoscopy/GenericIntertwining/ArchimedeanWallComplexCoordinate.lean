import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexSL2
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallUnitCoordinate

/-! # Quotient volume in a complex root basis -/


noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open _root_.MeasureTheory _root_.MeasureTheory.Measure Module
open scoped Matrix NNReal

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem radical_scalar (Q : ParabolicPair R) (f : ℂ → Q.nilradicalSubgroup)
    (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y) (t : ℝ) (x : ℂ) :
    Q.nilradicalExpHomeomorph (t • Q.nilradicalExpHomeomorph.symm (f x)) = f (t • x) := by
  simpa only [one_smul] using radical_line Q (fun s : ℝ => f (s • x)) (by fun_prop)
    (by intro a b; rw [add_smul, ha]) t

private theorem radical_commute (Q : ParabolicPair R) (f : ℂ → Q.nilradicalSubgroup)
    (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y) (x y : ℂ) :
    Commute (Q.nilradicalExpHomeomorph.symm (f x) : 𝔸) (Q.nilradicalExpHomeomorph.symm (f y) : 𝔸) := by
  have he (s : ℝ) (z : ℂ) : NormedSpace.exp (s • (Q.nilradicalExpHomeomorph.symm (f z) : 𝔸)) =
      (R.toUnits (f (s • z) : G) : 𝔸) := by
    rw [← radical_scalar Q f hf ha s z, Q.toUnits_nilradicalExpHomeomorph, coe_expUnit]
    rfl
  apply commute_of_forall_exp_smul
  intro s
  apply Commute.symm
  apply commute_of_forall_exp_smul
  intro t
  rw [he, he]
  have hc : Commute (f (t • y)) (f (s • x)) := by
    unfold Commute SemiconjBy
    rw [← ha, ← ha, add_comm]
  exact (hc.map Q.nilradicalSubgroup.subtype).map R.toUnits |>.map (Units.coeHom 𝔸)

/-- The logarithm of an additive complex root coordinate is real linear. -/
def radicalPlane (Q : ParabolicPair R) (f : ℂ → Q.nilradicalSubgroup)
    (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y) : ℂ →ₗ[ℝ] Q.nilradical where
  toFun z := Q.nilradicalExpHomeomorph.symm (f z)
  map_smul' t z := by
    apply Q.nilradicalExpHomeomorph.injective
    exact (Q.nilradicalExpHomeomorph.apply_symm_apply _).trans (radical_scalar Q f hf ha t z).symm
  map_add' x y := by
    apply Q.nilradicalExpHomeomorph.injective
    rw [Homeomorph.apply_symm_apply, ha]
    apply Subtype.ext
    apply R.toUnits_injective
    apply Units.ext
    rw [Subgroup.coe_mul, map_mul, Units.val_mul, Q.toUnits_nilradicalExpHomeomorph, coe_expUnit,
      AddMemClass.coe_add, exp_add_of_commute' (radical_commute Q f hf ha x y)]
    have he (z : ℂ) : (R.toUnits (f z : G) : 𝔸) =
        NormedSpace.exp (Q.nilradicalExpHomeomorph.symm (f z) : 𝔸) := by
      conv_lhs => rw [← Q.nilradicalExpHomeomorph.apply_symm_apply (f z),
        Q.toUnits_nilradicalExpHomeomorph, coe_expUnit]
    rw [he, he]

/-- The exponential images of the basis vectors are the images of a real orthonormal
basis of the complex plane under the root subgroup parametrization. -/
def ComplexCoordinate {I : Type*} [Fintype I] (w : WeylLift P Q)
    (b : Basis I ℝ w.reverseSpace) (f : ℂ → G) : Prop :=
  ∃ c : OrthonormalBasis I ℝ ℂ, ∀ i, ((w.reverseExpHomeomorph (b i)).val : G) = f (c i)

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

set_option maxHeartbeats 800000 in
theorem ComplexCoordinate.volume_map {I : Type*} [Fintype I] {b : Basis I ℝ w.reverseSpace}
    (f : ℂ → radical Q) (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y)
    (h : ComplexCoordinate w b (fun z => (f z : G))) :
    volume.map (fun x => (Quotient.mk _ (f x) : w.domain)) = b.addHaar.map w.expDomain := by
  obtain ⟨c, hc⟩ := h
  let g : ℂ → Q.nilradicalSubgroup := fun z => ⟨f z, Q.coverN_id.le (f z).property⟩
  have hg : Continuous g := (continuous_subtype_val.comp hf).subtype_mk _
  have hg' (x y : ℂ) : g (x + y) = g x * g y :=
    Subtype.ext (congrArg (fun u : radical Q => (u : G)) (ha x y))
  let e := c.toBasis.equiv b (Equiv.refl I)
  have he (i : I) : e (c.toBasis i) = b i := Basis.equiv_apply _ _ _ _
  have hl : w.reverseInclusion.toLinearMap.comp e.toLinearMap = radicalPlane Q g hg hg' := by
    apply c.toBasis.ext
    intro i
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    exact Q.nilradicalExpHomeomorph.eq_symm_apply.mpr (Subtype.ext (hc i))
  have hm : c.toBasis.map e = b := by
    ext i
    rw [Basis.map_apply, he]
  have hv : volume.map e = b.addHaar := by
    rw [← c.addHaar_eq_volume]
    exact (c.toBasis.map_addHaar e.toContinuousLinearEquiv).trans (congrArg Basis.addHaar hm)
  have hemeas : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  rw [← hv, Measure.map_map w.expDomain.measurable hemeas]
  congr 1
  funext z
  change Quotient.mk _ (f z) = Quotient.mk _ (w.reverseExpHomeomorph (e z)).val
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  have hz : w.reverseInclusion (e z) = Q.nilradicalExpHomeomorph.symm (g z) :=
    DFunLike.congr_fun hl z
  rw [w.coe_reverseExpHomeomorph, hz, Homeomorph.apply_symm_apply]

theorem ComplexCoordinate.rootVolume (B : RootBases S) (b : WeylLift S Q)
    (f : ℂ → radical Q) (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y)
    (h : ComplexCoordinate w (B.inversionBasis b w) (fun z => (f z : G))) :
    LocalFactor.ComplexTate.measure.map (fun x => (Quotient.mk _ (f x) : w.domain)) =
      B.rootVolume (NNReal.sqrt 2) b w := by
  have hd : finrank ℝ w.reverseSpace = 2 := by
    obtain ⟨c, _⟩ := h
    exact ((B.inversionBasis b w).equiv c.toBasis (Equiv.refl _)).finrank_eq.trans
      Complex.finrank_real_complex
  have h2 : NNReal.sqrt 2 ^ finrank ℝ w.reverseSpace = 2 := by rw [hd, NNReal.sq_sqrt]
  have hm : Measurable (fun x => (Quotient.mk _ (f x) : w.domain)) :=
    (show Continuous (fun x => (Quotient.mk _ (f x) : w.domain)) from
      continuous_quotient_mk'.comp hf).measurable
  rw [LocalFactor.ComplexTate.measure, Measure.map_smul _ hm.aemeasurable, h.volume_map f hf ha,
    RootBases.rootVolume, h2, Measure.map_smul _ w.expDomain.measurable.aemeasurable]
  rw [← Measure.coe_nnreal_smul]
  norm_num

variable [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

set_option maxHeartbeats 800000 in
theorem RootMap.measured_complex {ι : SL2.G ℂ →ₜ* G} (h : RootMap w H ι)
    (B : RootBases S) (a : WeylLift S P) (b : WeylLift S Q)
    (hb : ComplexCoordinate w (B.inversionBasis b w) (fun z => ι (sl2Lower z)))
    (ha : ComplexCoordinate w.inverseLift (B.inversionBasis a w.inverseLift) (fun z => ι (sl2Upper (-z)))) :
    h.Measured LocalFactor.ComplexTate.measure (B.rootVolume (NNReal.sqrt 2) b w)
      (B.rootVolume (NNReal.sqrt 2) a w.inverseLift) := by
  constructor
  · refine ComplexCoordinate.rootVolume B b h.lowerRoot ?_ ?_ hb
    · have hc : Continuous (fun x : ℂ => (sl2Lower x : SL2.G ℂ)) := by
        refine Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
        fin_cases i <;> fin_cases j <;> simp [sl2Lower] <;> fun_prop
      exact (ι.continuous.comp hc).subtype_mk _
    · intro x y
      apply Subtype.ext
      change ι (sl2Lower (x + y)) = ι (sl2Lower x) * ι (sl2Lower y)
      rw [← map_mul]
      apply congrArg ι
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ComplexCoordinate.rootVolume B a (fun x => h.upperRoot (-x)) ?_ ?_ ha
    · exact (ι.continuous.comp (SL2.continuous_sl2Upper.comp continuous_neg)).subtype_mk _
    · intro x y
      apply Subtype.ext
      change ι (sl2Upper (-(x + y))) = ι (sl2Upper (-x)) * ι (sl2Upper (-y))
      rw [neg_add, SL2.sl2Upper_add, map_mul]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
