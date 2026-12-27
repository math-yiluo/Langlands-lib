import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRootModulus
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotients
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-! # Checking the real quotient volume on a single root element -/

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

private theorem exp_nat (Q : ParabolicPair R) (X : Q.nilradical) (n : ℕ) :
    Q.nilradicalExpHomeomorph ((n : ℝ) • X) = Q.nilradicalExpHomeomorph X ^ n := by
  have hl : Q.nilradical ≤ R.lieAlgebra := by
    rw [Q.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  let Y : R.lieAlgebra := ⟨X.val, hl X.property⟩
  apply Subtype.ext
  change R.exp ((n : ℝ) • Y) = (R.exp Y) ^ n
  induction n with
  | zero => simp [R.exp_zero]
  | succ n ih => rw [Nat.cast_succ, R.exp_add_smul, one_smul, ih, pow_succ]

/-- A continuous one-parameter subgroup of a radical is determined by its value at one. -/
theorem radical_line (Q : ParabolicPair R) (f : ℝ → Q.nilradicalSubgroup)
    (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y) (t : ℝ) :
    Q.nilradicalExpHomeomorph (t • Q.nilradicalExpHomeomorph.symm (f 1)) = f t := by
  let g := Q.nilradicalExpHomeomorph.symm ∘ f
  have hn (n : ℕ) (x : ℝ) : (n : ℝ) • g x = g (n * x) := by
    apply Q.nilradicalExpHomeomorph.injective
    simp only [exp_nat, g, Function.comp_apply, Homeomorph.apply_symm_apply]
    induction n with
    | zero =>
      have h0 := ha 0 0
      rw [add_zero] at h0
      simp [show f 0 = 1 by exact mul_left_cancel (h0.symm.trans (mul_one _).symm)]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ha, pow_succ, ih]
  have hneg (x : ℝ) : g (-x) = -g x := by
    have h0 : g 0 = 0 := by simpa using (hn 0 x).symm
    apply Q.nilradicalExpHomeomorph.injective
    rw [Q.nilradicalExpHomeomorph_neg]
    simp only [g, Function.comp_apply, Homeomorph.apply_symm_apply]
    apply eq_inv_of_mul_eq_one_left
    rw [← ha, neg_add_cancel]
    exact (Q.nilradicalExpHomeomorph.apply_symm_apply (f 0)).symm.trans
      ((congrArg Q.nilradicalExpHomeomorph h0).trans Q.nilradicalExpHomeomorph_zero)
  have hi (n : ℤ) : (n : ℝ) • g 1 = g n := by
    cases n with
    | ofNat n => simpa using hn n 1
    | negSucc n => simp only [Int.cast_negSucc, neg_smul, hneg]; congr 1; simpa using hn (n+1) 1
  have he : (fun t : ℝ => t • g 1) = g := by
    refine Rat.denseRange_cast.equalizer (continuous_id.smul continuous_const)
      (Q.nilradicalExpHomeomorph.symm.continuous.comp hf) ?_
    funext q
    change (q : ℝ) • g 1 = g q
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    apply (smul_right_injective _ hd)
    dsimp only
    rw [smul_smul, hn, show (q.den : ℝ) * (q : ℝ) = q.num by
      rw [Rat.cast_def, mul_div_cancel₀ _ hd], hi]
  rw [show t • Q.nilradicalExpHomeomorph.symm (f 1) = g t from congrFun he t]
  exact Q.nilradicalExpHomeomorph.apply_symm_apply _

/-- The chosen root basis consists of one vector and its exponential is the given element. -/
def UnitCoordinate {I : Type*} (w : WeylLift P Q) (b : Basis I ℝ w.reverseSpace) (n : G) : Prop :=
  ∃ i, (∀ j, j = i) ∧ ((w.reverseExpHomeomorph (b i)).val : G) = n

private theorem volume_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I : Type*} [Fintype I]
    (b : Basis I ℝ E) (i : I) (hi : ∀ j, j = i) :
    b.addHaar = volume.map (fun x : ℝ => x • b i) := by
  let u : Unique I := ⟨⟨i⟩, hi⟩
  have := b.finiteDimensional_of_finite
  have hv := (volume_preserving_funUnique I ℝ).symm _
  have he : (volume : Measure (I → ℝ)) = volume.map (MeasurableEquiv.funUnique I ℝ).symm := by
    convert hv.map_eq.symm using 2
    all_goals congr 1; exact Subsingleton.elim _ _
  have hm : Measurable b.equivFun.symm := b.equivFun.symm.toContinuousLinearEquiv.continuous.measurable
  rw [RootBases.addHaar_eq_map, he, Measure.map_map hm hv.measurable]
  congr 1
  funext x
  change b.equivFun.symm (fun _ => x) = _
  classical
  rw [show (fun _ : I => x) = x • Pi.single i (1 : ℝ) by
    ext j
    rw [hi j, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one],
    map_smul, Basis.equivFun_symm_single]

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

set_option maxHeartbeats 800000 in
theorem UnitCoordinate.volume_map {I : Type*} [Fintype I] {b : Basis I ℝ w.reverseSpace}
    (f : ℝ → radical Q) (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y)
    (h : UnitCoordinate w b (f 1 : G)) :
    volume.map (fun x => (Quotient.mk _ (f x) : w.domain)) = b.addHaar.map w.expDomain := by
  obtain ⟨i, hi, he⟩ := h
  let g : ℝ → Q.nilradicalSubgroup := fun x => ⟨f x, Q.coverN_id.le (f x).property⟩
  have hg : Continuous g := (continuous_subtype_val.comp hf).subtype_mk _
  have hg' (x y : ℝ) : g (x + y) = g x * g y :=
    Subtype.ext (congrArg (fun u : radical Q => (u : G)) (ha x y))
  have hx : w.reverseInclusion (b i) = Q.nilradicalExpHomeomorph.symm (g 1) :=
    Q.nilradicalExpHomeomorph.eq_symm_apply.mpr (Subtype.ext he)
  rw [volume_unique b i hi, Measure.map_map w.expDomain.measurable
    (show Measurable (fun x : ℝ => x • b i) by fun_prop)]
  congr 1
  funext x
  change Quotient.mk _ (f x) = Quotient.mk _ (w.reverseExpHomeomorph (x • b i)).val
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  rw [w.coe_reverseExpHomeomorph, map_smul, hx, radical_line Q g hg hg']

theorem UnitCoordinate.rootVolume (B : RootBases S) (b : WeylLift S Q)
    (f : ℝ → radical Q) (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x * f y)
    (h : UnitCoordinate w (B.inversionBasis b w) (f 1 : G)) :
    volume.map (fun x => (Quotient.mk _ (f x) : w.domain)) = B.rootVolume 1 b w := by
  rw [h.volume_map f hf ha, RootBases.rootVolume, one_pow, one_smul]

variable [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

set_option maxHeartbeats 800000 in
theorem RootMap.measured_rootVolume {ι : SL2.G ℝ →ₜ* G} (h : RootMap w H ι)
    (B : RootBases S) (a : WeylLift S P) (b : WeylLift S Q)
    (hb : UnitCoordinate w (B.inversionBasis b w) (ι (sl2Lower 1)))
    (ha : UnitCoordinate w.inverseLift (B.inversionBasis a w.inverseLift) (ι (sl2Upper (-1)))) :
    h.Measured volume (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) := by
  constructor
  · refine UnitCoordinate.rootVolume B b h.lowerRoot ?_ ?_ hb
    · have hc : Continuous (fun x : ℝ => (sl2Lower x : SL2.G ℝ)) := by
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
  · refine UnitCoordinate.rootVolume B a (fun x => h.upperRoot (-x)) ?_ ?_ ha
    · exact (ι.continuous.comp (SL2.continuous_sl2Upper.comp continuous_neg)).subtype_mk _
    · intro x y
      apply Subtype.ext
      change ι (sl2Upper (-(x + y))) = ι (sl2Upper (-x)) * ι (sl2Upper (-y))
      rw [neg_add, SL2.sl2Upper_add, map_mul]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
