import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Finite evaluation laws over finitely many coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Function

namespace Langlands.Analysis.MultilinearFiniteEvaluation

universe uι uX uA uP

variable {ι : Type uι} [DecidableEq ι]
  {X : ι → Type uX} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  {A : ι → Type uA} {P : ι → Type uP} [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)]
  (src : ∀ i, A i → X i → P i) (val : ∀ i, A i → P i)

/-- The finite evaluation law at the coordinate `i`: for every finite family of data `a j` and
linear functionals `Λ j`, if the summed scalar integrand `x ↦ ∑ j, Λ j (src i (a j) x)` is
integrable for `μ i`, its integral is `∑ j, Λ j (val i (a j))`. -/
def HasFiniteEvaluation (i : ι) : Prop :=
  ∀ (d : ℕ) (a : Fin d → A i) (Λ : Fin d → Module.Dual ℂ (P i)),
    Integrable (fun x => ∑ j, Λ j (src i (a j) x)) (μ i) →
      ∫ x, ∑ j, Λ j (src i (a j) x) ∂μ i = ∑ j, Λ j (val i (a j))

variable {μ src val}

/-- The family of vectors with coordinate `src i (a i) (x i)` for `i ∈ S` and `c i` otherwise. -/
def mixed (src : ∀ i, A i → X i → P i) (S : Finset ι) (a : ∀ i, A i) (c : ∀ i, P i)
    (x : ∀ i : S, X i) : ∀ i, P i :=
  fun i => if h : i ∈ S then src i (a i) (x ⟨i, h⟩) else c i

/-- The family of vectors with coordinate `val i (a i)` for `i ∈ S` and `c i` otherwise. -/
def evaluated (val : ∀ i, A i → P i) (S : Finset ι) (a : ∀ i, A i) (c : ∀ i, P i) :
    ∀ i, P i :=
  fun i => if i ∈ S then val i (a i) else c i

theorem integral_empty (d : ℕ) (a : Fin d → ∀ i, A i) (c : Fin d → ∀ i, P i)
    (Λ : Fin d → MultilinearMap ℂ P ℂ) :
    ∫ x, ∑ j, Λ j (mixed src ∅ (a j) (c j) x) ∂(Measure.pi fun i : (∅ : Finset ι) => μ i) =
      ∑ j, Λ j (evaluated val ∅ (a j) (c j)) := by
  rw [Measure.pi_of_empty]
  have hconst : (fun x : ∀ i : (∅ : Finset ι), X i => ∑ j, Λ j (mixed src ∅ (a j) (c j) x)) =
      fun _ => ∑ j, Λ j (c j) := by
    funext x
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (Λ j) (funext fun i => dite_eq_right (Finset.notMem_empty i))
  rw [hconst, integral_const]
  simp only [probReal_univ, one_smul]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (Λ j) (funext fun i => (ite_eq_right (Finset.notMem_empty i)).symm)

omit [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)] in
theorem mixed_union_apply {b : ι} {S : Finset ι} (hb : b ∉ S) (a : ∀ i, A i) (c : ∀ i, P i)
    (x : X b) (y : ∀ i : S, X i) :
    mixed src ({b} ∪ S) a c
      (Equiv.piFinsetUnion X (Finset.disjoint_singleton_left.mpr hb)
        ((MeasurableEquiv.piUnique (fun w : ({b} : Finset ι) => X w.1)).symm x, y)) =
      mixed src S a (update c b (src b (a b) x)) y := by
  funext i
  by_cases hib : i = b
  · subst hib
    have hS : i ∈ ({i} ∪ S : Finset ι) := Finset.mem_union_left _ (Finset.mem_singleton_self i)
    simp only [mixed, dite_eq_left_of_eq_true (eq_true hS), dite_eq_right_of_eq_false (eq_false hb), update_self]
    rw [Equiv.piFinsetUnion_left X _ (Finset.mem_singleton_self i) hS]
    rfl
  · by_cases hiS : i ∈ S
    · have hU : i ∈ ({b} ∪ S : Finset ι) := Finset.mem_union_right _ hiS
      simp only [mixed, dite_eq_left_of_eq_true (eq_true hU), dite_eq_left_of_eq_true (eq_true hiS)]
      rw [Equiv.piFinsetUnion_right X _ hiS hU]
    · have hU : i ∉ ({b} ∪ S : Finset ι) := by
        simp [hib, hiS]
      simp only [mixed, dite_eq_right_of_eq_false (eq_false hU), dite_eq_right_of_eq_false (eq_false hiS), update_of_ne hib]

omit [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)] in
theorem evaluated_update {b : ι} {S : Finset ι} (hb : b ∉ S) (a : ∀ i, A i) (c : ∀ i, P i)
    (v : P b) :
    evaluated val S a (update c b v) = update (evaluated val S a c) b v := by
  funext i
  by_cases hib : i = b
  · subst hib
    simp [evaluated, hb]
  · simp [evaluated, update_of_ne hib]

omit [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)] in
theorem evaluated_union {b : ι} {S : Finset ι} (hb : b ∉ S) (a : ∀ i, A i) (c : ∀ i, P i) :
    update (evaluated val S a c) b (val b (a b)) = evaluated val ({b} ∪ S) a c := by
  funext i
  by_cases hib : i = b
  · subst hib
    simp [evaluated]
  · by_cases hiS : i ∈ S
    · simp [evaluated, update_of_ne hib, hiS]
    · simp [evaluated, hiS, hib]

/-- Finite evaluation laws at the coordinates of `S` give the evaluation law for sums of
multilinear functionals over the product measure on the coordinates of `S`, the other
coordinates being fixed. -/
theorem integral_sum_multilinear [∀ i, SigmaFinite (μ i)] (S : Finset ι)
    (hloc : ∀ i ∈ S, HasFiniteEvaluation μ src val i)
    (d : ℕ) (a : Fin d → ∀ i, A i) (c : Fin d → ∀ i, P i) (Λ : Fin d → MultilinearMap ℂ P ℂ)
    (hint : Integrable (fun x => ∑ j, Λ j (mixed src S (a j) (c j) x))
      (Measure.pi fun i : S => μ i)) :
    ∫ x, ∑ j, Λ j (mixed src S (a j) (c j) x) ∂(Measure.pi fun i : S => μ i) =
      ∑ j, Λ j (evaluated val S (a j) (c j)) := by
  induction S using Finset.induction_on generalizing c with
  | empty => exact integral_empty d a c Λ
  | insert b S hb ih =>
    rw [Finset.insert_eq] at hloc hint ⊢
    have h : Disjoint ({b} : Finset ι) S := Finset.disjoint_singleton_left.mpr hb
    let e := MeasurableEquiv.piFinsetUnion (π := X) h
    let e₁ : X b ≃ᵐ (∀ w : ({b} : Finset ι), X w.1) :=
      (MeasurableEquiv.piUnique (fun w : ({b} : Finset ι) => X w.1)).symm
    let E := (e₁.prodCongr (MeasurableEquiv.refl (∀ i : S, X i))).trans e
    have h₁ : MeasurePreserving e₁ (μ b) (Measure.pi fun w : ({b} : Finset ι) => μ w.1) :=
      (measurePreserving_piUnique (fun w : ({b} : Finset ι) => μ w.1)).symm _
    have hE : MeasurePreserving E ((μ b).prod (Measure.pi fun i : S => μ i))
        (Measure.pi fun i : ({b} ∪ S : Finset ι) => μ i) :=
      (measurePreserving_piFinsetUnion h μ).comp (h₁.prod (MeasurePreserving.id _))
    let H := fun x : (∀ i : ({b} ∪ S : Finset ι), X i) =>
      ∑ j, Λ j (mixed src ({b} ∪ S) (a j) (c j) x)
    let c' : X b → Fin d → ∀ i, P i := fun x j => update (c j) b (src b (a j b) x)
    have heq : H ∘ E = fun p => ∑ j, Λ j (mixed src S (a j) (c' p.1 j) p.2) := by
      funext p
      change ∑ j, Λ j (mixed src ({b} ∪ S) (a j) (c j)
        (Equiv.piFinsetUnion X h (e₁ p.1, p.2))) = _
      simp only [e₁, mixed_union_apply hb, c']
    have hprod := (hE.integrable_comp_emb E.measurableEmbedding).mpr hint
    change Integrable (H ∘ E) _ at hprod
    rw [heq] at hprod
    let L : Fin d → Module.Dual ℂ (P b) := fun j =>
      (Λ j).toLinearMap (evaluated val S (a j) (c j)) b
    have hae : (fun x => ∫ y, ∑ j, Λ j (mixed src S (a j) (c' x j) y)
        ∂(Measure.pi fun i : S => μ i)) =ᵐ[μ b] fun x => ∑ j, L j (src b (a j b) x) := by
      filter_upwards [hprod.prod_right_ae] with x hx
      rw [ih (fun i hi => hloc i (Finset.mem_union_right _ hi)) (c' x) hx]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c', L, MultilinearMap.toLinearMap_apply, evaluated_update hb]
    have hout : Integrable (fun x => ∑ j, L j (src b (a j b) x)) (μ b) :=
      hprod.integral_prod_left.congr hae
    rw [← hE.integral_comp' H]
    change (∫ p, (H ∘ E) p ∂_) = _
    rw [heq, integral_prod _ hprod, integral_congr_ae hae,
      hloc b (Finset.mem_union_left _ (Finset.mem_singleton_self b)) d (fun j => a j b) L hout]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [L, MultilinearMap.toLinearMap_apply, evaluated_union hb]

/-- The case of a finite index type with every coordinate integrated: finite evaluation laws at
every coordinate give the evaluation law for sums of multilinear functionals over the product
measure `Measure.pi μ`. -/
theorem integral_sum_multilinear_pi [Fintype ι] [∀ i, SigmaFinite (μ i)]
    (hloc : ∀ i, HasFiniteEvaluation μ src val i)
    (d : ℕ) (a : Fin d → ∀ i, A i) (Λ : Fin d → MultilinearMap ℂ P ℂ)
    (hint : Integrable (fun x : ∀ i, X i => ∑ j, Λ j (fun i => src i (a j i) (x i)))
      (Measure.pi μ)) :
    ∫ x, ∑ j, Λ j (fun i => src i (a j i) (x i)) ∂Measure.pi μ =
      ∑ j, Λ j (fun i => val i (a j i)) := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hE : MeasurePreserving (MeasurableEquiv.piCongrLeft X e)
      (Measure.pi fun i : (Finset.univ : Finset ι) => μ i) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  let G := fun x : ∀ i, X i => ∑ j, Λ j (fun i => src i (a j i) (x i))
  let c : Fin d → ∀ i, P i := fun _ _ => 0
  have hcomp : G ∘ MeasurableEquiv.piCongrLeft X e =
      fun y => ∑ j, Λ j (mixed src Finset.univ (a j) (c j) y) := by
    funext y
    refine Finset.sum_congr rfl fun j _ => congrArg (Λ j) (funext fun i => ?_)
    change src i (a j i) (Equiv.piCongrLeft X e y (e ⟨i, Finset.mem_univ i⟩)) = _
    rw [Equiv.piCongrLeft_apply_apply]
    simp [mixed]
  have hint' := (hE.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint
  change Integrable (G ∘ _) _ at hint'
  rw [hcomp] at hint'
  rw [← hE.integral_comp' G]
  change (∫ y, (G ∘ MeasurableEquiv.piCongrLeft X e) y ∂_) = _
  rw [hcomp]
  refine (integral_sum_multilinear Finset.univ (fun i _ => hloc i) d a c Λ hint').trans ?_
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (Λ j) (funext fun i => ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ i) h)

end Langlands.Analysis.MultilinearFiniteEvaluation
