import Langlands.Analysis.MultilinearFiniteEvaluation

/-! # Iterated evaluation laws for sums of functions of finitely many coordinates

A variant of `integral_sum_multilinear` for arbitrary functions of the coordinates in place of
multilinear functionals: the evaluation law at a coordinate is required for the given functions
only, with every choice of the other coordinates. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Function

namespace Langlands.Analysis.MultilinearFiniteEvaluation

universe uι uX uA uP

variable {ι : Type uι} [DecidableEq ι]
  {X : ι → Type uX} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
  {A : ι → Type uA} {P : ι → Type uP}
  {src : ∀ i, A i → X i → P i} {val : ∀ i, A i → P i}

variable (μ src val) in
/-- The evaluation law at the coordinate `i` for the functions `Φ j` and the data `a j`: for every
choice `c j` of the other coordinates, if the summed integrand
`x ↦ ∑ j, Φ j (c j with coordinate i replaced by src i (a j i) x)` is integrable for `μ i`, its
integral is the sum with `src i (a j i) x` replaced by `val i (a j i)`. -/
def HasUpdateEvaluation {d : ℕ} (Φ : Fin d → (∀ i, P i) → ℂ) (a : Fin d → ∀ i, A i)
    (i : ι) : Prop :=
  ∀ c : Fin d → ∀ k, P k,
    Integrable (fun x => ∑ j, Φ j (update (c j) i (src i (a j i) x))) (μ i) →
      ∫ x, ∑ j, Φ j (update (c j) i (src i (a j i) x)) ∂μ i =
        ∑ j, Φ j (update (c j) i (val i (a j i)))

/-- Evaluation laws at the coordinates of `S` give the evaluation law for the summed integrand
over the product measure on the coordinates of `S`, the other coordinates being fixed. -/
theorem integral_sum_mixed_of_update [∀ i, SigmaFinite (μ i)] {d : ℕ}
    (Φ : Fin d → (∀ i, P i) → ℂ) (a : Fin d → ∀ i, A i) (S : Finset ι)
    (hloc : ∀ i ∈ S, HasUpdateEvaluation μ src val Φ a i) (c : Fin d → ∀ i, P i)
    (hint : Integrable (fun x => ∑ j, Φ j (mixed src S (a j) (c j) x))
      (Measure.pi fun i : S => μ i)) :
    ∫ x, ∑ j, Φ j (mixed src S (a j) (c j) x) ∂(Measure.pi fun i : S => μ i) =
      ∑ j, Φ j (evaluated val S (a j) (c j)) := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    rw [Measure.pi_of_empty]
    have hconst : (fun x : ∀ i : (∅ : Finset ι), X i => ∑ j, Φ j (mixed src ∅ (a j) (c j) x)) =
        fun _ => ∑ j, Φ j (c j) := by
      funext x
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (Φ j) (funext fun i => dite_eq_right (Finset.notMem_empty i))
    rw [hconst, integral_const]
    simp only [probReal_univ, one_smul]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (Φ j) (funext fun i => (ite_eq_right (Finset.notMem_empty i)).symm)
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
      ∑ j, Φ j (mixed src ({b} ∪ S) (a j) (c j) x)
    let c' : X b → Fin d → ∀ i, P i := fun x j => update (c j) b (src b (a j b) x)
    have heq : H ∘ E = fun p => ∑ j, Φ j (mixed src S (a j) (c' p.1 j) p.2) := by
      funext p
      change ∑ j, Φ j (mixed src ({b} ∪ S) (a j) (c j)
        (Equiv.piFinsetUnion X h (e₁ p.1, p.2))) = _
      simp only [e₁, mixed_union_apply hb, c']
    have hprod := (hE.integrable_comp_emb E.measurableEmbedding).mpr hint
    change Integrable (H ∘ E) _ at hprod
    rw [heq] at hprod
    have hae : (fun x => ∫ y, ∑ j, Φ j (mixed src S (a j) (c' x j) y)
        ∂(Measure.pi fun i : S => μ i)) =ᵐ[μ b]
          fun x => ∑ j, Φ j (update (evaluated val S (a j) (c j)) b (src b (a j b) x)) := by
      filter_upwards [hprod.prod_right_ae] with x hx
      rw [ih (fun i hi => hloc i (Finset.mem_union_right _ hi)) (c' x) hx]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c', evaluated_update hb]
    have hout := hprod.integral_prod_left.congr hae
    rw [← hE.integral_comp' H]
    change (∫ p, (H ∘ E) p ∂_) = _
    rw [heq, integral_prod _ hprod, integral_congr_ae hae,
      hloc b (Finset.mem_union_left _ (Finset.mem_singleton_self b)) _ hout]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [evaluated_union hb]

/-- The case of a finite index type with every coordinate integrated: evaluation laws at every
coordinate give the evaluation law for the summed integrand over `Measure.pi μ`. -/
theorem integral_sum_pi_of_update [Fintype ι] [∀ i, SigmaFinite (μ i)] {d : ℕ}
    (Φ : Fin d → (∀ i, P i) → ℂ) (a : Fin d → ∀ i, A i)
    (hloc : ∀ i, HasUpdateEvaluation μ src val Φ a i)
    (hint : Integrable (fun x : ∀ i, X i => ∑ j, Φ j (fun i => src i (a j i) (x i)))
      (Measure.pi μ)) :
    ∫ x, ∑ j, Φ j (fun i => src i (a j i) (x i)) ∂Measure.pi μ =
      ∑ j, Φ j (fun i => val i (a j i)) := by
  let e : (Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hE : MeasurePreserving (MeasurableEquiv.piCongrLeft X e)
      (Measure.pi fun i : (Finset.univ : Finset ι) => μ i) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  let G := fun x : ∀ i, X i => ∑ j, Φ j (fun i => src i (a j i) (x i))
  let c : Fin d → ∀ i, P i := fun j i => val i (a j i)
  have hcomp : G ∘ MeasurableEquiv.piCongrLeft X e =
      fun y => ∑ j, Φ j (mixed src Finset.univ (a j) (c j) y) := by
    funext y
    refine Finset.sum_congr rfl fun j _ => congrArg (Φ j) (funext fun i => ?_)
    change src i (a j i) (Equiv.piCongrLeft X e y (e ⟨i, Finset.mem_univ i⟩)) = _
    rw [Equiv.piCongrLeft_apply_apply]
    simp [mixed]
  have hint' := (hE.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint
  change Integrable (G ∘ _) _ at hint'
  rw [hcomp] at hint'
  rw [← hE.integral_comp' G]
  change (∫ y, (G ∘ MeasurableEquiv.piCongrLeft X e) y ∂_) = _
  rw [hcomp]
  refine (integral_sum_mixed_of_update Φ a Finset.univ (fun i _ => hloc i) c hint').trans ?_
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (Φ j) (funext fun i => by simp [evaluated])

end Langlands.Analysis.MultilinearFiniteEvaluation
