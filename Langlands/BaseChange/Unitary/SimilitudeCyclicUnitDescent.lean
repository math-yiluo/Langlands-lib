import Langlands.BaseChange.Unitary.SimilitudeCyclicTensorCoordinates
import Langlands.BaseChange.Unitary.SimilitudeCyclicNormResolution

/-! # Cyclic descent for the groups in a norm resolution -/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {A B C D : Type} [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
  {i : A →* B} {j : C →* D} {s : B →* B} {t : D →* D} {l : ℕ}

theorem cyclicOrbitProduct_map (f : B →* D) (hf : ∀ x, f (s x) = t (f x)) (l : ℕ) (x : B) :
    f (cyclicOrbitProduct s l x) = cyclicOrbitProduct t l (f x) := by
  unfold cyclicOrbitProduct
  rw [map_prod]
  exact Finset.prod_congr rfl fun m _ => Function.Semiconj.iterate_right hf m x

theorem cyclicOrbitProduct_div (s : B →* B) (l : ℕ) (x y : B) :
    cyclicOrbitProduct s l (x / y) = cyclicOrbitProduct s l x / cyclicOrbitProduct s l y := by
  unfold cyclicOrbitProduct
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro m hm
  clear hm
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_div, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

namespace CyclicUnitDescent

theorem of_equiv (h : CyclicUnitDescent j t l) (a : A ≃* C) (b : B ≃* D)
    (hi : ∀ x, b (i x) = j (a x)) (hs : ∀ y, b (s y) = t (b y)) :
    CyclicUnitDescent i s l where
  injective := by
    intro x y he
    exact a.injective (h.injective (by rw [← hi, ← hi, he]))
  fixed := by
    intro x
    apply b.injective
    rw [hs, hi, h.fixed]
  descend := by
    intro y hy
    obtain ⟨x, hx⟩ := h.descend (b y) (by rw [← hs, hy])
    exact ⟨a.symm x, b.injective (by rw [hi, a.apply_symm_apply, hx])⟩
  hilbert := by
    intro y hy
    obtain ⟨x, hx⟩ := h.hilbert (b y) (by
      exact (cyclicOrbitProduct_map b.toMonoidHom (s := s) (t := t) hs l y).symm.trans
        (by rw [hy, map_one]))
    exact ⟨b.symm x, b.injective (by rw [map_div, hs, b.apply_symm_apply, hx])⟩

theorem prod (h : CyclicUnitDescent i s l) (h' : CyclicUnitDescent j t l) :
    CyclicUnitDescent (i.prodMap j) (s.prodMap t) l where
  injective := fun _ _ he => Prod.ext (h.injective (congrArg Prod.fst he))
    (h'.injective (congrArg Prod.snd he))
  fixed := fun x => Prod.ext (h.fixed x.1) (h'.fixed x.2)
  descend := by
    intro y hy
    obtain ⟨x, hx⟩ := h.descend y.1 (congrArg Prod.fst hy)
    obtain ⟨z, hz⟩ := h'.descend y.2 (congrArg Prod.snd hy)
    exact ⟨(x, z), Prod.ext hx hz⟩
  hilbert := by
    intro y hy
    have h₁ := cyclicOrbitProduct_map (MonoidHom.fst B D) (s := s.prodMap t) (t := s)
      (fun _ => rfl) l y
    have h₂ := cyclicOrbitProduct_map (MonoidHom.snd B D) (s := s.prodMap t) (t := t)
      (fun _ => rfl) l y
    rw [hy, map_one] at h₁ h₂
    obtain ⟨x, hx⟩ := h.hilbert y.1 h₁.symm
    obtain ⟨z, hz⟩ := h'.hilbert y.2 h₂.symm
    exact ⟨(x, z), Prod.ext hx hz⟩

/-- Changing the lift of the norm changes it by a coboundary. -/
theorem compare (h : CyclicUnitDescent i s l) {x y : B}
    (he : cyclicOrbitProduct s l x = cyclicOrbitProduct s l y) :
    ∃ z, z / s z = x / y :=
  h.hilbert _ (by rw [cyclicOrbitProduct_div, he, div_self'])

end CyclicUnitDescent

section Tensor

variable {k L R : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]
  {σ : L ≃ₐ[k] L}

/-- In tensor coordinates the orbit product is the scalar extension of the norm. -/
theorem cyclicOrbitProduct_tensor [FiniteDimensional k L] (h : IsCyclicAlgebra σ l)
    (x : (R ⊗[k] L)ˣ) : cyclicOrbitProduct (cyclicTensorSigma R σ) l x =
      Units.map (algebraMap R (R ⊗[k] L)) (Units.map (Algebra.norm R) x) := by
  apply Units.ext
  change (Units.coeHom (R ⊗[k] L)) _ =
    algebraMap R (R ⊗[k] L) (Algebra.norm R x.val)
  rw [cyclicTensor_norm_eq_prod h, cyclicOrbitProduct, map_prod]
  apply Finset.prod_congr rfl
  intro m hm
  clear hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]
    rfl

theorem cyclicUnitDescent_tensor [FiniteDimensional k L] (h : IsCyclicAlgebra σ l)
    (h90 : CyclicTensorHilbert90 R σ) :
    CyclicUnitDescent (A := Rˣ) (Units.map (algebraMap R (R ⊗[k] L))) (cyclicTensorSigma R σ) l where
  injective := Units.map_injective cyclicTensor_scalar_injective
  fixed x := Units.ext ((Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) σ).commutes x.val)
  descend := exists_unit_of_cyclicTensor_fixed h
  hilbert y hy := h90 y (by
    rw [cyclicOrbitProduct_tensor h] at hy
    apply cyclicTensor_scalar_injective (k := k) (L := L)
    rw [map_one]
    exact congrArg Units.val hy)

end Tensor

end Langlands.BaseChange.Unitary
