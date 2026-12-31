import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Bounded tensors and finite equations in their coefficients -/

noncomputable section
universe u
open TensorProduct Module

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k A C D : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
  [CommRing D] [Algebra k D]

/-- Apply a functional to parameter coefficients. -/
def probe (p : C →ₗ[k] k) : C ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp (p.rTensor A)

@[simp] lemma probe_tmul (p : C →ₗ[k] k) (x : C) (y : A) :
    probe p (x ⊗ₜ[k] y) = p x • y := rfl

lemma probe_mul (p : C →ₗ[k] k) (a : A) (z : C ⊗[k] A) :
    probe p ((1 ⊗ₜ[k] a) * z) = a * probe p z := by
  induction z with
  | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | tmul c x => simp [Algebra.TensorProduct.tmul_mul_tmul]

lemma probe_map (p : C →ₗ[k] k) (g : A →ₐ[k] D) (z : C ⊗[k] A) :
    probe p (Algebra.TensorProduct.map (AlgHom.id k C) g z) = g (probe p z) := by
  induction z <;> simp_all

private lemma probe_ext {x y : C ⊗[k] A} (h : ∀ p : C →ₗ[k] k, probe p x = probe p y) :
    x = y := by
  let b := Module.Free.chooseBasis k C
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).injective
  ext i
  rw [equivFinsuppOfBasisLeft_apply, equivFinsuppOfBasisLeft_apply]
  exact h (b.coord i)

section
variable (M : Submodule k A) [Module.Finite k M]

abbrev Slot := Fin (Module.finrank k M)

def combine (v : Slot M → C) : C ⊗[k] A :=
  ∑ i, v i ⊗ₜ[k] ((Module.finBasis k M i : M) : A)

private def weight (i : Slot M) : A →ₗ[k] k :=
  ((Module.finBasis k M).coord i).comp M.subtype.leftInverse

private lemma weight_apply (i : Slot M) (x : M) :
    weight M i x = (Module.finBasis k M).repr x i := by
  change (Module.finBasis k M).coord i (M.subtype.leftInverse (M.subtype x)) = _
  rw [LinearMap.leftInverse_apply_of_inj M.ker_subtype]
  rfl

private def readCoord (i : Slot M) : C ⊗[k] A →ₗ[k] C :=
  (TensorProduct.rid k C).toLinearMap.comp ((weight M i).lTensor C)

private lemma readCoord_combine (v : Slot M → C) (i : Slot M) :
    readCoord M i (combine M v) = v i := by
  have h (c : C) (x : M) : readCoord M i (c ⊗ₜ[k] (x : A)) =
      (Module.finBasis k M).repr x i • c := by
    change weight M i x • c = _
    rw [weight_apply]
  simp [combine, map_sum, h, Finsupp.single_apply, ite_smul]

lemma combine_injective : Function.Injective (combine (C := C) M) := by
  intro x y e
  funext i
  rw [← readCoord_combine M x i, e, readCoord_combine]

lemma exists_combine (x : C ⊗[k] A) (h : ∀ p : C →ₗ[k] k, probe p x ∈ M) :
    ∃ v : Slot M → C, combine M v = x := by
  refine ⟨fun i => readCoord M i x, probe_ext fun p => ?_⟩
  have e (i : Slot M) (z : C ⊗[k] A) : p (readCoord M i z) = weight M i (probe p z) := by
    induction z with
    | add _ _ hx hy => simp [hx, hy]
    | tmul c a =>
      change p (weight M i a • c) = weight M i (p c • a)
      simp [mul_comm]
  let y : M := ⟨probe p x, h p⟩
  have eq (i : Slot M) : p (readCoord M i x) = (Module.finBasis k M).repr y i :=
    (e i x).trans (weight_apply M i y)
  simpa only [combine, map_sum, probe_tmul, eq, map_smul, Submodule.subtype_apply] using
    congrArg M.subtype ((Module.finBasis k M).sum_repr y)

variable (A) in
/-- Apply a change of parameters to the first tensor factor. -/
def push (φ : C →ₐ[k] D) : C ⊗[k] A →ₐ[k] D ⊗[k] A :=
  Algebra.TensorProduct.map φ (AlgHom.id k A)

@[simp] lemma push_tmul (φ : C →ₐ[k] D) (c : C) (a : A) :
    push A φ (c ⊗ₜ[k] a) = φ c ⊗ₜ[k] a := rfl

lemma push_combine (φ : C →ₐ[k] D) (v : Slot M → C) :
    push A φ (combine M v) = combine M (fun i => φ (v i)) := by
  simp [combine]

end

lemma push_comp {E : Type u} [CommRing E] [Algebra k E] (φ : C →ₐ[k] D) (ψ : D →ₐ[k] E)
    (x : C ⊗[k] A) : push A ψ (push A φ x) = push A (ψ.comp φ) x := by
  induction x <;> simp_all

/-- Vanishing after specialization of a tensor is cut out by finitely many equations. -/
lemma tensor_equations (x : C ⊗[k] A) :
    ∃ I : Ideal C, I.FG ∧ ∀ {E : Type u} [CommRing E] [Algebra k E] (φ : C →ₐ[k] E),
      I ≤ RingHom.ker φ.toRingHom ↔ push A φ x = 0 := by
  let b := Module.Free.chooseBasis k A
  let f := TensorProduct.equivFinsuppOfBasisRight (M := C) b x
  refine ⟨Ideal.span (f '' (↑f.support : Set _)),
    Submodule.fg_span ((Finset.finite_toSet f.support).image f), ?_⟩
  intro E _ _ φ
  have e (i) (z : C ⊗[k] A) : TensorProduct.equivFinsuppOfBasisRight b (push A φ z) i =
      φ (TensorProduct.equivFinsuppOfBasisRight b z i) := by
    induction z <;> simp_all
  rw [Ideal.span_le]
  constructor
  · intro h
    apply (TensorProduct.equivFinsuppOfBasisRight (M := E) b).injective
    ext i
    rw [e, map_zero, Finsupp.zero_apply]
    change φ (f i) = 0
    by_cases hi : i ∈ f.support
    · exact h ⟨i, hi, rfl⟩
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  · rintro h _ ⟨i, _, rfl⟩
    change φ (TensorProduct.equivFinsuppOfBasisRight b x i) = 0
    rw [← e, h, map_zero, Finsupp.zero_apply]

end Langlands.Ngo.Hitchin.BunDiagonal
