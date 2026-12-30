import Langlands.GroupTheory.ExtensionPushout
import Langlands.Cohomology.Tate.FreeTensorCupStatement

/-! # Transport of Tate classes for pushouts of extensions -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open GroupExtensionPushout NormalizedTwoCocycle Tate

universe u v v'

variable {W : Type v} {W' : Type v'} {G A : Type u} [Group W] [Group W']
  [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- A quotient and kernel homomorphism whose normalized factor sets are Tate classes. -/
structure TatePushout (W : Type v) (G A : Type u) [Group W] [Group G] [CommGroup A]
    [MulDistribMulAction G A] where
  q : W →* G
  onto : Function.Surjective q
  r : q.ker →* A
  conj : ∀ (x : W) (n : q.ker), r (conjugateKernel q x n) = q x • r n
  tate : ∀ [Fintype G] (s : Section q),
    IsTateClass (coefficientRepresentation G A) (s.cocycle r conj).cohomologyClass

namespace TatePushout

variable (D : TatePushout W G A) (e : W ≃* W') (q : W' →* G)
  (he : ∀ w, q (e w) = D.q w)

/-- The induced map on the kernels of two identified projections. -/
def kernelMap : D.q.ker →* q.ker :=
  (e.toMonoidHom.comp D.q.ker.subtype).codRestrict q.ker fun n => by
    change q (e n.val) = 1
    rw [he]
    exact n.property

include he in
theorem onto_of_equiv : Function.Surjective q := by
  intro g
  obtain ⟨x, hx⟩ := D.onto g
  exact ⟨e x, (he x).trans hx⟩

theorem kernelMap_surjective : Function.Surjective (D.kernelMap e q he) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ⟨⟨y, (he y).symm.trans hx⟩, rfl⟩

variable (r : q.ker →* A) (hr : ∀ n, r (D.kernelMap e q he n) = (D.r n)⁻¹)

include hr in
theorem conj_of_inverse (x : W') (n : q.ker) : r (conjugateKernel q x n) = q x • r n := by
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨k, rfl⟩ := D.kernelMap_surjective e q he n
  have hk : conjugateKernel q (e y) (D.kernelMap e q he k) =
      D.kernelMap e q he (conjugateKernel D.q y k) := by
    apply Subtype.ext
    change e y * e k.val * (e y)⁻¹ = e (y * k.val * y⁻¹)
    simp
  rw [hk, hr, D.conj, he, hr, smul_inv']

/-- Pull back a normalized section through an equivalence of projection domains. -/
def sectionOfEquiv (s : Section q) : Section D.q where
  toFun g := e.symm (s g)
  right_inv g := by rw [← he, e.apply_symm_apply, s.map_apply]
  normalized := by simp

include hr in
theorem class_of_inverse (hr' : ∀ (x : W') (n : q.ker), r (conjugateKernel q x n) = q x • r n)
    (s : Section q) :
    (s.cocycle r hr').cohomologyClass =
      -((D.sectionOfEquiv e q he s).cocycle D.r D.conj).cohomologyClass := by
  unfold cohomologyClass
  rw [← map_neg]
  congr 1
  apply Subtype.ext
  funext ⟨g, h⟩
  let t := D.sectionOfEquiv e q he s
  have hk : s.factorKernel g h = D.kernelMap e q he (t.factorKernel g h) := by
    apply Subtype.ext
    change s g * s h * (s (g * h))⁻¹ = e (e.symm (s g) * e.symm (s h) * (e.symm (s (g * h)))⁻¹)
    simp
  change Additive.ofMul (r (s.factorKernel g h)) = -Additive.ofMul (D.r (t.factorKernel g h))
  rw [hk, hr]
  rfl

include hr in
theorem tate_of_inverse [Fintype G]
    (hr' : ∀ (x : W') (n : q.ker), r (conjugateKernel q x n) = q x • r n)
    (s : Section q) : IsTateClass (coefficientRepresentation G A) (s.cocycle r hr').cohomologyClass := by
  rw [D.class_of_inverse e q he r hr hr']
  intro H
  obtain ⟨h₁, h₂, h₃⟩ := D.tate (D.sectionOfEquiv e q he s) H
  rw [map_neg, addOrderOf_neg]
  refine ⟨h₁, h₂, fun y => ?_⟩
  obtain ⟨k, hk⟩ := h₃ y
  exact ⟨-k, by rw [neg_smul, smul_neg, neg_neg, ← hk]⟩

end TatePushout
end Langlands.Endoscopy.TorusLLC
