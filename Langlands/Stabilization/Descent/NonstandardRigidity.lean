import Langlands.Stabilization.Descent.NonstandardProfiles

/-! # Rigidity of simple components with nonconstant scale -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- Equality of images on a nonconstant component forces pointwise
agreement. Consequently an equivariant inclusion into that component
cannot increase the number of Galois translates. -/
def NonstandardRigidityStatement : Prop :=
  ∀ (F : Type) [Field F] (A B : Pinned F) (T : Triple A B) (r : Vertex B),
    ¬Profile (scales T r) .identity →
    (∀ a b : B.datum.datum.Aut,
      (fun i : Vertex B => a.indexEquiv i.val) '' component r =
        (fun i : Vertex B => b.indexEquiv i.val) '' component r →
      ∀ i ∈ component r, a.indexEquiv i.val = b.indexEquiv i.val) ∧
    ∀ (C : Pinned F) (s : Vertex C) (e : C.datum.I ↪ B.datum.I),
      (∀ x ∈ component s, ∃ y ∈ component r, ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        e ((C.pin.galoisAction σ).indexEquiv x.val) = (B.pin.galoisAction σ).indexEquiv y.val) →
      degree s ≤ degree r

end Langlands.Stabilization.Descent.Nonstandard
