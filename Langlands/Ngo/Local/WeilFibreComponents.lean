import Langlands.Ngo.Local.TameWeilQuotient

/-! # Detecting the neutral component by evaluation at a branch -/

universe u v w

namespace Langlands.Ngo.Local

open _root_.CategoryTheory GroupScheme

/-- A point is neutral after evaluation at a branch exactly when every group
homomorphism constant in integral families kills it. The stabilizer is given
as the image of a group, to allow the inertia action on the lattice. -/
def WeilFibreComponentsStatement : Prop :=
  ∀ {K C X : Type u} [Field K] [IsAlgClosed K] [CommRing C] [Algebra K C] [Module.Finite K C]
    [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] {W : Type v} [Group W] [Finite W]
    (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X)) (p : C →ₐ[K] K),
    (Nat.card W : K) ≠ 0 → (∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z)) →
    ∀ {I : Type w} [Group I] (π : I →* W) (α : Representation ℤ I X)
      (hα : ∀ i x, α i x = τ (π i) x)
      (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ π.range),
    let k := CommAlgCat.of (CommRingCat.of K) K
    let ev := neronEvaluation ρ τ π.range p (fun w hw => (hp w).mpr hw) K
    ∀ z : FixedWeil.points ρ τ k,
      fixedTorusSpecPoint α (inertiaFixedPoint τ π α hα (ev z)) ∈
        connectedComponent (fixedTorusSpecPoint α (1 : fixedDualPoints α K)) ↔
      ∀ {Λ : Type u} [Group Λ] (φ : FixedWeil.points ρ τ k →* Λ),
        (∀ (A : CommAlgCat.{u} (CommRingCat.of K)) [IsDomain A]
          (f g : A ⟶ k) (y : FixedWeil.points ρ τ A),
            φ (FixedWeil.map ρ τ f y) = φ (FixedWeil.map ρ τ g y)) → φ z = 1

end Langlands.Ngo.Local
