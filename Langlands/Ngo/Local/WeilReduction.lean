import Langlands.Ngo.Local.TameWeilQuotient
import Langlands.GroupScheme.HenselianComponents
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Special fibre components of a fixed Weil model -/

universe u v w

namespace Langlands.Ngo.Local

open CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj HenselianComponents

/-- A section reduces into the identity component of a smooth affine fixed Weil
model if and only if its value at the chosen branch is neutral in the fixed torus. -/
def WeilReductionStatement : Prop :=
  ∀ {R K B X : Type u} [CommRing R] [Field K] [Algebra R K] [IsAlgClosed K]
    [CommRing B] [Algebra R B] [Module.Finite R B]
    [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] {W : Type v} [Group W] [Finite W]
    (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X)) (p : B →ₐ[R] K),
    (Nat.card W : K) ≠ 0 → (∀ q : B →ₐ[R] K, ∃ w, ∀ z, q z = p (ρ w z)) →
    ∀ {I : Type w} [Group I] (π : I →* W) (α : Representation ℤ I X)
      (hα : ∀ i x, α i x = τ (π i) x)
      (hp : ∀ w, (∀ z, p (ρ w z) = p z) ↔ w ∈ π.range)
      (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
      (d : G.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ),
    let red := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of R) (Algebra.ofId R K))
    let ev := neronEvaluation ρ τ π.range p (fun w hw => (hp w).mpr hw) K
    ∀ x : rationalPoints G,
    let q := d.hom.app (CommAlgCat.of (CommRingCat.of R) R) (rationalPointEquiv R G.X x)
    reductionComponent K G x = 1 ↔
      fixedTorusSpecPoint α (inertiaFixedPoint τ π α hα (ev (red q))) ∈
        connectedComponent (fixedTorusSpecPoint α (1 : fixedDualPoints α K))

end Langlands.Ngo.Local
