import Langlands.Ngo.Hitchin.TameSheetLoop

/-! # A point parameter on a normalized branch of a formal disc -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The generic test of an integral branch carries the prescribed rotation.
A point parameter has order one there, and order zero on translates moving the mark. -/
def DiscSheetStatement : Prop :=
  ∀ {k : Type u} [Field k] {X Z : Over (Spec (.of k))} (p : Z ⟶ X) [IsFinite p.left]
    {H : CommGroupScheme X.left} {D : NeutralKernel.Support (X := X) H} {v₀ : D.bad}
    (d : D.Disc v₀) {J : CommGroupScheme X.left} (E : UnitRestriction p.left J)
    (y : Z.left) (hy : IsClosed {y}) (x : d.loops J), d.IsParameter p E y hy x →
    ∀ {G : Type v} [Group G] (τ : G →* Aut (Over.mk p.left)) (h : G),
      (∀ g, (τ g).asIso.hom.left y = y → g ∈ Subgroup.zpowers h) →
    ∀ {F : Type u} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
      [IsScalarTower (PowerSeries k) (LaurentSeries k) F] [FiniteDimensional (LaurentSeries k) F]
      (c : Coordinates k F) (θ : F ≃ₐ[LaurentSeries k] F),
    let B := integralClosure (PowerSeries k) F
    ∀ [IsLocalRing B] (m : Spec (.of B) ⟶ Z.left)
      (hm : m ≫ p.left = Spec.algebraMap (PowerSeries k) B ≫ d.p)
      [Mono (pullback.lift (Spec.algebraMap (PowerSeries k) B) m hm.symm)],
      m (IsLocalRing.closedPoint B) = y →
    ∀ (ψ : B →ₐ[PowerSeries k] B),
      (∀ a, algebraMap B F (ψ a) = θ (algebraMap B F a)) →
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ m = m ≫ (τ h⁻¹).asIso.hom.left →
    let T := Over.mk (Spec.algebraMap (PowerSeries k) F ≫ d.p)
    let r := (Scheme.ΓSpecIso (.of F)).hom.hom
    ∃ (l : T ⟶ Over.mk p.left) (f : T ⟶ d.overlap) (β : T ⟶ T),
      l.left = Spec.algebraMap B F ≫ m ∧ f.left = Spec.algebraMap (LaurentSeries k) F ∧
      β.left = Spec.map (CommRingCat.ofHom θ.toRingHom) ∧ β ≫ f = f ∧
      β ≫ l = l ≫ (τ h⁻¹).asIso.hom ∧ (∀ z, r (β.left.appTop z) = θ (r z)) ∧
      let a := d.loopValues E τ l f r x
      (tameOrder c (a 1)).toAdd = 1 ∧ ∀ g, g ∉ Subgroup.zpowers h → tameOrder c (a g) = 1

end Langlands.Ngo.Hitchin
