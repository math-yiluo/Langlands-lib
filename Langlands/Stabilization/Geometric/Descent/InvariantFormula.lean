import Langlands.Stabilization.Geometric.Frame
import Langlands.Algebra.GaloisAlgebraDescentInfinite
import Langlands.AlgebraicGeometry.DvrStableNormalization.SpecTensorSquare
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent

/-! # Descent of natural formulas on affine schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.GaloisAlgebraDescent
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

universe u

variable {F : Type u} [Field F] [CharZero F]
  {X Y : Over (Spec (CommRingCat.of F))}

/-- A rule on points after extending scalars to an algebraic closure,
natural in test schemes and unchanged by a Galois automorphism. -/
structure InvariantFormula (X Y : Over (Spec (CommRingCat.of F))) where
  eval : ∀ {T : Over (Spec (CommRingCat.of F))}, (T ⟶ barSpec F) → (T ⟶ X) → (T ⟶ Y)
  natural : ∀ {T T' : Over (Spec (CommRingCat.of F))} (t : T' ⟶ T)
      (a : T ⟶ barSpec F) (x : T ⟶ X), t ≫ eval a x = eval (t ≫ a) (t ≫ x)
  invariant : ∀ (σ : Field.absoluteGaloisGroup F)
      {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ X),
      eval (a ≫ galArrow σ) x = eval a x

namespace InvariantFormula

variable (P : InvariantFormula X Y) [IsAffine Y.left]

local notation "K" => AlgebraicClosure F

private theorem descendPoint (A : Type u) [CommRing A] [Algebra F A]
    (x : ringTest F A ⟶ X) :
    ∃ y : ringTest F A ⟶ Y,
      ringTestMap F (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A) ≫ y =
        P.eval (ringTestMap F (Algebra.TensorProduct.includeLeft : K →ₐ[F] K ⊗[F] A))
          (ringTestMap F (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A) ≫ x) := by
  let i : K →ₐ[F] K ⊗[F] A := Algebra.TensorProduct.includeLeft
  let j : A →ₐ[F] K ⊗[F] A := Algebra.TensorProduct.includeRight
  let z : RingPoint F Y (K ⊗[F] A) :=
    P.eval (ringTestMap F i) (ringTestMap F j ≫ x)
  have fix (σ : K ≃ₐ[F] K) : z.changeRing (coefficientConjugate F K A σ) = z := by
    let s := coefficientConjugate F K A σ
    have hi : ringTestMap F s ≫ ringTestMap F i =
        ringTestMap F i ≫ galArrow (F := F) σ := by
      change _ = ringTestMap F i ≫ ringTestMap F σ.toAlgHom
      rw [← ringTestMap_comp, ← ringTestMap_comp]
      rfl
    have hj : ringTestMap F s ≫ ringTestMap F j = ringTestMap F j := by
      rw [← ringTestMap_comp]
      exact congrArg (ringTestMap F) (AlgHom.ext fun a => by
        change (σ 1 ⊗ₜ[F] a : K ⊗[F] A) = 1 ⊗ₜ[F] a
        rw [map_one])
    change ringTestMap F s ≫ P.eval (ringTestMap F i) (ringTestMap F j ≫ x) = _
    rw [P.natural, hi, ← Category.assoc, hj]
    exact P.invariant σ _ _
  have hr (a : AffineCoordinateRing F Y) :
      affineSchemePointEquiv F Y (K ⊗[F] A) z a ∈ j.range := by
    apply (mem_range_includeRight_iff_of_isGalois F K A _).mpr
    intro σ
    have h := congrArg (affineSchemePointEquiv F Y (K ⊗[F] A)) (fix σ)
    rw [affineSchemePointEquiv_changeRing] at h
    exact congrArg (fun w => w a) h
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  exact ⟨_, IntegralModel.affinePointLift_changeRing Y j hj z hr⟩

open Langlands.AlgebraicGeometry.DvrStableNormalization

/-- A Galois-invariant rule on points of affine schemes is induced by
a morphism over the ground field. -/
theorem exists_hom [IsAffine X.left] :
    ∃ f : X ⟶ Y, ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
      (x : T ⟶ X), x ≫ f = P.eval a x := by
  let A := Γ(X.left, ⊤)
  let := (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).toAlgebra
  let e : X ≅ ringTest F A := Over.isoMk X.left.isoSpec (hom_eq_isoSpec_comp X).symm
  let i := ringTestMap F (Algebra.TensorProduct.includeLeft : K →ₐ[F] K ⊗[F] A)
  let j := ringTestMap F (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A)
  obtain ⟨y, hy⟩ := P.descendPoint A e.inv
  refine ⟨e.hom ≫ y, fun {T} a x => ?_⟩
  have pb : IsPullback (j ≫ e.inv).left i.left X.hom (barSpec F).hom :=
    isPullback_spec_tensor X K
  have w : x.left ≫ X.hom = a.left ≫ (barSpec F).hom := by rw [Over.w, Over.w]
  let t : T ⟶ ringTest F (K ⊗[F] A) := Over.homMk (pb.lift x.left a.left w) (by
    rw [← Over.w i, ← Category.assoc, pb.lift_snd]
    exact Over.w a)
  have hx : t ≫ j ≫ e.inv = x := Over.OverMorphism.ext (pb.lift_fst _ _ _)
  have ha : t ≫ i = a := Over.OverMorphism.ext (pb.lift_snd _ _ _)
  have h := P.natural t i (j ≫ e.inv)
  rw [ha, hx, ← hy] at h
  rw [← h, ← hx]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end InvariantFormula
end Langlands.Stabilization.Geometric.Descent
