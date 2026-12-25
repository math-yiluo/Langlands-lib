import Langlands.GroupScheme.Torus.BoundedProduct

/-! # The product formula for the values of weight vectors -/

universe u v
open CategoryTheory
open Langlands.CommutativeAlgebra.StronglyGraded

namespace Langlands.GroupScheme.CharacterAction

private theorem eval_weight {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M]
    {A C : CommAlgCat.{u} R} (a : Action (M := M) A) (t : Multiplicative M →* Cˣ)
    (g : A ⟶ C) {m : M} {z : A} (hz : z ∈ component (c := (coaction a).hom.toRingHom) m) :
    (a.act t g).hom z = g.hom z * (t (.ofAdd m) : C) := by
  rw [act_eq_coaction_evaluate]
  change (evaluate g t).hom ((coaction a).hom z) = _
  change (coaction a).hom z = AddMonoidAlgebra.single m z at hz
  rw [hz, evaluate_single]

/-- Bound the product translate one homogeneous summand at a time. -/
theorem boundedProduct : BoundedProductStatement.{u,v} := by
  intro R M _ A C a B I _ hB g t ht z
  have h (m : M) (x : A) (hx : x ∈ component (c := (coaction a).hom.toRingHom) m) :
      (a.act (∏ i, t i) g).hom x ∈ B := by
    apply hB
    have e : (a.act (∏ i, t i) g).hom x ^ Fintype.card I =
        ∏ i, (a.act (t i ^ Fintype.card I) g).hom x := by
      simp only [eval_weight a _ g hx, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
        Units.val_pow_eq_pow_val, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Finset.prod_pow, mul_pow]
      rw [show ((∏ i, t i (.ofAdd m) : Cˣ) : C) = ∏ i, (t i (.ofAdd m) : C) from
        map_prod (Units.coeHom C) _ _]
    rw [e]
    exact B.prod_mem fun i _ => ht i x
  rw [← sum_projection (isGrading_coaction a) z, map_sum]
  exact B.sum_mem fun m _ => h m _ (projection_mem (isGrading_coaction a) m z)

end Langlands.GroupScheme.CharacterAction
