import Langlands.Representation.Aubert.Connected.SmoothExchange
import Langlands.CategoryTheory.AdjunctionLiftProof

/-! # Smooth duality comparisons for the transported adjunctions -/

open CategoryTheory CategoryTheory.Category
universe u v
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.Aubert.General.RationalPointFamily.Connected

open Langlands.CategoryTheory.DualityExchange Langlands.CategoryTheory.AdjunctionLift
open Langlands.Aubert.General.RationalPointFamily.Connected.Finite

section
variable {C M : Type*} [Category* C] [Category* M] (d : C ≌ Cᵒᵖ) (e : M ≌ Mᵒᵖ)

/-- At an inverse image, the reversed comparison followed by the forward image
of the original comparison intertwines the two counits. -/
private theorem reverse_counit {F R : C ⥤ M} (a : d.inverse ⋙ F ≅ R.op ⋙ e.inverse) (X : Cᵒᵖ) :
    (reverseComparison d e a).hom.app (d.inverse.obj X) ≫ e.functor.map (a.hom.app X) ≫
      e.counit.app (R.op.obj X) = R.op.map (d.counit.app X) := by
  have hd : d.unitIso.inv.app (d.inverse.obj X) = d.inverse.map (d.counit.app X) := by
    rw [← cancel_epi (d.unit.app (d.inverse.obj X)), d.unit_inverse_comp]
    exact d.unitIso.hom_inv_id_app _
  simp only [reverseComparison, Iso.compInverseIso, Iso.symm_hom, Iso.trans_inv,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.rightUnitor_inv_app, id_comp, assoc, Equivalence.symm_unitIso, Equivalence.symm_inverse]
  rw [hd, ← e.functor.map_comp_assoc, assoc]
  erw [a.hom.naturality (d.counit.app X), Iso.inv_hom_id_app_assoc,
    e.counit_naturality]
  simp

variable {I : M ⥤ C} {S R : C ⥤ M} (a : I.op ⋙ d.inverse ≅ e.inverse ⋙ I)
    (b : d.inverse ⋙ S ≅ R.op ⋙ e.inverse)

/-- The mate for the adjunction transported along the inverse functors
recovers the comparison used in the restriction. -/
theorem standard_dual_mate (p : S ⊣ I) :
    secondToFirst p (dualAdjunction d e p a b) a.symm = b := by
  apply Iso.ext
  rw [secondToFirst, InductionMates.mates_symm_hom, Equiv.symm_apply_eq]
  symm
  apply (mate_iff_unit p (dualAdjunction d e p a b).op b a.symm).mpr
  intro X
  change p.unit.app (d.inverse.obj X) ≫ I.map (b.hom.app X) ≫ a.inv.app (R.op.obj X) =
    d.inverse.map ((p.restrictFullyFaithful (L := R.op) (R := I.op) d.fullyFaithfulInverse
      e.fullyFaithfulInverse b a.symm).unit.app X)
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  rfl

/-- Restriction along the forward functors also recovers the given comparison,
this time as the mate from the first adjunction to the second. -/
theorem opposite_dual_mate (p : R ⊣ I) :
    firstToSecond (oppositeDualAdjunction d e p a b) p a.symm = b := by
  let q := oppositeDualAdjunction d e p a b
  apply Iso.ext_inv
  rw [firstToSecond, InductionMates.mates_inv]
  apply (mate_iff_unit q p.op a.symm b).mpr
  intro Y
  unfold sigma
  -- Compute the unit in the category where the restriction was taken.
  apply e.functor.map_injective
  rw [← cancel_mono (e.counit.app (R.op.obj (I.op.obj Y))), e.functor.map_comp,
    e.functor.map_comp, assoc, assoc]
  erw [e.counit_naturality (p.op.unit.app Y)]
  unfold q oppositeDualAdjunction
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  dsimp only [Iso.symm_hom, Functor.comp_obj, Functor.id_obj]
  rw [assoc, assoc, ← dsimp% (reverseComparison d e b).hom.naturality_assoc (a.inv.app Y)]
  erw [reverse_counit d e b (I.op.obj Y), ← R.op.map_comp, ← R.op.map_comp,
    reverse_counit e d a.symm Y, ← p.op.unit_naturality (e.counit.app Y)]
  rfl

private theorem exchanges_of_mates (l : I ⊣ R) (r : S ⊣ I)
    {D : Cᵒᵖ ⥤ C} {E : Mᵒᵖ ⥤ M} [D.IsEquivalence] [E.IsEquivalence]
    (φ : E ⋙ I ≅ I.op ⋙ D) :
    Exchanges l r l r φ (firstToSecond l r φ) (secondToFirst r l φ) :=
  ⟨⟨InductionMates.mates_unit l r.op φ, InductionMates.mates_counit l r.op φ⟩,
    InductionMates.mates_symm_unit r l.op φ, InductionMates.mates_symm_counit r l.op φ⟩

end

/-- Both indicated smooth-dual mates are `Finite.jacquetDual`, with the unit
and counit equations for each orientation of induction. -/
theorem rationalSmoothExchange : RationalSmoothExchangeStatement.{u,v} := by
  intro k _ _ _ _ G hG T i ν hi hν K
  have := hG.isAffineHom
  let hL := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  have : (rationalFiniteLengthContragredient.{u,max (u+1) v} hG).IsEquivalence :=
    inferInstanceAs ((Finite.dual.{u,v} hG).inverse.IsEquivalence)
  have : (rationalFiniteLengthContragredient.{u,max (u+1) v} hL).IsEquivalence :=
    inferInstanceAs ((Finite.dual.{u,v} hL).inverse.IsEquivalence)
  intro a a' b b' p q z
  have h : secondToFirst b a p = z :=
    standard_dual_mate (Finite.dual.{u,v} hG) (Finite.dual.{u,v} hL) p.symm z b
  have h' : firstToSecond a' b' q = z :=
    opposite_dual_mate (Finite.dual.{u,v} hG) (Finite.dual.{u,v} hL) q.symm z b'
  refine ⟨h, h', ?_, ?_⟩
  · rw [← h]
    exact exchanges_of_mates a b p
  · rw [← h']
    exact exchanges_of_mates a' b' q

end Langlands.Aubert.General.RationalPointFamily.Connected
