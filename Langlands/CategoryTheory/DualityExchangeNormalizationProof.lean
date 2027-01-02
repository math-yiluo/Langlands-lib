import Langlands.CategoryTheory.DualityExchangeNormalization
import Langlands.CategoryTheory.AdjunctionLiftProof
import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate

/-! # Normalization and naturality of the two opposite comparisons -/

open CategoryTheory CategoryTheory.Category

namespace Langlands.CategoryTheory.DualityExchange

open AdjunctionLift

universe vC vM uC uM

section
variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
    (a : i ⊣ r) (a' : i' ⊣ r') {F E : A' ⥤ A} {Fb Eb : B' ⥤ B}
    {φ : Fb ⋙ i ≅ i' ⋙ F} {ψ : F ⋙ r ≅ r' ⋙ Fb}
    {θ : Eb ⋙ i ≅ i' ⋙ E} {χ : E ⋙ r ≅ r' ⋙ Eb}

/-- Naturality of one comparison is equivalent to naturality of its mate. -/
theorem squares_iff (hF : mateEquiv a' a φ.hom = ψ.inv)
    (hE : mateEquiv a' a θ.hom = χ.inv) (α : Fb ≅ Eb) (β : F ≅ E) :
    (∀ Y : B', φ.hom.app Y ≫ β.hom.app (i'.obj Y) = i.map (α.hom.app Y) ≫ θ.hom.app Y) ↔
    (∀ X : A', r.map (β.hom.app X) ≫ χ.hom.app X = ψ.hom.app X ≫ α.hom.app (r'.obj X)) := by
  have hl : (∀ Y : B', φ.hom.app Y ≫ β.hom.app (i'.obj Y) =
      i.map (α.hom.app Y) ≫ θ.hom.app Y) ↔
      φ.hom ≫ Functor.whiskerLeft i' β.hom = Functor.whiskerRight α.hom i ≫ θ.hom :=
    ⟨fun h => NatTrans.ext (funext h), fun h Y => NatTrans.congr_app h Y⟩
  rw [hl, ← (mateEquiv a' a).injective.eq_iff, mateEquiv_comp_whiskerLeft,
    mateEquiv_whiskerRight_comp, hF, hE, Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv,
    NatTrans.ext_iff, funext_iff]
  rfl

private theorem correct_iff {Z : Type*} [Category* Z] {X Y : Z} (p q : X ≅ Y) (u : Y ≅ Y) :
    p ≪≫ u = q ↔ u = p.symm ≪≫ q := by
  constructor
  · rintro rfl
    exact (Iso.symm_self_id_assoc _ _).symm
  · rintro rfl
    exact Iso.self_symm_id_assoc _ _

end

/-- For a fixed induction comparison, the two mates exchange the four adjunction
maps. Each Jacquet comparison has a unique correction, and any change of dualities
preserving the induction comparison intertwines the corrected comparisons. -/
theorem normalization : NormalizationStatement.{vC,vM,uC,uM} := by
  intro C M _ _ i i' r s r' s' a b a' b' D d _ _ φ ρ σ R S
  have left (x : D ⋙ r ≅ s'.op ⋙ d) : mateEquiv b'.op a φ.hom = x.inv ↔ x = R :=
    ⟨fun h => Iso.ext_inv h.symm, fun h => by rw [h]; rfl⟩
  have right (x : D ⋙ s ≅ r'.op ⋙ d) : mateEquiv a'.op b x.hom = φ.inv ↔ x = S := by
    rw [← Equiv.eq_symm_apply]
    exact ⟨fun h => Iso.ext h, fun h => by rw [h]; rfl⟩
  have hR := (left R).mpr rfl
  have hS := (right S).mpr rfl
  have hu := fun x => (mate_iff_unit a b'.op φ x).symm.trans (left x)
  have hc := fun x => (mate_iff_counit a b'.op φ x).symm.trans (left x)
  have ku := fun x => (mate_iff_unit b a'.op x φ).symm.trans (right x)
  have kc := fun x => (mate_iff_counit b a'.op x φ).symm.trans (right x)
  refine ⟨⟨⟨(hu R).mpr rfl, (hc R).mpr rfl⟩, (ku S).mpr rfl, (kc S).mpr rfl⟩,
    ⟨hu ρ, hc ρ⟩, ⟨ku σ, kc σ⟩, ?_, ?_⟩
  · intro u v
    unfold Exchanges
    rw [hu, hc, ku, kc, and_self, and_self, correct_iff, correct_iff]
  · intro E e _ _ θ α β h
    have hT : mateEquiv a'.op b (secondToFirst b a' θ).hom = θ.inv :=
      (mateEquiv a'.op b).apply_symm_apply _
    exact ⟨⟨h, (squares_iff a b'.op hR (InductionMates.mates_inv a b'.op θ).symm α β).mp h⟩,
      ⟨(squares_iff b a'.op hS hT β α).mpr (fun Y => (h Y).symm), fun Y => (h Y).symm⟩⟩

end Langlands.CategoryTheory.DualityExchange
