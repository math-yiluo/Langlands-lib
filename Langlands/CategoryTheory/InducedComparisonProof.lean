import Langlands.CategoryTheory.InducedComparison
import Langlands.CategoryTheory.AdjunctionLiftProof
import Langlands.CategoryTheory.CounitDescentProof

/-! # The action test on induced objects -/

open CategoryTheory CategoryTheory.Category

namespace Langlands.CategoryTheory.AdjunctionLift

universe vA vB vA' vB' uA uB uA' uB'

section
variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
  (a : i ⊣ r) (a' : i' ⊣ r') {F E : A' ⥤ A} {Fb Eb : B' ⥤ B}
  (φF : Fb ⋙ i ≅ i' ⋙ F) (ψF : F ⋙ r ≅ r' ⋙ Fb)
  (φE : Eb ⋙ i ≅ i' ⋙ E) (ψE : E ⋙ r ≅ r' ⋙ Eb) (α : Fb ≅ Eb)

private theorem comparison_square (Y : B') :
    φF.hom.app Y ≫ (inducedComparison φF φE α).hom.app Y =
      i.map (α.hom.app Y) ≫ φE.hom.app Y := by
  simp [inducedComparison]

/-- The image of a counit tests the square on right adjoints at one object. -/
theorem counit_square_iff (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (X : A') (f : F.obj X ⟶ E.obj X) :
    (r.map f ≫ ψE.hom.app X = ψF.hom.app X ≫ α.hom.app (r'.obj X)) ↔
    F.map (a'.counit.app X) ≫ f =
      (inducedComparison φF φE α).hom.app (r'.obj X) ≫ E.map (a'.counit.app X) := by
  have tr := a.homEquiv_naturality_right_square_iff (α.hom.app (r'.obj X))
    (ψE.inv.app X) (ψF.inv.app X) f
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    ← (mate_iff_counit a a' φF ψF).mpr hF, ← (mate_iff_counit a a' φE ψE).mpr hE,
    mateEquiv_counit, mateEquiv_counit] at tr
  conv_rhs => rw [← cancel_epi (φF.hom.app (r'.obj X)), ← assoc, ← assoc,
    comparison_square, assoc (i.map _), eq_comm, tr]
  conv_lhs => rw [← cancel_epi (ψF.inv.app X), ← cancel_mono (ψE.inv.app X)]
  simp only [assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Functor.comp_obj, comp_id,
    (mate_iff_counit a a' φF ψF).mpr hF, (mate_iff_counit a a' φE ψE).mpr hE]
  exact eq_comm

private theorem action_iff (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE) :
    let γ := inducedComparison φF φE α
    Intertwines φF ψF φE ψE α ↔ ∀ Z : B',
      F.map (a'.counit.app (i'.obj Z)) ≫ γ.hom.app Z =
        γ.hom.app (r'.obj (i'.obj Z)) ≫ E.map (a'.counit.app (i'.obj Z)) := by
  intro γ
  apply forall_congr'
  intro Z
  rw [← counit_square_iff a a' φF ψF φE ψE α hF hE]
  conv_rhs => rw [← cancel_epi (r.map (φF.hom.app Z)), ← assoc, ← r.map_comp,
    comparison_square, r.map_comp]
  simp only [sigma, assoc]
  exact eq_comm

private theorem lift_iff (hF : CounitCompat a a' φF ψF) (hE : CounitCompat a a' φE ψE)
    (β : F ≅ E) : IsLift φF ψF φE ψE α β ↔
      Functor.isoWhiskerLeft i' β = inducedComparison φF φE α := by
  constructor
  · intro h
    ext Y
    change β.hom.app (i'.obj Y) = _
    rw [← cancel_epi (φF.hom.app Y), comparison_square, h.1]
  · intro h
    refine ⟨?_, ?_⟩
    · intro Y
      have hx := comparison_square φF φE α Y
      rw [← h] at hx
      exact hx
    · intro X
      rw [counit_square_iff a a' φF ψF φE ψE α hF hE, ← h]
      exact β.hom.naturality _

end

/-- The counit and full image tests for the action, and uniqueness of a compatible
extension when all epis in the target are regular and the right adjoint is faithful. -/
theorem inducedComparison_criterion :
    InducedComparisonStatement.{vA,vB,vA',vB',uA,uB,uA',uB'} := by
  intro A B A' B' _ _ _ _ i r i' r' a a' F E Fb Eb φF ψF φE ψE α hF hE γ
  have test := action_iff a a' φF ψF φE ψE α hF hE
  have all : Intertwines φF ψF φE ψE α ↔ RespectsInducedMaps φF φE α :=
    test.trans (naturalOnImage_iff_counit a' γ).symm
  have lift := lift_iff a a' φF ψF φE ψE α hF hE
  refine ⟨test, all, lift, ?_⟩
  intro reg faith
  rw [← all]
  constructor
  · intro h
    have e := (presentation a).1 reg faith
    obtain ⟨β, hb, hu⟩ := existsUnique_iso_of_regular a a' e hF hE h
    exact ⟨β, (lift β).mp hb, fun δ hd => hu δ ((lift δ).mpr hd)⟩
  · rintro ⟨β, hb, _⟩
    exact necessity ((lift β).mpr hb)

end Langlands.CategoryTheory.AdjunctionLift
