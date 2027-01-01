import Mathlib.CategoryTheory.Adjunction.Opposites
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates

/-! # Mates of induction and restriction isomorphisms across equivalences -/

noncomputable section
namespace CategoryTheory.InductionMates

universe vA vB vA' vB' uA uB uA' uB'

section
variable {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
  [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
  {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
  (a : i ⊣ r) (a' : i' ⊣ r') {H : A' ⥤ A} {Hb : B' ⥤ B}

/-- Transposition commutes with passing to the opposite adjunctions and reversing
arrows in the square. -/
theorem unop_mate_op (f : r' ⋙ Hb ⟶ H ⋙ r) :
    NatTrans.unop (mateEquiv a'.op a.op (G := H.op) (H := Hb.op) (NatTrans.op f)) =
      (mateEquiv a' a).symm f := by
  ext X
  simp [mateEquiv]

variable [H.IsEquivalence] [Hb.IsEquivalence]

/-- Invertibility for the inverse mates correspondence with equivalences on the sides. -/
theorem isIso_symm_mate (f : r' ⋙ Hb ⟶ H ⋙ r) [IsIso f] :
    IsIso ((mateEquiv a' a).symm f) := by
  rw [← unop_mate_op]
  have := isIso_mateEquiv_of_isEquivalence a'.op a.op (G := H.op) (H := Hb.op) (NatTrans.op f)
  exact (NatIso.unop (asIso (mateEquiv a'.op a.op (G := H.op) (H := Hb.op) (NatTrans.op f)))).isIso_hom

/-- The square on the right adjoints is oriented so that its inverse is the mate
of the forward square on the left adjoints. -/
def mates : (Hb ⋙ i ≅ i' ⋙ H) ≃ (H ⋙ r ≅ r' ⋙ Hb) where
  toFun φ := by
    have := isIso_mateEquiv_of_isEquivalence a' a φ.hom
    exact (asIso (mateEquiv a' a φ.hom)).symm
  invFun ψ := by
    have := isIso_symm_mate a a' ψ.inv
    exact asIso ((mateEquiv a' a).symm ψ.inv)
  left_inv φ := Iso.ext ((mateEquiv a' a).symm_apply_apply φ.hom)
  right_inv ψ := Iso.ext_inv ((mateEquiv a' a).apply_symm_apply ψ.inv)

theorem mates_inv (φ : Hb ⋙ i ≅ i' ⋙ H) :
    (mates a a' φ).inv = mateEquiv a' a φ.hom := rfl

theorem mates_symm_hom (ψ : H ⋙ r ≅ r' ⋙ Hb) :
    ((mates a a').symm ψ).hom = (mateEquiv a' a).symm ψ.inv := rfl

/-- Component of the counit after transport. -/
theorem mates_counit (φ : Hb ⋙ i ≅ i' ⋙ H) (X : A') :
    i.map ((mates a a' φ).hom.app X) ≫ φ.hom.app (r'.obj X) ≫ H.map (a'.counit.app X) =
      a.counit.app (H.obj X) := by
  rw [← mateEquiv_counit a' a φ.hom X, ← mates_inv, ← Category.assoc, ← i.map_comp,
    Iso.hom_inv_id_app, i.map_id, Category.id_comp]

/-- Component of the unit after transport. -/
theorem mates_unit (φ : Hb ⋙ i ≅ i' ⋙ H) (Y : B') :
    a.unit.app (Hb.obj Y) ≫ r.map (φ.hom.app Y) ≫ (mates a a' φ).hom.app (i'.obj Y) =
      Hb.map (a'.unit.app Y) := by
  have h := unit_mateEquiv a' a φ.hom Y
  simp only [Functor.id_obj, Functor.comp_obj] at h
  rw [← Category.assoc, ← h, ← mates_inv,
    Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The inverse correspondence transports the counit with the same convention. -/
theorem mates_symm_counit (ψ : H ⋙ r ≅ r' ⋙ Hb) (X : A') :
    i.map (ψ.hom.app X) ≫ ((mates a a').symm ψ).hom.app (r'.obj X) ≫ H.map (a'.counit.app X) =
      a.counit.app (H.obj X) := by
  simpa only [Equiv.apply_symm_apply] using mates_counit a a' ((mates a a').symm ψ) X

/-- The inverse correspondence transports the unit with the same convention. -/
theorem mates_symm_unit (ψ : H ⋙ r ≅ r' ⋙ Hb) (Y : B') :
    a.unit.app (Hb.obj Y) ≫ r.map (((mates a a').symm ψ).hom.app Y) ≫ ψ.hom.app (i'.obj Y) =
      Hb.map (a'.unit.app Y) := by
  simpa only [Equiv.apply_symm_apply] using mates_unit a a' ((mates a a').symm ψ) Y

end

section
variable {A : Type uA} {B : Type uB} [Category.{vA} A] [Category.{vB} B]
  {i i' : B ⥤ A} {r r' : A ⥤ B}
  (a : i ⊣ r) (a' : i' ⊣ r') (b : r' ⊣ i) (b' : r ⊣ i')
  {H : A ⥤ A} {Hb : B ⥤ B} [H.IsEquivalence] [Hb.IsEquivalence]
  (φ : Hb ⋙ i ≅ i' ⋙ H)

/-- Compare the induction map obtained by four successive transpositions with
the initial one. All four given adjunction structures enter the automorphism. -/
def rotation : Hb ⋙ i ≅ Hb ⋙ i :=
  mates b b' (mates a' a (mates b' b (mates a a' φ))) ≪≫ φ.symm

/-- The two ways to get the comparison on `r'` agree exactly when the
four transpositions recover the initial comparison on `i`. -/
theorem rotation_eq_refl_iff :
    rotation a a' b b' φ = Iso.refl _ ↔
      mates a' a (mates b' b (mates a a' φ)) = (mates b b').symm φ := by
  rw [← Equiv.apply_eq_iff_eq (mates b b'), Equiv.apply_symm_apply]
  unfold rotation
  constructor
  · intro h
    simpa using congrArg (fun e => e ≪≫ φ) h
  · intro h
    rw [h]
    simp

end
end CategoryTheory.InductionMates
