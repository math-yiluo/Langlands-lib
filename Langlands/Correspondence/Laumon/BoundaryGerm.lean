import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCoverDescent
import WeilConjectures.SixFunctors.ProEtale.StrictlyHenselianNeighbourhood

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Henniart.Laumon

open ProEtale Scheme

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}}

/-- The germ of a section over a weakly étale neighbourhood along a point that lifts to it. -/
abbrev liftedGerm (P : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} ℓ)) (V : Y.ProEt)
    {T : Scheme.{u}} (t : T ⟶ V.left) {g : T ⟶ Y} (ht : t ≫ V.hom = g) :
    P.obj.obj (op V) ⟶ (Sheaf.Γ _ (WeilCoefficients.{u} ℓ)).obj ((g)^*[WeilCoefficients.{u} ℓ].obj P) :=
  germ (WeilCoefficients.{u} ℓ) g P (overLift V t ht)

/-- Precomposing a lift by a morphism restricts its germ along that morphism. -/
theorem liftedGerm_comp_resOver (P : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} ℓ)) (V : Y.ProEt)
    {S T : Scheme.{u}} {s : S ⟶ Y} {t : T ⟶ Y} (b : T ⟶ V.left) (hb : b ≫ V.hom = t)
    (a : S ⟶ T) (ha : a ≫ t = s) (hab : (a ≫ b) ≫ V.hom = s) :
    liftedGerm P V b hb ≫ (resOver (WeilCoefficients.{u} ℓ) a ha).app P = liftedGerm P V (a ≫ b) hab := by
  simp only [liftedGerm, germ_overLift, Category.assoc, resOver_comp _ a b ha hb hab P]

/-- Restricting a section to a smaller weakly étale neighbourhood and then taking its germ
is taking the germ along the resulting lift to the original neighbourhood. -/
theorem map_comp_liftedGerm (P : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} ℓ)) {V V' : Y.ProEt}
    (f : V' ⟶ V) {T : Scheme.{u}} {g : T ⟶ Y} (b : T ⟶ V'.left) (hb : b ≫ V'.hom = g)
    (hbf : (b ≫ f.left) ≫ V.hom = g) :
    P.obj.map f.op ≫ liftedGerm P V' b hb = liftedGerm P V (b ≫ f.left) hbf := by
  simp only [liftedGerm, germ_overLift, ← Category.assoc, map_comp_germ_diagLift]
  rw [Category.assoc, resOver_comp _ b f.left hb (MorphismProperty.Over.w f) hbf P]

/-- A square of lifts over the base induces a commutative square of restrictions and germs. -/
theorem liftedGerm_naturality (P : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} ℓ))
    {V V' : Y.ProEt} (f : V' ⟶ V) {S T : Scheme.{u}} {s : S ⟶ Y} {t : T ⟶ Y}
    (a : S ⟶ T) (ha : a ≫ t = s) (b : T ⟶ V.left) (hb : b ≫ V.hom = t)
    (b' : S ⟶ V'.left) (hb' : b' ≫ V'.hom = s) (h : b' ≫ f.left = a ≫ b) :
    P.obj.map f.op ≫ liftedGerm P V' b' hb' =
      liftedGerm P V b hb ≫ (resOver (WeilCoefficients.{u} ℓ) a ha).app P := by
  have hbf : (b' ≫ f.left) ≫ V.hom = s := by
    rw [Category.assoc, MorphismProperty.Over.w f, hb']
  have hab : (a ≫ b) ≫ V.hom = s := by rw [Category.assoc, hb, ha]
  rw [map_comp_liftedGerm P f b' hb' hbf, liftedGerm_comp_resOver P V b hb a ha hab]
  congr 1

/-- A geometric point lifting to the closed point of a strictly henselian local pro-étale
neighbourhood identifies the sections over that neighbourhood with its stalk. -/
def strictlyHenselianGermIso {R L : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R]
    [Field L] [IsAlgClosed L] (P : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} ℓ))
    (h : Spec (.of R) ⟶ Y) [WeaklyEtale h]
    (b : Spec (.of L) ⟶ Spec (.of R)) {g : Spec (.of L) ⟶ Y} (hb : b ≫ h = g)
    (hclosed : b (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint R) :
    P.obj.obj (op (ProEt.mk h)) ≅ (Sheaf.Γ _ (WeilCoefficients.{u} ℓ)).obj ((g)^*[WeilCoefficients.{u} ℓ].obj P) := by
  let m := liftedGerm P (ProEt.mk h) b hb
  have hm : IsIso m := (ConcreteCategory.isIso_iff_bijective m).2
    (bijective_germ_of_weaklyEtale_of_isStrictlyHenselianLocalRing g h P
      (overLift (ProEt.mk h) b hb) (by
        have hfst : pullback.lift b (𝟙 _) (hb.trans (Category.id_comp g).symm) ≫
            pullback.fst h g = b := pullback.lift_fst _ _ _
        exact (congrArg (fun f : Spec (.of L) ⟶ Spec (.of R) ↦ f (IsLocalRing.closedPoint L))
          hfst).trans hclosed))
  exact asIso m

/-- Transport of sections from a reparametrized point agrees with restriction along the inverse
isomorphism of schemes over the base. -/
theorem resOver_inv_eq_transport {S T : Scheme.{u}} {s : S ⟶ Y} {t : T ⟶ Y}
    (a : S ≅ T) (h : a.hom ≫ t = s) (hi : a.inv ≫ s = t)
    (P : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} ℓ)) :
    (resOver (WeilCoefficients.{u} ℓ) a.inv hi).app P =
      eqToHom (congrArg (fun x : S ⟶ Y ↦ (Sheaf.Γ _ _).obj
        ((upperStar (WeilCoefficients.{u} ℓ) x).obj P)) h.symm) ≫
      ((Sheaf.Γ _ _).mapIso ((upperStarComp (WeilCoefficients.{u} ℓ) a.hom t).app P) ≪≫
        (globalSectionsUpperStarIso (WeilCoefficients.{u} ℓ) a).app _).hom := by
  subst s
  simp only [eqToHom_refl, Category.id_comp]
  let e := (Sheaf.Γ _ _).mapIso ((upperStarComp (WeilCoefficients.{u} ℓ) a.hom t).app P) ≪≫
    (globalSectionsUpperStarIso (WeilCoefficients.{u} ℓ) a).app _
  have he : (resOver (WeilCoefficients.{u} ℓ) a.hom rfl).app P = e.inv := by
    have h' := globalSectionsToUpperStar_app_comp_globalSectionsUpperStarIso
      (WeilCoefficients.{u} ℓ) a ((upperStar (WeilCoefficients.{u} ℓ) t).obj P)
    replace h' := (Iso.comp_hom_eq_id ((globalSectionsUpperStarIso _ a).app _)).1 h'
    rw [resOver_app, upperStarFactor_rfl, h']
    rfl
  have hcomp : (a.inv ≫ a.hom) ≫ t = t := by rw [Iso.inv_hom_id, Category.id_comp]
  have hid : (𝟙 T) ≫ t = t := Category.id_comp t
  apply (Iso.inv_comp_eq_id e).1
  rw [← he, resOver_comp _ _ _ _ _ hcomp, resOver_congr _ a.inv_hom_id hcomp hid]
  exact resOver_id _ t hid P

end Langlands.Henniart.Laumon
