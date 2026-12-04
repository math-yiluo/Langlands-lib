import Langlands.Correspondence.Laumon.ConnectedUnitPullback
import Langlands.Correspondence.Laumon.RelativeDualizingCoherence
import Langlands.Correspondence.Laumon.SupportedClassBorelMoore

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" Z => Dᵇc(Over.left Z)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "Lcomp" => boundedConstructibleUpperStarComp Λ ℓ
local notation "Rcomp" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ
local notation "ε" g => pullbackUnitIso ℓ g

variable {W A X T V Z Z' : Over (Spec (.of k))}
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
  [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]

/-- The Borel–Moore section obtained by pulling back a supported class and comparing its
coefficients with the dualizing complex through a complex on the base point. -/
def supportedBorelMooreSection {z : W ⟶ A} {F : V ⟶ A} {d : Z' ⟶ W} {i : Z' ⟶ V}
    (sq : IsPullback d i z F) {C : D A} {H : D (point k)}
    (γ : 𝟙_ (D W) ⟶ (R z).obj C) (ρ : C ⟶ (L (toPoint A)).obj H)
    (ν : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) : BorelMooreSection ℓ Z' :=
  borelMooreOfSupportedTranspose ℓ i
    (supportedClassPullbackFromPoint ℓ H sq (supportedTranspose ℓ z γ ≫ ρ) ≫ ν)

/-- In the exceptional adjunction the pulled-back supported class is the base change
of the original relative class followed by the coefficient comparison. -/
theorem supportedBorelMooreSection_eq_adjunction
    {z : W ⟶ A} {F : V ⟶ A} {d : Z' ⟶ W} {i : Z' ⟶ V}
    (sq : IsPullback d i z F) {C : D A} {H : D (point k)}
    (γ : 𝟙_ (D W) ⟶ (R z).obj C) (ρ : C ⟶ (L (toPoint A)).obj H)
    (ν : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) :
    supportedBorelMooreSection ℓ sq γ ρ ν =
  pullbackRelativeClass ℓ sq γ ≫
    (R i).map ((L F).map ρ ≫ (upperStarFromPointIso ℓ H F).hom ≫ ν) ≫
      (dualizingComplexComp ℓ i).hom := by
  let c := (L F).map ρ ≫ (upperStarFromPointIso ℓ H F).hom ≫ ν
  let x := supportedClassPullback ℓ sq (supportedTranspose ℓ z γ)
  have h : supportedClassPullbackFromPoint ℓ H sq (supportedTranspose ℓ z γ ≫ ρ) ≫ ν =
      x ≫ c := by
    simp only [supportedClassPullbackFromPoint_apply, supportedClassPullback_comp,
      Category.assoc, x, c]
  rw [supportedBorelMooreSection, h, borelMooreOfSupportedTranspose,
    Adjunction.homEquiv_naturality_right]
  unfold x
  rw [homEquiv_supportedClassPullback]
  simp only [supportedTranspose, pullbackRelativeClass, pullbackUnitIso,
    Equiv.apply_symm_apply, c, Category.assoc]

variable {F : X ⟶ A} {q : X ⟶ V} {p : X ⟶ T}

/-- A coefficient comparison for a supported class on a product over a parameter scheme. -/
def supportedFamilyComparison (sp : IsPullback q p (toPoint V) (toPoint T))
    {C : D A} {H : D (point k)} (ρ : C ⟶ (L (toPoint A)).obj H)
    (ν : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) :
    (L F).obj C ⟶ (R p).obj (𝟙_ (D T)) :=
  (L F).map ρ ≫ (upperStarFromPointIso ℓ H F).hom ≫ relativeDualizingFromConstant ℓ sp ν

private theorem supportedFamilyComparison_rationalFibre
    (sp : IsPullback q p (toPoint V) (toPoint T)) {t : RationalPoint T} {j : V ⟶ X}
    (sj : IsPullback j (toPoint V) p t) (hj : j ≫ q = 𝟙 V)
    {C : D A} {H : D (point k)} (ρ : C ⟶ (L (toPoint A)).obj H)
    (ν : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) :
    (Lcomp j F).hom.app C ≫ (L j).map (supportedFamilyComparison ℓ (F := F) sp ρ ν) ≫
        relativeDualizingBaseChange ℓ sj =
      (L (j ≫ F)).map ρ ≫ (upperStarFromPointIso ℓ H (j ≫ F)).hom ≫ ν := by
  have hν :
      (L j).map (relativeDualizingFromConstant ℓ sp ν) ≫ relativeDualizingBaseChange ℓ sj =
        (upperStarFromPointIso ℓ H j).hom ≫ ν := by
    rw [← cancel_epi ((upperStarFromPointIso ℓ H j).inv), Iso.inv_hom_id_assoc]
    exact relativeDualizingFromConstant_rationalFibre ℓ sp sj hj ν
  have hn := (Lcomp j F).hom.naturality ρ
  simp only [Functor.comp_map] at hn
  simp only [supportedFamilyComparison, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hn, hν, reassoc_of% (upperStarFromPointIso_paste ℓ H j F)]

private theorem pullbackRelativeClass_comp_eqToHom
    {z : Z ⟶ T} {g : RationalPoint T} {v : Z' ⟶ Z} {r r' : Z' ⟶ point k} (e : r = r')
    (sq : IsPullback v r z g) (sq' : IsPullback v r' z g)
    {C : D T} (γ : 𝟙_ (D Z) ⟶ (R z).obj C) :
    pullbackRelativeClass ℓ sq γ ≫ eqToHom
      (congrArg (fun f ↦ (R f).obj ((L g).obj C)) e) = pullbackRelativeClass ℓ sq' γ := by
  subst r'
  simp only [eqToHom_refl, Category.comp_id]

private theorem upperShriek_cast_map {r r' : Z' ⟶ point k} (e : r = r')
    {M N : D (point k)} (a : M ⟶ N) :
    eqToHom (congrArg (fun f ↦ (R f).obj M) e) ≫ (R r').map a =
      (R r).map a ≫ eqToHom (congrArg (fun f ↦ (R f).obj N) e) := by
  subst r'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The comparison of dualizing complexes along a map, written with the unit complex of the
ground field as coefficient. -/
theorem dualizingComplexComp_hom_eq {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom] (f : Z' ⟶ Y) :
    (dualizingComplexComp ℓ f).hom =
      (Rcomp f (toPoint Y)).inv.app (𝟙_ (D (point k))) ≫
        eqToHom (congrArg (fun g ↦ (R g).obj (𝟙_ (D (point k)))) (comp_toPoint f)) :=
  rfl

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- On a rational fibre, a class on a composite support map can be read through the
two exceptional inverse images of the maps in the fibre. -/
theorem relativeFibreSection_paste_vert
    {i : Z ⟶ X} {t : RationalPoint T} {j : V ⟶ X}
    (sj : IsPullback j (toPoint V) p t) {i' : Z' ⟶ V} {v : Z' ⟶ Z}
    (si : IsPullback v i' i j) (st : IsPullback v (toPoint Z') (i ≫ p) t)
    (η : 𝟙_ (D Z) ⟶ (R (i ≫ p)).obj (𝟙_ (D T))) :
    relativeFibreSection ℓ st η =
      pullbackRelativeClass ℓ (si.paste_vert sj) η ≫
        (Rcomp i' (toPoint V)).hom.app ((L t).obj (𝟙_ (D T))) ≫
        (R (toPoint V) ⋙ R i').map (ε t).inv ≫
        (Rcomp i' (toPoint V)).inv.app (𝟙_ (D (point k))) ≫
        eqToHom (congrArg (fun g ↦ (R g).obj (𝟙_ (D (point k)))) (comp_toPoint i')) := by
  have hEq := pullbackRelativeClass_comp_eqToHom ℓ (comp_toPoint i') (si.paste_vert sj) st η
  have hn := (Rcomp i' (toPoint V)).hom.naturality (ε t).inv
  have hL : relativeFibreSection ℓ st η =
      pullbackRelativeClass ℓ st η ≫ (R (toPoint Z')).map (ε t).inv := by
    simp only [relativeFibreSection, pullbackRelativeClass, Category.assoc]
  rw [hL, ← hEq, Category.assoc, upperShriek_cast_map ℓ (comp_toPoint i'),
    ← Category.assoc ((Rcomp i' (toPoint V)).hom.app _), ← hn]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

set_option maxHeartbeats 400000 in
/-- A coefficient comparison compatible with specialization gives the Borel–Moore
section of the pulled-back support on the fibre. -/
theorem relativeFibreSection_relativeSupportedClass
    {z : W ⟶ A} {d : Z ⟶ W} {i : Z ⟶ X} (sz : IsPullback d i z F)
    {t : RationalPoint T} {j : V ⟶ X} (sj : IsPullback j (toPoint V) p t)
    {i' : Z' ⟶ V} {v : Z' ⟶ Z} (si : IsPullback v i' i j)
    (st : IsPullback v (toPoint Z') (i ≫ p) t)
    {C : D A} {H : D (point k)} (γ : 𝟙_ (D W) ⟶ (R z).obj C)
    (ρ : C ⟶ (L (toPoint A)).obj H) (ν : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V)
    (θ : (L F).obj C ⟶ (R p).obj (𝟙_ (D T)))
    (hθ : (Lcomp j F).hom.app C ≫ (L j).map θ ≫ relativeDualizingBaseChange ℓ sj =
      (L (j ≫ F)).map ρ ≫ (upperStarFromPointIso ℓ H (j ≫ F)).hom ≫ ν) :
    relativeFibreSection ℓ st (relativeSupportedClass ℓ sz p γ θ) =
      supportedBorelMooreSection ℓ (si.paste_horiz sz) γ ρ ν := by
  rw [relativeDualizingBaseChange] at hθ
  rw [relativeFibreSection_paste_vert ℓ sj si st,
    pullback_relativeSupportedClass ℓ sz sj si γ θ, supportedBorelMooreSection_eq_adjunction,
    dualizingComplexComp_hom_eq]
  simp only [relativeSupportedClass, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← hθ]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The fibre of a supported class in a product family is the Borel–Moore section defined
by the polynomial or function on that fibre. -/
theorem relativeFibreSection_supportedFamily
    {z : W ⟶ A} {d : Z ⟶ W} {i : Z ⟶ X} (sz : IsPullback d i z F)
    (sp : IsPullback q p (toPoint V) (toPoint T)) {t : RationalPoint T} {j : V ⟶ X}
    (sj : IsPullback j (toPoint V) p t) (hj : j ≫ q = 𝟙 V)
    {i' : Z' ⟶ V} {v : Z' ⟶ Z} (si : IsPullback v i' i j)
    (st : IsPullback v (toPoint Z') (i ≫ p) t)
    {C : D A} {H : D (point k)} (γ : 𝟙_ (D W) ⟶ (R z).obj C)
    (ρ : C ⟶ (L (toPoint A)).obj H) (ν : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) :
    relativeFibreSection ℓ st
        (relativeSupportedClass ℓ sz p γ (supportedFamilyComparison ℓ (F := F) sp ρ ν)) =
      supportedBorelMooreSection ℓ (si.paste_horiz sz) γ ρ ν :=
  relativeFibreSection_relativeSupportedClass ℓ sz sj si st γ ρ ν _
    (supportedFamilyComparison_rationalFibre ℓ (F := F) sp sj hj ρ ν)

end Langlands.Henniart.Laumon
