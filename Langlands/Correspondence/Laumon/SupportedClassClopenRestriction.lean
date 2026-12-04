import Langlands.Correspondence.Laumon.SectionClassBaseChange
import Langlands.Correspondence.Laumon.SupportedClassOpenPullback
import WeilConjectures.TraceFormula.LocalTerm
import WeilConjectures.TraceFormula.Specialization.ComponentClass

/-!
# Supported restriction to an open and closed component

In the exceptional adjoint description, restriction to a component uses the
counit on the unit of its support. When the component is an inverse image of
an open in the ambient scheme, its restricted class pulls back to the original
class on that open.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {B X Y V : Over (Spec (.of k))}
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "C[" f "," g "]" => boundedConstructibleLowerShriekComp_padicAlgCl ℓ f g
local notation "U[" f "," g "]" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ f g
local notation "δ[" f "]" => boundedConstructibleUpperShriekUnitIso_padicAlgCl ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])

variable (j : B ⟶ X) [IsOpenImmersion j.left] (f : X ⟶ Y)

/-- The extension by zero counit at the tensor unit, normalized by open purity. -/
def openSupportCounit : R[j].obj unit(B) ⟶ unit(X) :=
  (A[j].homEquiv unit(B) unit(X)).symm δ[j].inv

/-- Restrict a supported morphism to an open in its support. -/
def restrictSupportedClass {M : D[Y]} (z : R[f].obj unit(X) ⟶ M) :
    R[j ≫ f].obj unit(B) ⟶ M :=
  C[j,f].hom.app unit(B) ≫ R[f].map (openSupportCounit ℓ j) ≫ z

set_option backward.isDefEq.respectTransparency false in
/-- Exceptional adjunction carries open restriction of a supported morphism to restriction of
its adjoint by open purity and composition of exceptional inverse images. -/
theorem homEquiv_restrictSupportedClass {M : D[Y]} (z : R[f].obj unit(X) ⟶ M) :
    (A[j ≫ f].homEquiv unit(B) M) (restrictSupportedClass ℓ j f z) =
      δ[j].inv ≫ E[j].map ((A[f].homEquiv unit(X) M) z) ≫ U[j,f].inv.app M := by
  apply (A[j ≫ f].homEquiv unit(B) M).symm.injective
  rw [Equiv.symm_apply_apply]
  have h := homEquiv_symm_comp_map_comp_conjugateIsoEquiv_inv (A[j ≫ f]) (A[j]) (A[f])
    C[j,f] δ[j].inv ((A[f].homEquiv unit(X) M) z)
  simpa only [Equiv.symm_apply_apply, boundedConstructibleUpperShriekComp_padicAlgCl,
    restrictSupportedClass, openSupportCounit] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The normalized counit for an open and proper immersion splits the proper unit class. -/
theorem openSupportCounit_comp_properUnitClass [IsProper j.left] :
    openSupportCounit ℓ j ≫ properUnitClass ℓ j = 𝟙 _ := by
  let a := boundedConstructibleUpperStarLowerStarAdjunction ℓ j
  let ao := boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j
  let P := boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j
  let I := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ j
  let χ := boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j
  let s := Adjunction.clopenSection a ao A[j] P I (unit(X))
  have hc : A[j].counit.app unit(X) ≫ s = 𝟙 _ :=
    Adjunction.clopenCounit_comp_clopenSection a ao A[j] P I
      (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_clopen ℓ j) unit(X)
  have hχ : (conjugateEquiv ao A[j] P.hom).app (unit(X)) = χ.inv.app (unit(X)) := by
    dsimp only [χ]
    rw [boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl,
      conjugateIsoEquiv_apply_inv, Iso.symm_inv]
  have hd : χ.inv.app (unit(X)) ≫ δ[j].hom = (Functor.Monoidal.εIso L[j]).inv := by
    simp only [χ, boundedConstructibleUpperShriekUnitIso_padicAlgCl, Iso.trans_hom, Iso.app_hom,
      Iso.symm_hom, Iso.inv_hom_id_app_assoc]
  have hs : properUnitClass ℓ j = s ≫ R[j].map δ[j].hom := by
    have hn := I.inv.naturality δ[j].hom
    simp only [s, Adjunction.clopenSection, Category.assoc, hχ]
    rw [← hn, ← Functor.map_comp_assoc, hd]
    rfl
  rw [openSupportCounit, Adjunction.homEquiv_counit, hs, Category.assoc,
    reassoc_of% hc, ← R[j].map_comp, Iso.inv_hom_id, R[j].map_id]

set_option backward.isDefEq.respectTransparency false in
private lemma map_openSupportProjection [IsProper j.left] :
    L[j].map (properUnitClass ℓ j ≫ openSupportCounit ℓ j) = 𝟙 _ := by
  have : IsIso (L[j].map (A[j].counit.app unit(X))) := Adjunction.isIso_map_clopenCounit
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j) A[j]
    (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ j) unit(X)
  have : IsIso (L[j].map (openSupportCounit ℓ j)) := by
    rw [openSupportCounit, Adjunction.homEquiv_counit, Functor.map_comp]
    infer_instance
  have : Epi (L[j].map (openSupportCounit ℓ j)) := IsIso.epi_of_iso _
  rw [← cancel_epi (L[j].map (openSupportCounit ℓ j)), Category.comp_id,
    ← L[j].map_comp, ← Category.assoc, openSupportCounit_comp_properUnitClass, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma properSupportComparison_id_left (a : B ⟶ V) :
    properSupportComparison ℓ (𝟙 B) a =
      eqToHom (congrArg (fun m : B ⟶ V ↦ R[m].obj unit(B)) (Category.id_comp a).symm) := by
  have h := boundedConstructibleLowerShriekComp_padicAlgCl_id_left ℓ a unit(B)
  change C[𝟙 B,a].hom.app unit(B) ≫
    R[a].map ((boundedConstructibleLowerShriekId ℓ B).hom.app unit(B)) = _ at h
  rw [← cancel_epi (C[𝟙 B,a].hom.app unit(B) ≫
    R[a].map ((boundedConstructibleLowerShriekId ℓ B).hom.app unit(B))),
    properSupportComparison, properUnitClass_id]
  simp only [Category.assoc, ← R[a].map_comp_assoc, Iso.hom_inv_id_app, R[a].map_id,
    Category.id_comp]
  rw [← Category.assoc, h, eqToHom_trans, eqToHom_refl]

variable {j f} [IsProper j.left] {a : B ⟶ V} {v : V ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
private lemma supportedClassPullback_properSupportComparison_restrict (sq : IsPullback j a f v)
    {M : D[Y]} (z : R[f].obj unit(X) ⟶ M) :
    supportedClassPullback ℓ sq (properSupportComparison ℓ j f ≫ restrictSupportedClass ℓ j f z) =
      supportedClassPullback ℓ sq z := by
  let b := properUnitClass ℓ j ≫ openSupportCounit ℓ j
  let β := (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app unit(X)
  have hn : L[v].map (R[f].map b) ≫ β = β := calc
    _ = β ≫ R[a].map (L[j].map b) :=
      (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).naturality b
    _ = β := by
      rw [show L[j].map b = 𝟙 _ from map_openSupportProjection ℓ j, R[a].map_id]
      exact Category.comp_id β
  have hb : L[v].map (R[f].map b) = 𝟙 _ := by
    rw [← cancel_mono (lowerShriekUnitBaseChangeIso ℓ sq).hom, Category.id_comp,
      lowerShriekUnitBaseChangeIso_hom]
    change L[v].map (R[f].map b) ≫ (β ≫ _) = β ≫ _
    rw [← Category.assoc, hn]
  have hfront : properSupportComparison ℓ j f ≫ restrictSupportedClass ℓ j f z = R[f].map b ≫ z := by
    simp only [properSupportComparison, restrictSupportedClass, Category.assoc,
      Iso.inv_hom_id_app_assoc, ← R[f].map_comp_assoc, b]
  rw [hfront]
  simp only [supportedClassPullback_apply, Functor.map_comp, hb, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma supportedClassPullback_eqToHom {c c' : B ⟶ V} {d : B ⟶ Y} {h : B ⟶ B}
    (sq : IsPullback h c d v) (sq' : IsPullback h c' d v) (w : c = c')
    {M : D[Y]} (z : R[d].obj unit(B) ⟶ M) :
    eqToHom (congrArg (fun m : B ⟶ V ↦ R[m].obj unit(B)) w) ≫ supportedClassPullback ℓ sq' z =
      supportedClassPullback ℓ sq z := by
  subst c'
  simp only [eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the restricted class to an open on which the entire component lies
is the pullback of the original class to that open. -/
theorem supportedClassPullback_restrictClopen (sq : IsPullback j a f v)
    (sq' : IsPullback (𝟙 B) a (j ≫ f) v) {M : D[Y]} (z : R[f].obj unit(X) ⟶ M) :
    supportedClassPullback ℓ sq' (restrictSupportedClass ℓ j f z) = supportedClassPullback ℓ sq z := by
  have : Mono j := Over.mono_of_mono_left j
  have sj : IsPullback (𝟙 B) (𝟙 B) j j := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have h := supportedClassPullback_properSupportComparison ℓ sj sq (restrictSupportedClass ℓ j f z)
  rw [supportedClassPullback_properSupportComparison_restrict ℓ sq z,
    properSupportComparison_id_left ℓ a] at h
  rw [h, supportedClassPullback_eqToHom ℓ sq' (sj.paste_vert sq) (Category.id_comp a).symm]

variable {W : Over (Spec (.of k))}
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]

set_option backward.isDefEq.respectTransparency false in
/-- An equality of supported classes on the open extends to the original ambient scheme
when the two supports are unchanged. -/
theorem restrictSupportedClass_eq_nsmul_of_open [IsOpenImmersion v.left]
    (sq : IsPullback j a f v) (sq' : IsPullback (𝟙 B) a (j ≫ f) v)
    (r : W ⟶ B) [IsProper r.left] {M : D[Y]} (z : R[f].obj unit(X) ⟶ M)
    (ζ : R[r ≫ (j ≫ f)].obj unit(W) ⟶ M) (m : ℕ)
    (h : supportedClassPullback ℓ sq z = properSupportComparison ℓ r a ≫
      (m • supportedClassPullback ℓ ((IsPullback.of_id_fst (f := r)).paste_vert sq') ζ)) :
    restrictSupportedClass ℓ j f z = properSupportComparison ℓ r (j ≫ f) ≫ (m • ζ) := by
  apply (supportedClassPullback_bijective_of_open ℓ sq' M).injective
  rw [supportedClassPullback_restrictClopen ℓ sq sq',
    supportedClassPullback_properSupportComparison ℓ IsPullback.of_id_fst sq', map_nsmul]
  exact h

omit [IsProper j.left] in
set_option backward.isDefEq.respectTransparency false in
/-- Open restriction of a class with dualizing coefficients gives the restricted Borel–Moore
section. -/
theorem restrictSupportedClass_borelMoore (z : R[f].obj unit(X) ⟶ dualizingComplex' ℓ Y) :
    (A[j ≫ f].homEquiv unit(B) (dualizingComplex' ℓ Y)) (restrictSupportedClass ℓ j f z) ≫
        (dualizingComplexComp ℓ (j ≫ f)).hom =
      (show BorelMooreSection ℓ X from (A[f].homEquiv unit(X) (dualizingComplex' ℓ Y)) z ≫
        (dualizingComplexComp ℓ f).hom).restrict j := by
  have hc := dualizingComplexComp_inv_comp (ℓ := ℓ) j f
  have h : E[j].map (dualizingComplexComp ℓ f).hom ≫ (dualizingComplexComp ℓ j).hom =
      U[j,f].inv.app (dualizingComplex' ℓ Y) ≫ (dualizingComplexComp ℓ (j ≫ f)).hom := by
    rw [← cancel_epi ((dualizingComplexComp ℓ j).inv ≫ E[j].map (dualizingComplexComp ℓ f).inv),
      Category.assoc, ← E[j].map_comp_assoc, Iso.inv_hom_id, E[j].map_id,
      Category.id_comp, Iso.inv_hom_id, hc, Category.assoc,
      Iso.hom_inv_id_app_assoc, Iso.inv_hom_id]
  simp only [homEquiv_restrictSupportedClass, BorelMooreSection.restrict, Functor.map_comp,
    Category.assoc, h]

end AlgebraicGeometry.ProEtale.CondensedRing
