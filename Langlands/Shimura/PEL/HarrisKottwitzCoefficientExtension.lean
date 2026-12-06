import Langlands.AlgebraicGeometry.FiniteEtale.TraitModelTorsor
import Langlands.Cohomology.EtaleSmoothProperInertia.LiftLocallyConstant
import WeilConjectures.ConstructibleSheaf.DenseOpenUnit

/-! # Extending morphisms of locally constant coefficients from the generic fibre -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.Etale
open Langlands.AlgebraicGeometry
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage EtaleCoefficientUniverseLift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {X U : Scheme.{u}} {R : Type u} [CommRing R]

private lemma isLocallyConstantSheaf_sheafLift (G : ModuleSheaf X R)
    (hG : IsFiniteLocallyConstantEtaleSheaf G) :
    Scheme.IsLocallyConstantSheaf ((sheafLift R X).obj G) := by
  choose V M hx _ he using hG
  let C : Scheme.Cover.{u} Scheme.etalePrecoverage X :=
    Scheme.Cover.mkOfCovers X (fun x => (V x).left) (fun x => (V x).hom)
      (fun x => by obtain ⟨y, hy⟩ := hx x; exact ⟨x, y, hy⟩) (fun x => (V x).prop)
  refine ⟨⟨⟨C, fun x => ?_⟩⟩⟩
  exact (Scheme.isConstant_over_iff_upperStar _ (V x) ((sheafLift R X).obj G)).2
    (Sheaf.isConstant_of_iso _ (upperStarSheafLiftIsoConstant R G (V x) (M x) (he x).some))

private lemma map_bijective_of_isIso_unit {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R' : D ⥤ C} (adj : L ⊣ R') (A B : C) [IsIso (adj.unit.app B)] :
    Function.Bijective (L.map (X := A) (Y := B)) := by
  have h (f : A ⟶ B) :
      adj.homEquiv A (L.obj B) (L.map f) = f ≫ adj.unit.app B := by
    simpa only [Category.comp_id, adj.homEquiv_id] using
      adj.homEquiv_naturality_left f (𝟙 (L.obj B))
  refine ⟨?_, ?_⟩
  · intro f g w
    apply (cancel_mono (adj.unit.app B)).mp
    rw [← h f, ← h g, w]
  · intro g
    refine ⟨adj.homEquiv A (L.obj B) g ≫ inv (adj.unit.app B), ?_⟩
    apply (adj.homEquiv A (L.obj B)).injective
    rw [h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private lemma map_bijective_of_comp_iso {C D C' D' : Type*}
    [Category* C] [Category* D] [Category* C'] [Category* D']
    (L : C ⥤ D) (I : C ⥤ C') [I.Full] [I.Faithful] (J : D ⥤ D') [J.Faithful]
    (L' : C' ⥤ D') (e : L ⋙ J ≅ I ⋙ L') (A B : C)
    (h : Function.Bijective (L'.map (X := I.obj A) (Y := I.obj B))) :
    Function.Bijective (L.map (X := A) (Y := B)) := by
  have hn (f : A ⟶ B) : J.map (L.map f) ≫ e.hom.app B = e.hom.app A ≫ L'.map (I.map f) :=
    e.hom.naturality f
  refine ⟨?_, ?_⟩
  · intro f g w
    apply I.map_injective
    apply h.1
    apply (cancel_epi (e.hom.app A)).mp
    rw [← hn f, ← hn g, w]
  · intro g
    obtain ⟨f, hf⟩ := h.2 (e.inv.app A ≫ J.map g ≫ e.hom.app B)
    obtain ⟨f', hf'⟩ := I.map_surjective f
    refine ⟨f', J.map_injective ((cancel_mono (e.hom.app B)).mp ?_)⟩
    rw [hn, hf', hf]
    simp

variable [IsLocallyNoetherian X]
  (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
  (j : U ⟶ X) [IsOpenImmersion j] (hj : Dense (Set.range j.base))

include hX hj in
/-- A morphism on a dense open into the restriction of a finite locally
constant coefficient sheaf on a normal model extends uniquely. -/
theorem inverseImage_map_bijective_of_denseOpen {F G : ModuleSheaf X R}
    (hG : IsFiniteLocallyConstantEtaleSheaf G) :
    Function.Bijective ((inverseImage j R).map (X := F) (Y := G)) := by
  let L := (j)^*[ModuleCat.{u + 1} (LiftRing R)]
  let A := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) j
  let G' := (sheafLift R X).obj G
  have : Scheme.IsLocallyConstantSheaf G' := isLocallyConstantSheaf_sheafLift G hG
  have : IsIso (A.unit.app G') :=
    Etale.isIso_unit_upperStarLowerStarAdjunction_of_isDomain_stalk j
      (fun W w => (EtaleNormalLocallyIrreducible.stalk_isDomain_isIntegrallyClosed_of_etale
        W.hom hX w).1) hj G'
  exact map_bijective_of_comp_iso (inverseImage j R) (sheafLift R X) (sheafLift R U) L
    (inverseImageLiftUpperStarIso R j) F G (map_bijective_of_isIso_unit A _ G')

section Diagram

variable {J : Type v} [Category.{w} J]
  (D : J ⥤ ModuleSheaf U R) (M : J → ModuleSheaf X R)
  (hM : ∀ a, IsFiniteLocallyConstantEtaleSheaf (M a))
  (e : ∀ a, (inverseImage j R).obj (M a) ≅ D.obj a)

private def extendCoefficientMap {a b : J} (f : a ⟶ b) : M a ⟶ M b :=
  (inverseImage_map_bijective_of_denseOpen hX j hj (hM b)).2
    ((e a).hom ≫ D.map f ≫ (e b).inv) |>.choose

@[simp]
private theorem inverseImage_extendCoefficientMap {a b : J} (f : a ⟶ b) :
    (inverseImage j R).map (extendCoefficientMap hX j hj D M hM e f) =
      (e a).hom ≫ D.map f ≫ (e b).inv :=
  (inverseImage_map_bijective_of_denseOpen hX j hj (hM b)).2
    ((e a).hom ≫ D.map f ≫ (e b).inv) |>.choose_spec

/-- A diagram of finite locally constant sheaves with chosen objectwise
extensions over a normal model extends using the unique lifts of all its maps. -/
def finiteLocallyConstantDiagramExtension : J ⥤ ModuleSheaf X R where
  obj := M
  map := extendCoefficientMap hX j hj D M hM e
  map_id a := (inverseImage_map_bijective_of_denseOpen hX j hj (hM a)).1 (by simp)
  map_comp {a b c} f g := (inverseImage_map_bijective_of_denseOpen hX j hj (hM c)).1
    (by simp [CategoryTheory.Functor.map_comp, Category.assoc])

/-- Inverse image of the extended diagram recovers the original diagram
with the supplied comparisons at every object. -/
def finiteLocallyConstantDiagramExtensionIso :
    finiteLocallyConstantDiagramExtension hX j hj D M hM e ⋙ inverseImage j R ≅ D :=
  NatIso.ofComponents e (by
    intro a b f
    simp [finiteLocallyConstantDiagramExtension, Category.assoc])

end Diagram

section Trait

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]
  (p : U ⟶ Spec (.of K)) (f : X ⟶ Spec (.of O)) [Smooth f]
  (g : U ⟶ X) (sq : IsPullback g p f (Spec.algebraMap O K))

omit [IsLocallyNoetherian X] in
include sq in
/-- On a smooth trait model, maps into an extended finite locally constant
coefficient sheaf are determined by their restriction to the generic fibre,
and every generic map lifts. -/
theorem inverseImage_map_bijective_of_smoothTrait {F G : ModuleSheaf X R}
    (hG : IsFiniteLocallyConstantEtaleSheaf G) :
    Function.Bijective ((inverseImage g R).map (X := F) (Y := G)) := by
  have : IsOpenImmersion g := FiniteEtale.isOpenImmersion_of_isPullback_trait f sq
  have : IsLocallyNoetherian X := FiniteEtale.isLocallyNoetherian_of_smooth_trait f
  exact inverseImage_map_bijective_of_denseOpen
    (Langlands.AlgebraicGeometry.FiniteEtale.hasNormalStalks_of_smooth_trait f) g
    (Langlands.AlgebraicGeometry.TraitModel.dense_range_of_isPullback sq) hG

end Trait

end Langlands.Shimura.PEL.HarrisKottwitz
