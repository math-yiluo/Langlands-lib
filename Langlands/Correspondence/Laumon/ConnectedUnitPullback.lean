import Langlands.Correspondence.Laumon.RelativeSectionIntegration
import WeilConjectures.SixFunctors.ProEtale.Adic.TrivialRepresentation
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.TopologicalInvariance
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresented.Sections
import WeilConjectures.TraceFormula.BaseChange.Supertrace

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- Intertwining an endomorphism with one of the tensor unit identifies its conjugate
through any isomorphism from the unit. -/
theorem unitConjugation_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {N : C} (e : 𝟙_ C ≅ N) (d : N ≅ 𝟙_ C)
    (s : N ⟶ N) (t : 𝟙_ C ⟶ 𝟙_ C) (h : s ≫ d.hom = d.hom ≫ t) :
    e.hom ≫ s ≫ e.inv = t := by
  rw [← cancel_mono (e.hom ≫ d.hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h]
  exact (Category.assoc e.hom d.hom t).symm.trans (tensorUnit_endo_comm _ _)

private abbrev coefficients (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1} :=
  Profinite.padicAlgClRingObj ℓ

private abbrev CondensedModule (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (coefficients ℓ) X)

private abbrev regularEnd (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) :=
  End (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) X))

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => coefficients ℓ
local notation "M" X => CondensedModule ℓ X
local notation "S" X => DerivedCategory.singleFunctor (M X) 0

private theorem endValue_eq_of_preconnected {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] [PreconnectedSpace X] (t : regularEnd ℓ X) (x y : X) :
    endValue ℓ t x = endValue ℓ t y := by
  let e := endRegularRingEquiv ℓ X t
  let a : _root_.PadicAlgCl.locallyFiniteFunctions ℓ X :=
    ⟨e.1, _root_.PadicAlgCl.finiteIntermediateFieldValued_le_locallyFiniteFunctions ℓ X e.2⟩
  exact _root_.PadicAlgCl.locallyFiniteFunctions_apply_eq a x y

set_option maxHeartbeats 500000 in
private theorem restrictEnd_injective_of_preconnected_schemes {V X : Scheme.{u}}
    [CompactSpace V] [QuasiSeparatedSpace V] [CompactSpace X] [QuasiSeparatedSpace X]
    [PreconnectedSpace X] (a : V ⟶ X) (x₀ : V) :
    Function.Injective (restrictEnd (Profinite.padicAlgClRingObj ℓ) a) := by
  intro s s' hr
  have hValue (r : regularEnd ℓ X) :=
    endValue_restrictEnd ℓ a r x₀
  have hv := congrArg (fun j : regularEnd ℓ V ↦ endValue ℓ j x₀) hr
  have hp : endValue ℓ s (a x₀) = endValue ℓ s' (a x₀) :=
    (hValue s).symm.trans (hv.trans (hValue s'))
  refine endValue_injective fun x ↦ ?_
  calc
    _ = endValue ℓ s (a x₀) := endValue_eq_of_preconnected ℓ s x (a x₀)
    _ = endValue ℓ s' (a x₀) := hp
    _ = _ := endValue_eq_of_preconnected ℓ s' (a x₀) x

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

local notation "D" Z => Dᵇc(Over.left Z)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "ε" q => pullbackUnitIso ℓ q
local notation "I" Z => ObjectProperty.ι (boundedConstructible (condensedRingObj Λ (Over.left Z)))

omit [IsSeparated X.hom] in
private theorem homologyUnitEndRingHom_surjective :
    Function.Surjective (homologyUnitEndRingHom ℓ X) := by
  intro t
  obtain ⟨s, hs⟩ := (S X.left).map_surjective
    (X := 𝟙_ (M X.left)) (Y := 𝟙_ (M X.left)) ((I X).map t.asHom)
  refine ⟨End.of s, End.ext ((I X).map_injective ?_)⟩
  rw [ι_map_homologyUnitEndRingHom]
  exact hs

omit [IsSeparated X.hom] in
private theorem homologyUnitEndRingHom_injective :
    Function.Injective (homologyUnitEndRingHom ℓ X) := by
  intro s t h
  apply End.ext
  apply (S X.left).map_injective
  have ho := congrArg (fun r : End (𝟙_ (D X)) ↦ (I X).map r.asHom) h
  rw [ι_map_homologyUnitEndRingHom, ι_map_homologyUnitEndRingHom] at ho
  exact ho

private theorem pullback_homologyUnitEndRingHom (f : X ⟶ Y)
    (t : End (𝟙_ (M Y.left))) :
    (ε f).hom ≫ (L f).map (homologyUnitEndRingHom ℓ Y t).asHom ≫ (ε f).inv =
      (homologyUnitEndRingHom ℓ X (restrictEnd Λ f.left t)).asHom := by
  let F := CondensedRing.upperStar Λ f.left
  let e := F.singleFunctorCompLeftDerivedFunctorIso.app (𝟙_ (M Y.left))
  let d := e ≪≫ (S X.left).mapIso (upperStarObjRegularIso Λ f.left)
  have hn := F.singleFunctorCompLeftDerivedFunctorIso.hom.naturality t.asHom
  simp only [Functor.comp_map] at hn
  change F.leftDerivedFunctor.map ((S Y.left).map t.asHom) ≫ e.hom =
    e.hom ≫ (S X.left).map (F.map t.asHom) at hn
  have hr : F.map t.asHom ≫ (upperStarObjRegularIso Λ f.left).hom =
      (upperStarObjRegularIso Λ f.left).hom ≫ (restrictEnd Λ f.left t).asHom := by
    rw [restrictEnd_apply]
    change F.map t.asHom ≫ (upperStarObjRegularIso Λ f.left).hom =
      (upperStarObjRegularIso Λ f.left).hom ≫ (upperStarObjRegularIso Λ f.left).inv ≫
        F.map t.asHom ≫ (upperStarObjRegularIso Λ f.left).hom
    rw [Iso.hom_inv_id_assoc]
  have he : F.leftDerivedFunctor.map ((S Y.left).map t.asHom) ≫ d.hom =
      d.hom ≫ (S X.left).map (restrictEnd Λ f.left t).asHom := by
    simp only [d, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% hn, ← (S X.left).map_comp, hr, (S X.left).map_comp]
  have map_pullback (r : 𝟙_ (D Y) ⟶ 𝟙_ (D Y)) :
      (I X).map ((L f).map r) = F.leftDerivedFunctor.map ((I Y).map r) :=
    boundedConstructibleUpperStar_map_hom Λ ℓ f r
  apply (I X).map_injective
  simp only [Functor.map_comp, map_pullback, ι_map_homologyUnitEndRingHom]
  exact unitConjugation_eq (C := DerivedCategory (M X.left)) ((I X).mapIso (ε f)) d _ _ he

private def pullbackEndAtPoint (a : RationalPoint X) (t : End (𝟙_ (D X))) :
    End (𝟙_ (D (point k))) :=
  End.of ((ε a).hom ≫ (L a).map t.asHom ≫ (ε a).inv)

private theorem pullbackEndAtPoint_homology (a : RationalPoint X) (s : End (𝟙_ (M X.left))) :
    pullbackEndAtPoint ℓ a (homologyUnitEndRingHom ℓ X s) =
      homologyUnitEndRingHom ℓ (point k) (restrictEnd Λ a.left s) :=
  End.ext (pullback_homologyUnitEndRingHom ℓ a s)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom] in
private theorem restrictEnd_injective_of_preconnected [PreconnectedSpace X.left]
    (a : RationalPoint X) :
    Function.Injective (restrictEnd Λ a.left) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  let a₀ : (point k).left := IsLocalRing.closedPoint k
  exact restrictEnd_injective_of_preconnected_schemes ℓ a.left a₀

/-- On a preconnected scheme, restriction to a rational point detects equality
of endomorphisms of the coefficient unit. -/
theorem pullback_unit_end_injective_of_preconnected [PreconnectedSpace X.left]
    (a : RationalPoint X) :
    Function.Injective (fun t : 𝟙_ (D X) ⟶ 𝟙_ (D X) ↦
      (ε a).hom ≫ (L a).map t ≫ (ε a).inv) := by
  intro t t' h
  let tEnd : End (𝟙_ (D X)) := End.of t
  let tEnd' : End (𝟙_ (D X)) := End.of t'
  obtain ⟨s, hs⟩ := homologyUnitEndRingHom_surjective ℓ tEnd
  obtain ⟨s', hs'⟩ := homologyUnitEndRingHom_surjective ℓ tEnd'
  have ha := (congrArg (pullbackEndAtPoint ℓ a) hs.symm).trans
    (pullbackEndAtPoint_homology ℓ a s)
  have ha' := (congrArg (pullbackEndAtPoint ℓ a) hs'.symm).trans
    (pullbackEndAtPoint_homology ℓ a s')
  have ht : pullbackEndAtPoint ℓ a tEnd = pullbackEndAtPoint ℓ a tEnd' := End.ext h
  have hr := homologyUnitEndRingHom_injective ℓ (X := point k) (ha.symm.trans (ht.trans ha'))
  have hss' := restrictEnd_injective_of_preconnected ℓ a hr
  exact congrArg End.asHom (hs.symm.trans
    ((congrArg (homologyUnitEndRingHom ℓ X) hss').trans hs'))

section FibreSection

variable {A : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  {p : X ⟶ Y} {a : RationalPoint Y} {i : A ⟶ X}

local notation "R" => boundedConstructibleUpperShriek ℓ

/-- The Borel–Moore section on a fibre obtained by pulling back a relative class along a
rational point of the base. -/
def relativeFibreSection (sq : IsPullback i (toPoint A) p a)
    (γ : 𝟙_ (D X) ⟶ (R p).obj (𝟙_ (D Y))) : BorelMooreSection ℓ A :=
  (ε i).hom ≫ (L i).map γ ≫ upperShriekBaseChange ℓ sq (𝟙_ (D Y)) ≫
    (R (toPoint A)).map (ε a).inv

end FibreSection

section FibreIntegrals

variable {A : Over (Spec (.of k))} [QuasiCompact A.hom]
  {p : X ⟶ Y} {a : RationalPoint Y} {i : A ⟶ X}

local notation "R" => boundedConstructibleUpperShriek ℓ

/-- For a proper universal homeomorphism over a preconnected base, the integral
in one rational fibre determines the relative class. -/
theorem relativeFibreSection_integral_injective
    [IsProper p.left] [IsUniversalHomeomorphism p.left] [PreconnectedSpace Y.left]
    [IsProper A.hom] (sq : IsPullback i (toPoint A) p a) :
    Function.Injective (fun γ ↦ (relativeFibreSection ℓ sq γ).integral) := by
  intro γ γ' h
  have : IsProper (toPoint A).left := by rw [toPoint_left]; infer_instance
  have hMap (δ : 𝟙_ (D X) ⟶ (R p).obj (𝟙_ (D Y))) :
      (ε a).hom ≫ (L a).map (relativeIntegral ℓ p δ) ≫ (ε a).inv =
        (relativeFibreSection ℓ sq δ).integral.asHom :=
    (map_relativeIntegral ℓ sq δ).trans (relativeIntegral_toPoint ℓ A _)
  have hRel : relativeIntegral ℓ p γ = relativeIntegral ℓ p γ' :=
    (pullback_unit_end_injective_of_preconnected ℓ a)
      ((hMap γ).trans ((congrArg End.asHom h).trans (hMap γ').symm))
  have := isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction ℓ p
  have hUnit : IsIso (properUnitClass ℓ p) := by unfold properUnitClass; infer_instance
  rw [relativeIntegral_eq, relativeIntegral_eq, cancel_epi] at hRel
  exact ((boundedConstructibleUpperShriekAdjunction ℓ p).homEquiv _ _).symm.injective hRel

end FibreIntegrals

end Langlands.Henniart.Laumon
