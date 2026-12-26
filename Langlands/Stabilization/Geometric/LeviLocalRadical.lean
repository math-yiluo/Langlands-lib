import Langlands.Stabilization.Geometric.LeviLocalIwasawa
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Local product measure on the unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact GeometricTests.partTopology
  OrbitalLift.place_locallyCompact GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}

namespace GlobalKGroup

variable (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index)
    {X : GroupScheme (Spec (CommRingCat.of F))} (j : X ⟶ (G.component i).G)

/-- Transport a product over the completions into the localized components. -/
def fromPlaces : (∀ v : V, PlaceGroupPoints F X v.val) →* G.ComponentPoints V (G.indices V i) :=
  MonoidHom.pi fun v => (((G.localization v.val).component i).fromPlacePoints.comp
    (X.affinePointsTarget j (placeCompletion F v.val))).comp (Pi.evalMonoidHom _ v)

theorem closed_fromPlaces [IsAffine X.X.left] [IsClosedImmersion j.hom.hom.left] :
    IsClosedEmbedding (G.fromPlaces V i j) := by
  exact IsClosedEmbedding.piMap fun v : V =>
    ((G.localization v.val).component i).placeHomeomorph.symm.toHomeomorph.isClosedEmbedding.comp
      (X.isClosedEmbedding_affinePointsTarget _ (placeCompletion F v.val) j)

theorem range_fromPlaces : (G.fromPlaces V i j).range = (G.coefficientHom V i j).range := by
  let f := fun v : V => X.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v.val).symm.toAlgHom)
  have he (x : ∀ v : V, PlaceGroupPoints F X v.val) :
      G.fromPlaces V i j x = G.coefficientHom V i j (fun v => f v (x v)) :=
    funext fun v => G.fromPlace_image i j v.val (x v)
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(he x).symm⟩
  · rintro ⟨x,rfl⟩
    have hs (v : V) : Function.Surjective (f v) :=
      (WeilChart.affinePointMap_bijective X _ (AtPlace.equiv F v.val).symm.bijective).surjective
    choose y hy using fun v => hs v (x v)
    exact ⟨y,(he y).trans (congrArg (G.coefficientHom V i j) (funext hy))⟩

theorem unipotent_height (hu : IsUnipotent X) (x : ∀ v : V, PlaceGroupPoints F X v.val) :
    G.height V i (G.fromPlaces V i j x) = 1 := by
  apply Finset.prod_eq_one
  intro v _
  apply Multiplicative.toAdd.injective
  change characterLog F (G.component i).G (ofPlace F _ v.val
    (((G.localization v.val).component i).toPlacePoints
      (((G.localization v.val).component i).fromPlacePoints
        (X.affinePointsTarget j (placeCompletion F v.val) (x v))))) = 0
  rw [ComponentLocalization.toPlacePoints_fromPlacePoints, characterLog_eq_zero_iff,
    mem_normOneSubgroup]
  intro χ
  rw [characterNorm_ofPlace]
  change placeNorm F v.val (characterUnits F _ χ _ (X.affinePointsTarget j _ (x v))) = 1
  rw [← characterUnits_comp F X _ j,
    ← show (characterRestrict j (Additive.ofMul χ)).toMul = j ≫ χ from rfl,
    hu.rationalCharacter_eq_zero (characterRestrict j (Additive.ofMul χ)), characterUnits_zero, map_one]

end GlobalKGroup

namespace GlobalLeviEmbedding.RationalParabolic

variable {m : GlobalLeviEmbedding M G} {i : M.Index} (R : m.RationalParabolic i)
    (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

theorem affine_radical : IsAffine R.U.X.left := by
  have : IsAffineHom R.P.X.hom := R.levi.isAffineHom
  have : IsClosedImmersion R.j.hom.hom.left := R.radical.1.isClosedSubgroup
  have : IsAffineHom R.U.X.hom := by
    have ha : IsAffineHom (R.j.hom.hom.left ≫ R.P.X.hom) := inferInstance
    simpa only [Over.w] using ha
  exact isAffine_of_isAffineHom R.U.X.hom

theorem finiteType_radical : LocallyOfFiniteType R.U.X.hom := by
  have := R.radical.1.smooth
  infer_instance

attribute [local instance] affine_radical finiteType_radical

/-- The radical map into the height subgroup, using the vanishing of
all restricted characters. -/
def radicalMap (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    (∀ v : V, PlaceGroupPoints F R.U v.val) →* R.radicalGroup Z V := by
  let f := G.fromPlaces V (m.index i) (R.j ≫ R.p)
  have hh (x) : f x ∈ height (m := m) i Z V := by
    unfold height
    rw [Z.domain_indices hv]
    change G.height V (m.index i) (f x) ∈ Z.heightImage (m.index i)
    rw [show G.height V (m.index i) (f x) = 1 from G.unipotent_height V _ _ R.radical.1.isUnipotent x]
    exact Subgroup.one_mem _
  refine (f.codRestrict _ hh).codRestrict _ fun x => ?_
  change f x ∈ (G.coefficientHom V (m.index i) (R.j ≫ R.p)).range
  rw [← G.range_fromPlaces]
  exact ⟨x,rfl⟩

theorem radicalMap_surjective : Function.Surjective (R.radicalMap Z V hv) := by
  intro a
  have ha : a.val.val ∈ (G.coefficientHom V (m.index i) (R.j ≫ R.p)).range := a.property
  rw [← G.range_fromPlaces] at ha
  obtain ⟨x,hx⟩ := ha
  exact ⟨x,Subtype.ext (Subtype.ext hx)⟩

theorem closed_radicalMap : IsClosedEmbedding (R.radicalMap Z V hv) := by
  have : IsClosedImmersion R.j.hom.hom.left := R.radical.1.isClosedSubgroup
  have : IsClosedImmersion R.p.hom.hom.left := R.parabolic.isClosedSubgroup
  have : IsClosedImmersion (R.j ≫ R.p).hom.hom.left := by
    change IsClosedImmersion (R.j.hom.hom.left ≫ R.p.hom.hom.left)
    infer_instance
  apply (R.closed_radicalGroup Z V).isClosedEmbedding_subtypeVal.of_comp_iff.mp
  apply (OrbitalLift.closed_domain Z V _).isClosedEmbedding_subtypeVal.of_comp_iff.mp
  exact G.closed_fromPlaces V _ (R.j ≫ R.p)

variable (du : ∀ v : V, Measure (PlaceGroupPoints F R.U v.val))

def radicalHaar (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :=
  (Measure.pi du).map (R.radicalMap Z V hv)

theorem radicalHaar_isHaar (hu : ∀ v, (du v).IsHaarMeasure) :
    (R.radicalHaar Z V du hv).IsHaarMeasure := by
  have : ∀ v, (du v).IsHaarMeasure := hu
  exact isHaarMeasure_map _ _ (R.closed_radicalMap Z V hv).continuous
    (R.radicalMap_surjective Z V hv) (R.closed_radicalMap Z V hv).tendsto_cocompact

theorem integral_radicalHaar (φ : R.radicalGroup Z V → ℂ) :
    (∫ a, φ a ∂R.radicalHaar Z V du hv) =
      ∫ x, φ (R.radicalMap Z V hv x) ∂Measure.pi du :=
  (R.closed_radicalMap Z V hv).measurableEmbedding.integral_map φ

end GlobalLeviEmbedding.RationalParabolic

namespace LeviInduction

variable {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)

/-- Use local Iwasawa choices and the actual product of local radical measures. -/
def integrationOfPlaces (R : ∀ i, I.embedding.RationalParabolic i)
    (K : ∀ i, (R i).LocalIwasawa A.V)
    (du : ∀ i, ∀ v : A.V, Measure (PlaceGroupPoints F (R i).U v.val))
    (hu : ∀ i v, (du i v).IsHaarMeasure) : I.Integration :=
  I.integrationOfLocal R K (fun i => (R i).radicalHaar A.Z A.V (du i) A.T.arch)
    (fun i => (R i).radicalHaar_isHaar A.Z A.V A.T.arch (du i) (hu i))

end LeviInduction
end Langlands.Stabilization.Geometric
