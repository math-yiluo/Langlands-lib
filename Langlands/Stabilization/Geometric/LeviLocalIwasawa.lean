import Langlands.Stabilization.Geometric.LeviParabolicFactors
import Langlands.Global.AdelicLocalModularComparison

/-! # From local Iwasawa decompositions to induction on a central height group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.TraceFormula.Ordinary.RationalTest
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 950000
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

/-- The local image of a map into a component, in coefficient coordinates. -/
def atCoefficient {X : GroupScheme (Spec (CommRingCat.of F))} (j : X ⟶ (G.component i).G)
    (v : Place F) : X.affinePoints (CommAlgCat.of F (AtPlace F v)) →*
      ((G.localGroup v).component ((G.localization v).index i)).points :=
  (rationalPoints.map ((G.localization v).component i).iso.hom).comp
    ((baseChangeCoeffEquiv F (AtPlace F v) (G.component i).G).symm.toMonoidHom.comp
      (X.affinePointsTarget j _))

theorem fromPlace_image {X : GroupScheme (Spec (CommRingCat.of F))} (j : X ⟶ (G.component i).G)
    (v : Place F) (p : PlaceGroupPoints F X v) :
    ((G.localization v).component i).fromPlacePoints (X.affinePointsTarget j (placeCompletion F v) p) =
      G.atCoefficient i j v (X.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom) p) := by
  unfold ComponentLocalization.fromPlacePoints atCoefficient
  simp only [MonoidHom.comp_apply]
  exact congrArg (rationalPoints.map _) (congrArg _
    (DFunLike.congr_fun (X.affinePointsTarget_naturality j
      (CommAlgCat.ofHom (AtPlace.equiv F v).symm.toAlgHom)) p))

theorem localHeight_compact (v : Place F) (K : Subgroup (PlaceGroupPoints F (G.component i).G v))
    (hc : IsCompact (K : Set (PlaceGroupPoints F (G.component i).G v)))
    {x : PlaceGroupPoints F (G.component i).G v} (hx : x ∈ K) :
    G.localHeight i v (((G.localization v).component i).fromPlacePoints x) = 1 := by
  apply Multiplicative.toAdd.injective
  change characterLog F (G.component i).G (ofPlace F _ v
    (((G.localization v).component i).toPlacePoints
      (((G.localization v).component i).fromPlacePoints x))) = 0
  rw [ComponentLocalization.toPlacePoints_fromPlacePoints, characterLog_eq_zero_iff,
    mem_normOneSubgroup]
  intro χ
  rw [characterNorm_ofPlace]
  exact AdelicGroupPoints.localCharacterNorm_eq_one_of_mem_compact χ hc hx

end GlobalKGroup

namespace GlobalLeviEmbedding.RationalParabolic

variable {m : GlobalLeviEmbedding M G} {i : M.Index} (R : m.RationalParabolic i)
    (V : Finset (Place F))

/-- Local Iwasawa choices on the original group scheme at the completions. -/
structure LocalIwasawa where
  K : ∀ v : V, Subgroup (PlaceGroupPoints F (G.component (m.index i)).G v.val)
  compact : ∀ v, IsCompact (K v : Set (PlaceGroupPoints F (G.component (m.index i)).G v.val))
  factor : ∀ (v : V) (x : PlaceGroupPoints F (G.component (m.index i)).G v.val),
    ∃ p : PlaceGroupPoints F R.P v.val, ∃ k ∈ K v,
      R.P.affinePointsTarget R.p (placeCompletion F v.val) p * k = x

namespace LocalIwasawa

variable {R V} (D : R.LocalIwasawa V) (Z : GlobalCentralTorus G)

def product : Subgroup (G.ComponentPoints V (G.indices V (m.index i))) :=
  Subgroup.pi Set.univ fun v : V => (D.K v).map
    (((G.localization v.val).component (m.index i)).fromPlacePoints)

theorem closedBound : IsCompact (D.product : Set (G.ComponentPoints V (G.indices V (m.index i)))) :=
  isCompact_univ_pi fun v : V => (D.compact v).image
    (((G.localization v.val).component (m.index i)).continuous_fromPlacePoints)

theorem product_height (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    D.product ≤ Z.domain V (G.indices V (m.index i)) := by
  intro k hk
  rw [Z.domain_indices hv]
  have e : G.height V (m.index i) k = 1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    obtain ⟨x,hx,he⟩ := hk v (Set.mem_univ _)
    change G.localHeight (m.index i) v.val (k v) = 1
    rw [← he]
    exact G.localHeight_compact (m.index i) v.val _ (D.compact v) hx
  exact (show G.height V (m.index i) k ∈ Z.heightImage (m.index i) from
    e.symm ▸ (Z.heightImage (m.index i)).one_mem)

/-- The product compact on the target domain. -/
def subgroup : Subgroup (height (m := m) i Z V) := D.product.subgroupOf _

theorem compact_subgroup : IsCompact (D.subgroup Z : Set (height (m := m) i Z V)) :=
  (OrbitalLift.closed_domain Z V _).isClosedEmbedding_subtypeVal.isCompact_preimage D.closedBound

theorem factor_product (x : G.ComponentPoints V (G.indices V (m.index i))) :
    ∃ p : Points V R.P, ∃ k ∈ D.product, G.coefficientHom V (m.index i) R.p p * k = x := by
  let l := fun v : V => (G.localization v.val).component (m.index i)
  choose p k hk he using fun v : V => D.factor v ((l v).toPlacePoints (x v))
  refine ⟨fun v => R.P.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v.val).symm.toAlgHom) (p v),
    fun v => (l v).fromPlacePoints (k v),fun v _ => ⟨k v,hk v,rfl⟩,?_⟩
  funext v
  have e := congrArg (l v).fromPlacePoints (he v)
  rw [map_mul, ComponentLocalization.fromPlacePoints_toPlacePoints] at e
  change ((G.localization v.val).component (m.index i)).fromPlacePoints _ * _ = _ at e
  rw [G.fromPlace_image] at e
  exact e

theorem iwasawa (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (x : height (m := m) i Z V) : ∃ p : R.parabolicGroup Z V, ∃ k ∈ D.subgroup Z, p.val * k = x := by
  obtain ⟨p,k,hk,he⟩ := D.factor_product x.val
  let b : height (m := m) i Z V := ⟨k,D.product_height Z hv hk⟩
  refine ⟨⟨x * b⁻¹,⟨p,?_⟩⟩,b,hk,inv_mul_cancel_right x b⟩
  exact eq_mul_inv_iff_mul_eq.mpr he

end LocalIwasawa
end GlobalLeviEmbedding.RationalParabolic

namespace LeviInduction

variable {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)

/-- Assemble the integration data using local compact factors and a compatible
choice of scale on the radical. -/
def integrationOfLocal (R : ∀ i, I.embedding.RationalParabolic i)
    (K : ∀ i, (R i).LocalIwasawa A.V) (du : ∀ i, Measure ((R i).radicalGroup A.Z A.V))
    (hu : ∀ i, (du i).IsHaarMeasure) : I.Integration where
  R := R
  K i := (K i).subgroup A.Z
  compact i := (K i).compact_subgroup A.Z
  iwasawa i := (K i).iwasawa A.Z A.T.arch
  du := du
  haarU := hu

end LeviInduction
end Langlands.Stabilization.Geometric
