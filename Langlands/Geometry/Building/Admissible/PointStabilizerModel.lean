import Langlands.FieldTheory.HenselianSeparableDepthLattice
import Langlands.Geometry.Building.Admissible.FiniteUnramifiedExtensionValuation
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.IntegerVertexFixerApproximation
import Langlands.Geometry.Building.ApartmentFacetClosureFixing
import Langlands.Geometry.Building.IntegerValuationVertexBoundedOvergroups
import Langlands.Geometry.Building.IntegerValuationOneStabilizerBounded
import Langlands.Geometry.Building.UnramifiedCentralizerNormOneBoundednessReduction
import Langlands.Geometry.Building.UnramifiedZeroRootFiltrationBoundedReduction
import Langlands.Geometry.Building.QuasiSplitBoundedApartmentExistence
import Langlands.GroupScheme.Rational.DimensionLEOneQuasiSplitProof
import Langlands.BruhatTits.IntegralModels.UnramifiedFullModelConstruction
import Langlands.GroupScheme.IntegralModel.MaximalBoundedConstruction
import Langlands.GroupScheme.IntegralModel.SmoothIntersectionConstruction
import Langlands.GroupScheme.IntegralModel.FiniteIndexEnlargementProof

/-! # Smooth models of the norm-one stabilizer over finite unramified-field extensions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

private theorem exists_order_one (hv : Function.Surjective v) :
    ∃ t : kˣ, IntegerValuation.order v t = 1 := by
  obtain ⟨t, ht⟩ := hv (WithZero.exp (-1 : ℤ))
  have ht0 : t ≠ 0 := v.ne_zero_iff.mp (by rw [ht]; exact WithZero.exp_ne_zero)
  exact ⟨Units.mk0 t ht0, by
    rw [IntegerValuation.order, IntegerValuation.orderUnits_toAdd, Units.val_mk0, ht,
      WithZero.log_exp]
    norm_num⟩

variable [ValuativeRel k] [v.Compatible]

/-- The norm-one stabilizer of a point admits a smooth affine integral model
when the one-stabilizers are algebraically bounded. -/
theorem exists_smoothPointModel_of_bounded (B : IntegerValuationBuildingData v G)
    (hv : Function.Surjective v) [HenselianLocalRing v.valuationSubring]
    [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)]
    (hbounded : ∀ y, IsAlgebraicallyBounded k G.X (B.oneStabilizer y : Set (rationalPoints G)))
    (x : B.Apartment) :
    ∃ M : IntegralModel v.valuationSubring k G,
      M.IsSmooth ∧ M.integralPoints = B.oneStabilizer (B.apartmentMap x) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsDiscreteValuationRing v.valuationSubring :=
    Langlands.FieldTheory.integerValuationSubring_isDiscreteValuationRing v hv
  have hunit := exists_order_one hv
  have hcommon := B.hasCommonApartments hunit
  have hΨ := B.isAffineRootSystemWithRankZero_affineRoots hunit
  have hvertexModel (A : ValuationSubring k)
      (hA : A = (ValuativeRel.valuation k).valuationSubring)
      [IsDiscreteValuationRing A] [HenselianLocalRing A]
      [IsAlgClosed (IsLocalRing.ResidueField A)]
      (y : B.ReducedBuilding) (hy : B.IsVertex y) :
      ∃ M : IntegralModel A k G, M.IsSmooth ∧ M.integralPoints = B.oneStabilizer y := by
    subst A
    exact maximalBoundedIntegralModel k G B.isConnectedReductive.smooth _
      (B.maximal_oneStabilizer_vertex_of_isAlgebraicallyBounded hcommon hy (hbounded y))
  have hO : v.valuationSubring = (ValuativeRel.valuation k).valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv v (ValuativeRel.valuation k))
  obtain ⟨Y, hY, hvertices, hle, hnormal, hindex⟩ :=
    B.finiteVertexFixerApproximation_of_closedFacetsFixedByVertices hΨ
      (B.smul_apartmentMap_eq_of_vertices_fixed hΨ) 1 {x} (Set.singleton_nonempty x)
      (fun f => by simpa only [Set.image_singleton] using bddAbove_singleton (a := f x))
  obtain ⟨M, hM, hMp⟩ := IntegralModel.exists_smoothModel_finset_iInf
    IntegralModel.smoothIntersection B.isConnectedReductive.smooth B.oneStabilizer Y hY
    (fun y hy => hvertexModel v.valuationSubring hO y (hvertices y hy))
  let V := characterValuationKernel v G ⊓
    B.pointwiseFixer ((fun z => (1 : rationalPoints G) • B.apartmentMap z) '' {x})
  have hle' : M.integralPoints ≤ V := hMp ▸ hle
  have hnormal' : (M.integralPoints.subgroupOf V).Normal := hMp ▸ hnormal
  have hindex' : (M.integralPoints.subgroupOf V).FiniteIndex := hMp ▸ hindex
  obtain ⟨N, j, hN⟩ := IntegralModel.finiteIndexEnlargement
    v.valuationSubring k G B.isConnectedReductive.smooth M hM V hle' hnormal' hindex'
  refine ⟨N, hN.1, hN.2.1.trans ?_⟩
  ext p
  simp [V, B.mem_oneStabilizer, B.apartment.mem_pointwiseFixer]

end IntegerValuationBuildingData

namespace MaximalUnramified

/-- The point model for a finite extension of the maximal unramified field,
using quasi-splitness to obtain the centralizer and root-group bounds. -/
theorem exists_smoothPointModel
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (k : Type u) [Field k] [Algebra (inertiaFixedField F) k]
    [FiniteDimensional (inertiaFixedField F) k]
    (v : Valuation k (WithZero (Multiplicative ℤ))) [ValuativeRel k] [v.Compatible]
    (hv : Function.Surjective v) (e : ℕ)
    (he : ∀ a : inertiaFixedField F, v (algebraMap (inertiaFixedField F) k a) = valuation F a ^ e)
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G) (x : B.Apartment) :
    ∃ M : IntegralModel v.valuationSubring k G,
      M.IsSmooth ∧ M.integralPoints = B.oneStabilizer (B.apartmentMap x) := by
  obtain ⟨hH, hres⟩ := valuationSubring_henselian_and_residue_isAlgClosed_of_pow F k v e he
  have hqs : IsQuasiSplit G := henselianDiscreteQuasiSplit_of_dimensionLEOne
    dimensionLEOneQuasiSplit k v hv hH hres G B.isConnectedReductive
  have hZ := hqs.isTorus_of_represents_maximalSplitTorusCentralizer
    B.isMaximalSplitTorus B.centralizer.isRepresentedBy
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsClosedImmersion B.centralizer.j.hom.hom.left := B.centralizer.isClosedSubgroup
  let : IsAffine B.centralizer.Z.X.left := isAffine_of_isAffineHom B.centralizer.j.hom.hom.left
  have hb := isAlgebraicallyBounded_characterUnitLocus_of_pow F k v e he B.centralizer.Z hZ
  have hbZ : IsAlgebraicallyBounded k B.centralizer.Z.X
      (characterValuationKernel v B.centralizer.Z : Set (rationalPoints B.centralizer.Z)) := by
    convert hb using 1
    ext p
    exact mem_characterValuationKernel
  exact B.exists_smoothPointModel_of_bounded hv (B.isAlgebraicallyBounded_oneStabilizer
    (hbZ.image_rationalPointsMap B.centralizer.j)
    (B.isAlgebraicallyBounded_filtration_of_quasiSplit
      quasiSplitIntegerBoundedApartmentExistence hv hH hqs)) x

end MaximalUnramified

end Langlands.Geometry.Building
