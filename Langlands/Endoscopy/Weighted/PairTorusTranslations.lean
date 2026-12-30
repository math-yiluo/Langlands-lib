import Langlands.Endoscopy.Weighted.PairPoleSupport
import Langlands.Endoscopy.Weighted.PairCompactTransport
import Langlands.Endoscopy.Weighted.CompletedLieDescent

/-! # Rational translations on torus positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000
open Langlands.AlgebraicGeometry.PointTopology Plancherel

namespace TorusOrders
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Remove a translation with the prescribed orders of all rational characters. -/
theorem exists_representative (hT : IsTorus T.toGrp) (x : rationalPoints T.toGrp) :
    ∃ l, (representative T hT l)⁻¹ * x ∈ rationalCommonNormKernel T.toGrp := by
  have := finite T hT
  let l := Multiplicative.ofAdd ((orders T).rangeRestrict (Additive.ofMul x))
  refine ⟨l, (orders_eq_zero T _).mp ?_⟩
  change orders T (-Additive.ofMul (TranslationLattice.sectionHom (orders T) l) +
    Additive.ofMul x) = 0
  rw [map_add, map_neg, TranslationLattice.sectionHom_spec]
  exact neg_add_cancel _

end TorusOrders

namespace LocalLieFamily.PairPositions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
attribute [local instance] actualDescentPointTop descentPointGroup
variable {c : LeviClasses (U.y b)} (R : U.StabilizerTorus b c)

/-- The rational translation section in the diagonalizing coordinates of class `c`. -/
def translation : R.Parameters →* (G₀) :=
  transportedTranslations (rationalExtend F (L) C.M) (P.change c) R.translations

theorem in_stabilizer (y : rationalPoints C.M) (hy : pointInChart (P.change c) y ∈ T₀) :
    y ∈ stabilizer (rationalPoints C.M) (U.baseEndpoint b c) := by
  rw [P.mem_torus_iff, target, ← P.same c] at hy
  change (P.change c * rationalExtend F (L) C.M y * (P.change c)⁻¹) • _ = _ at hy
  rw [mul_smul, inv_smul_smul, mul_smul, ← extend_action] at hy
  exact mem_stabilizer_iff.mpr (RationalLie.extend_injective (L) C.M
    (MulAction.injective (P.change c) hy))

theorem chart_unit (x : rationalPoints R.T.toGrp) (hx : x ∈ rationalCommonNormKernel R.T.toGrp) :
    pointInChart (P.change c) (rationalPoints.map R.j x) ∈ K₀ := by
  have : IsAffineHom R.T.X.hom := R.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine R.T.X.left := isAffine_of_isAffineHom R.T.X.hom
  have : Smooth R.T.toGrp.X.hom := R.maximal.1.smooth
  let : TopologicalSpace (rationalPoints R.T.toGrp) := rationalPointTopology F R.T.X
  have hc : IsCompact (rationalCommonNormKernel R.T.toGrp : Set (rationalPoints R.T.toGrp)) :=
    torusNormKernelCompactness F R.T.toGrp R.maximal.1
  have hj : Continuous (rationalPoints.map R.j) := continuous_rationalPointMap F R.j.hom.hom
  let J := (rationalCommonNormKernel R.T.toGrp).map (rationalPoints.map R.j)
  have hs : J ≤ stabilizer (rationalPoints C.M) (U.baseEndpoint b c) := by
    rintro _ ⟨v, -, rfl⟩
    rw [stabilizer_eq_elementCentralizer, baseEndpoint, ← R.centralizes.2]
    exact SubgroupFunctor.mem_range.mpr ⟨v, rfl⟩
  exact A.chart_compact (P.change_diagonalizes c) P.regular J (hc.image hj) hs
    ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem chart_cover (y : rationalPoints C.M) (hy : pointInChart (P.change c) y ∈ T₀) :
    ∃ l, (P.translation R l)⁻¹ * pointInChart (P.change c) y ∈ K₀ := by
  have hs := P.in_stabilizer y hy
  rw [stabilizer_eq_elementCentralizer, baseEndpoint, ← R.centralizes.2,
    SubgroupFunctor.mem_range] at hs
  obtain ⟨v, rfl⟩ := hs
  obtain ⟨l, hl⟩ := TorusOrders.exists_representative R.T R.maximal.1 v
  have ht := P.chart_unit R _ hl
  rw [map_mul, map_inv, map_mul, map_inv] at ht
  exact ⟨l, ht⟩

theorem translation_of_intertwiner (h : C.Integral) (hu : ∀ x, Z x ∈ inertiaFixedField F)
    {a : G₀} (ha : a ∈ P.offsetIntertwiners c c) :
    ∃ l, (P.translation R l)⁻¹ * a ∈ K₀ := by
  obtain ⟨t, ht, hk, he⟩ := P.lift_intertwiner h hu c c ha.1 ha.2
  obtain ⟨m, hm⟩ := (P.intertwine_iff c c t).mp he
  have ht' : pointInChart (P.change c) m = t := by
    change P.change c * rationalExtend F (L) C.M m * (P.change c)⁻¹ = t
    rw [hm, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
  obtain ⟨l, hl⟩ := P.chart_cover R m (ht'.symm ▸ ht)
  rw [ht'] at hl
  refine ⟨l, ?_⟩
  have hh := (K₀).mul_mem hl ((K₀).inv_mem hk)
  rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right] at hh

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates) (hu : ∀ x, Z x ∈ inertiaFixedField F)

include D₀ hu in
theorem torus_cover {a a' : G₀} (ha : a ∈ T₀) (ha' : a' ∈ T₀)
    (hc : a ∈ P.positions c) (hc' : a' ∈ P.positions c) :
    ∃ l, (P.translation R l * a')⁻¹ * a ∈ K₀ := by
  have h := D₀.ratio_of_torus hu c c ha ha' hc hc'
  obtain ⟨l, hl⟩ := P.translation_of_intertwiner R D₀.integral hu h
  refine ⟨l, ?_⟩
  have he := LocalLevi.unramified_torus_commute ((T₀).inv_mem ha')
    ((T₀).mul_mem ((T₀).inv_mem (P.translation_mem R l)) ha)
  change Commute a'⁻¹ ((P.translation R l)⁻¹ * a) at he
  rw [mul_inv_rev, mul_assoc, he.eq, mul_assoc]
  exact hl

include D₀ hu in
/-- A supported class other than the distinguished class contributes one orbit. -/
theorem count_of_ne (hv : ν (Z (D.datum.root i)) = 1) (h : U.Normalized)
    (hne : c ≠ U.distinguished b) (hc : c ∈ U.baseSupport h b) :
    U.baseCosetCount h b c = 1 := by
  let R := U.stabilizerTorus b c
  obtain ⟨w, hw⟩ := (P.support h c).mp hc
  obtain ⟨a, ha, ha', -⟩ := D₀.torus_of_ne hu hv c hne hw
  have hx : CosetRepresentatives (P.translation R) (K₀) (P.positions c) (fun _ : Unit => a) := by
    refine ⟨fun _ => ha', ?_, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
    intro x hx
    obtain ⟨z, hz, hz', hk⟩ := D₀.torus_of_ne hu hv c hne hx
    obtain ⟨l, hl⟩ := D₀.torus_cover R hu hz ha hz' ha'
    refine ⟨(), l, _, (K₀).mul_mem hl hk, ?_⟩
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left]
  rw [P.count h c R hx]
  simp

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
