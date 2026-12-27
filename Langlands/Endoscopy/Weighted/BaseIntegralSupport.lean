import Langlands.Endoscopy.Weighted.BaseCosetRepresentatives
import Langlands.Endoscopy.Weighted.ToralLeviModel

/-! # Integral support in the base Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Langlands.AlgebraicGeometry.PointTopology Nonstandard SimultaneousTransfer
open RationalLie GeometricLie StableOrbit
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000
open scoped ENNReal

/-- Choose representatives for just the double cosets meeting a given set. -/
theorem CosetRepresentatives.exists_image {Λ G : Type*} [Group Λ] [Group G]
    (t : Λ →* G) (K : Subgroup G) (s : Set G) :
    ∃ x : (DoubleCoset.mk t.range K '' s) → G, CosetRepresentatives t K s x := by
  let p := DoubleCoset.mk t.range K
  have hp (i : p '' s) : ∃ g ∈ s, p g = i.val := i.property
  choose x hx he using hp
  refine ⟨x, hx, ?_, ?_⟩
  · intro g hg
    let i : p '' s := ⟨p g, g, hg, rfl⟩
    obtain ⟨_, ⟨l, rfl⟩, k, hk, h⟩ := DoubleCoset.eq.mp (show p (x i) = p g from he i)
    exact ⟨i, l, k, hk, h⟩
  · intro i j l k hk h
    apply Subtype.ext
    rw [← he i, ← he j]
    exact DoubleCoset.eq.mpr ⟨_, ⟨l, rfl⟩, k, hk, h⟩

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : U.Normalized) (b : RegularParameter π ρ S)
    (c : LeviClasses (U.y b))

local notation "τ" => C.chartVector 0
local notation "ξ" => C.modelVector h.integral.pinning (τ)
local notation "ι₀" => C.B.cellLeviHom (ξ)
local notation "R₀" => U.faceRow h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) b

/-- Read the support in any closed model of the specified Levi subgroup. -/
theorem mem_baseSupport_iff (N : IntegralModel ↥𝒪[F] F C.M)
    (φ : N.Hom C.B C.i) (hc : IsClosedSubgroup φ.hom) :
    c ∈ U.baseSupport h b ↔ ∃ g : rationalPoints C.M,
      g⁻¹ • GeometricLie.endpoint K C.M (U.y b) ((U.orbit b).A.repr c) ∈ lattice N := by
  let y₀ := GeometricLie.endpoint K C.M (U.y b) ((U.orbit b).A.repr c)
  have hs := (C.centralizer_iff _).mpr (C.chart_zeros 0)
  have hr := C.B.isRepresentedBy_cellLeviHom (ξ)
  rw [C.generic_modelVector] at hr
  let f := hs.isoOfIsRepresentedBy hr
  have hf : f.hom ≫ (ι₀) = C.i := hs.isoOfIsRepresentedBy_hom_comp hr
  have hface : f.hom = C.faceMap h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) := by
    apply hr.hom_ext
    rw [hf, C.faceMap_comp]
  let P := cellPointsEquiv f
  change (∃ g : (R₀).row.G, g⁻¹ • (R₀).row.point c ∈ (R₀).row.U) ↔ _
  refine (P.surjective.exists (p := fun g : (R₀).row.G =>
    g⁻¹ • (R₀).row.point c ∈ (R₀).row.U)).trans ?_
  apply exists_congr
  intro g
  change Lie.targetMapLinear (ι₀) F ((rationalPoints.map f.hom g)⁻¹ •
    U.facePoint h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) b c) ∈ lattice C.B ↔
    g⁻¹ • (y₀) ∈ lattice N
  unfold facePoint
  rw [← hface, ← map_inv, ← target_smul C.M f.hom, ← LinearMap.comp_apply,
    ← Lie.targetMapLinear_comp, hf]
  exact (φ.mem_lieLattice_iff hc ((GenericLie.equiv ↥𝒪[F] C.M).symm (g⁻¹ • (y₀)))).symm

/-- Double cosets that have an integral translate of the given endpoint. -/
def baseIntegralImage (N : IntegralModel ↥𝒪[F] F C.M) (R : U.StabilizerTorus b c) :
    Set (DoubleCoset.Quotient (R.translations.range : Set (rationalPoints C.M))
      (N.integralPoints : Set (rationalPoints C.M))) :=
  DoubleCoset.mk R.translations.range N.integralPoints ''
    {g : rationalPoints C.M | g⁻¹ • GeometricLie.endpoint K C.M (U.y b)
      ((U.orbit b).A.repr c) ∈ lattice N}

/-- The extended count is the cardinality of the image of the integral locus
in the double quotient by stabilizer translations and integral points. -/
theorem baseCosetCount_eq_card_image (N : IntegralModel ↥𝒪[F] F C.M)
    (φ : N.Hom C.B C.i) (hc : IsClosedSubgroup φ.hom) (R : U.StabilizerTorus b c) :
    U.baseCosetCount h b c = (ENat.card (U.baseIntegralImage b c N R) : ℝ≥0∞) := by
  obtain ⟨_, hx⟩ := CosetRepresentatives.exists_image R.translations N.integralPoints
    {g | g⁻¹ • GeometricLie.endpoint K C.M (U.y b) ((U.orbit b).A.repr c) ∈ lattice N}
  exact U.baseCosetCount_eq_card h b c N φ hc R hx

/-- Nonvanishing is taken before conversion of the count to a real number. -/
theorem mem_baseSupport_iff_ne_zero : c ∈ U.baseSupport h b ↔ U.baseCosetCount h b c ≠ 0 := by
  refine ⟨fun hm => ?_, fun hn => Classical.byContradiction fun hm => hn (U.baseCosetCount_zero h b hm)⟩
  obtain ⟨A⟩ := C.exists_toralModel h.integral.pinning
  obtain ⟨g, hg⟩ := (U.mem_baseSupport_iff h b c A.levi A.inclusion A.closed).mp hm
  rw [U.baseCosetCount_eq_card_image h b c A.levi A.inclusion A.closed (U.stabilizerTorus b c),
    ← ENNReal.tsum_one, Ne, ENNReal.tsum_eq_zero]
  exact fun hzero => one_ne_zero (hzero ⟨_, g, hg, rfl⟩)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
