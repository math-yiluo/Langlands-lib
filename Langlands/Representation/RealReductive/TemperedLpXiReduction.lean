import Langlands.Analysis.SphericalCoefficientBound
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.TemperedLpXi
import Langlands.Representation.RealReductive.TemperedXiIntegrability
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Reduction of the temperedness equivalence to two spherical facts

The continuity, positivity, compact invariance and product law of `Ξ` give the
analytic implication from `L^{2+ε}` to `Ξ` when `Ξ` is symmetric on the zero
group. Together with `L^p` integrability of `Ξ` for `p > 2`, this gives both
implications in the temperedness comparison. -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure
open Langlands.Analysis Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Inversion symmetry of the elementary spherical function on the zero group. -/
def SphericalXiSymmetricStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType → ∀ (d : R.IwasawaCoordinates) (g : R.zeroGroup),
      sphericalXi d ((g⁻¹ : R.zeroGroup) : G) = sphericalXi d (g : G)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {π : HilbertRepresentation.{v, w} G} {d : R.IwasawaCoordinates}
  {μ : Measure R.zeroGroup}

/-- The `L^{2+ε}` condition implies the `Ξ` bound if `Ξ` is symmetric on `⁰G`. -/
theorem IsTempered.isTemperedXi_of_symmetry (h : IsTempered R π μ)
    (hR : R.IsInnerType) [IsHaarMeasure μ]
    (hsym : ∀ g : R.zeroGroup, sphericalXi d ((g⁻¹ : R.zeroGroup) : G) = sphericalXi d (g : G)) :
    IsTemperedXi R π d := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hR μ
  let : μ.IsInvInvariant := R.isInvInvariant_zeroGroup_haar hR μ
  let K₀ := R.maximalCompact.subgroupOf R.zeroGroup
  let e : R.maximalCompact ≃ₜ* K₀ := R.maximalCompactZeroGroupEquiv
  let : CompactSpace K₀ := e.surjective.compactSpace e.continuous
  let : SecondCountableTopology K₀ :=
    TopologicalSpace.Subtype.secondCountableTopology (K₀ : Set R.zeroGroup)
  let ν := HarishChandraSchwartz.normalizedHaar K₀
  let νK := HarishChandraSchwartz.normalizedHaar R.maximalCompact
  have he : MeasurePreserving e νK ν :=
    e.toMonoidHom.measurePreserving e.continuous e.surjective (by simp [νK, ν])
  have hmod (k : K₀) : modularCharacter k = 1 := by
    change modularCharacterFun k = 1
    have hm := map_right_mul_eq_modularCharacterFun_smul ν k
    rw [map_mul_right_eq_self] at hm
    have hmass := congrArg (fun m : Measure K₀ => m Set.univ) hm
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hmass
    exact_mod_cast hmass.symm
  let : ν.IsInvInvariant :=
    ⟨by simpa only [hmod, ENNReal.coe_one, withDensity_const, one_smul] using
      (Langlands.Haar.haarInversionDensity K₀ ν).1⟩
  let φ : R.zeroGroup → ℝ := fun g => sphericalXi d (g : G)
  have hφ : Continuous φ := (continuous_sphericalXi d).comp continuous_subtype_val
  have hprod : HasSphericalProduct ν φ := by
    intro x y
    have hp := he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : K₀ => φ (x * (z : R.zeroGroup) * y))
    rw [← hp]
    simpa only [φ, Subgroup.coe_mul, e, R.coe_maximalCompactZeroGroupEquiv] using
      integral_sphericalXi_mul_compact_mul d (x : G) (y : G)
  have hleft (k : K₀) (x : R.zeroGroup) : φ ((k : R.zeroGroup) * x) = φ x := by
    obtain ⟨k, rfl⟩ := e.surjective k
    exact sphericalXi_compact_mul d k (x : G)
  have hright (k : K₀) (x : R.zeroGroup) : φ (x * (k : R.zeroGroup)) = φ x := by
    obtain ⟨k, rfl⟩ := e.surjective k
    exact sphericalXi_mul_compact d (x : G) k
  let ρ := π.action.comp R.zeroGroup.subtype
  have hρcont (v : π.Space) : Continuous (fun g : R.zeroGroup => ρ g v) :=
    π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have horbit (v : π.Space) :
      Set.range (fun k : K₀ => ρ (k : R.zeroGroup) v) =
        Set.range (fun k : R.maximalCompact => linearRepresentation π.action (k : G) v) :=
    (e.surjective.range_comp (fun k : K₀ => ρ (k : R.zeroGroup) v)).symm
  refine ⟨h.1, fun v hv w hw => ?_⟩
  have hvdim := (mem_kFiniteVectors_iff _ _ v).mp hv
  have hwdim := (mem_kFiniteVectors_iff _ _ w).mp hw
  have hwLp (p : ℝ) (hp : 2 < p) :
      MemLp (fun g : R.zeroGroup => inner ℂ w (ρ g w)) (ENNReal.ofReal p) μ :=
    h.2 p hp w hw w hw
  obtain ⟨C, -, hC⟩ := sphericalCoefficientBound (ν := ν) (φ := φ) μ ρ
    h.1.norm_action hρcont hφ hprod (fun g => sphericalXi_pos d (g : G)) hsym hleft hright
    w v hwLp (by rwa [horbit]) (by rwa [horbit])
  exact ⟨C, hC⟩

/-- The temperedness comparison follows from integrability and symmetry of `Ξ` on `⁰G`. -/
def TemperedLpXiReductionStatement : Prop :=
  SphericalXiLpStatement.{u, v} →
    SphericalXiSymmetricStatement.{u, v} → TemperedLpXiStatement.{u, v, w}

theorem temperedLpXiReduction : TemperedLpXiReductionStatement.{u, v, w} := by
  intro hLp hsym 𝔸 _ _ _ _ _ G _ _ _ R hR _ _ μ hμ d π _ _
  let : IsHaarMeasure μ := hμ
  exact ⟨fun h => h.isTemperedXi_of_symmetry hR (hsym 𝔸 G R hR d),
    fun h => h.isTempered_of_sphericalXiLp hLp hR hμ⟩

end Langlands.RealReductive
