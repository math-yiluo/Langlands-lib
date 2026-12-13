import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.SphericalTraceAverage
import Langlands.Representation.RealReductive.SphericalXiInversion
import Langlands.Representation.RealReductive.TemperedLpXiReduction

/-! # Compact averages of traces of tempered representations -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}

/-- Spherical bound for compact translates of a trace coefficient on the zero group. -/
theorem IsTempered.traceAverage_le (h : IsTempered R π μ)
    (hR : R.IsInnerType) (d : R.IwasawaCoordinates)
    (T : π.Space →L[ℂ] π.Space) (hT : IsTraceClass T) :
    let K₀ := R.maximalCompact.subgroupOf R.zeroGroup
    letI : CompactSpace K₀ := R.maximalCompactZeroGroupEquiv.surjective.compactSpace
      R.maximalCompactZeroGroupEquiv.continuous
    let ν := HarishChandraSchwartz.normalizedHaar K₀
    Continuous (fun g : R.zeroGroup => operatorTrace ((π.action (g : G)).comp T)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : R.zeroGroup,
        compactSubgroupDoubleAverage ν (fun g => ‖operatorTrace ((π.action (g : G)).comp T)‖) x ≤
          sphericalXi d (x : G) * C := by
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
  let S : Submodule ℂ π.Space := Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact
  have hd : Dense (S : Set π.Space) := by
    have hcl : S.topologicalClosure = ⊤ := by
      have hcl₀ := topologicalClosure_inf_kFiniteVectors R π.toFrechet ⊤
        isClosed_univ (fun _ _ _ => Submodule.mem_top)
      rw [top_inf_eq] at hcl₀
      exact hcl₀
    intro x
    rw [← Submodule.topologicalClosure_coe, hcl]
    exact Submodule.mem_top
  refine exists_traceAverage_le_of_coefficient ν ρ h.1.norm_action hρcont φ
    (coefficientAverage_le_of_dense ν ρ h.1.norm_action hρcont φ hd ?_) T hT
  intro v hv w x
  refine compactSubgroupDoubleAverage_norm_coefficient_le_spherical μ ρ h.1.norm_action hρcont
    hφ hprod (fun g => sphericalXi_pos d (g : G)) (fun g => R.sphericalXi_inversion hR d g)
    hleft hright v w ?_ x
  exact fun p hp => h.2 p hp v hv v hv

end Langlands.RealReductive
