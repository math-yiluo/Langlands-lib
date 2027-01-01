import Langlands.Covering.KazhdanPatterson.KPLeviSectionAction
import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Smooth sections for a normal locally profinite subgroup -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 340000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPSectionRealization
open _root_.MeasureTheory Filter Langlands.Archimedean
open scoped _root_.Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal]

/-- The subrepresentation of vectors smooth under the normal subgroup. -/
def smoothAlong {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) :
    Subrepresentation ρ where
  toSubmodule := smoothVectors (ρ.comp N.subtype)
  apply_mem_toSubmodule := by
    intro g v hv
    obtain ⟨L,hL⟩ := hv
    let c : N →* N := (MulAut.conjNormal g⁻¹).toMonoidHom
    have hc : Continuous c := continuous_induced_rng.mpr <|
      (IsTopologicalGroup.continuous_conj g⁻¹).comp continuous_subtype_val
    refine ⟨L.comap c hc, ?_⟩
    change ∀ u : L.comap c hc, ρ u.val.val (ρ g v) = ρ g v
    intro u
    apply (ρ.inv_apply_eq_iff (g := g)).mp
    have h := hL ⟨c u.val,u.property⟩
    change ρ (g⁻¹ * u.val.val * (g⁻¹)⁻¹) v = v at h
    simpa only [inv_inv, map_mul, Module.End.mul_apply] using h

theorem smoothAlong_smooth {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) :
    IsSmooth ((smoothAlong N ρ).toRepresentation.comp N.subtype) := by
  intro v
  obtain ⟨L,hL⟩ := v.property
  exact ⟨L,fun u => Subtype.ext (hL u)⟩

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace N] [TotallyDisconnectedSpace N]
  {P : Subgroup G} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  (σ : ContRepresentation ℂ P Z)
local notation "F" => σ.coindV (subgroupSubtypeHom P)
local notation "R" => (σ.coind (subgroupSubtypeHom P)).toRepresentation ℂ G _

omit [T2Space G] [N.Normal] [LocallyCompactSpace N] [TotallyDisconnectedSpace N] in
private theorem exists_fixed_average (f : F) (L : OpenSubgroup N) (hL : IsCompact (L : Set N))
    (S : Set G) (ε : ℝ) (h : ∀ u : L, ∀ x ∈ S, dist (f.val (x * u.val.val)) (f.val x) ≤ ε) :
    ∃ a : F, a ∈ fixedVectors ((R).comp N.subtype) L.toSubgroup ∧
      ∀ x ∈ S, dist (a.val x) (f.val x) ≤ ε := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let : MeasurableSpace L := borel _
  have : BorelSpace L := ⟨rfl⟩
  have : IsTopologicalGroup L := inferInstanceAs (IsTopologicalGroup L.toSubgroup)
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  have : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set N)
  let ν : Measure L := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  let b (x : G) (u : L) := f.val (x * u.val.val)
  have hb : Continuous (Function.uncurry b) :=
    f.val.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hi (x : G) : Integrable (b x) ν :=
    (hb.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let a : C(G,Z) := ⟨fun x => ∫ u, b x u ∂ν, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν) hb isCompact_univ⟩
  have ha : a ∈ F := by
    intro p x
    change (∫ u, b ((p : G) * x) u ∂ν) = σ p (∫ u, b x u ∂ν)
    rw [← (σ p).integral_comp_comm (hi x)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [b]
    rw [mul_assoc]
    exact f.property p _
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · intro v
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change (∫ u, b (x * v.val.val) u ∂ν) = ∫ u, b x u ∂ν
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := ν) (b x) (v : L))
    exact integral_congr_ae (Eventually.of_forall fun u => congrArg f.val (mul_assoc _ _ _))
  · intro x hx
    change dist (∫ u, b x u ∂ν) (f.val x) ≤ ε
    have he : (∫ u, b x u - f.val x ∂ν) = (∫ u, b x u ∂ν) - f.val x := by
      rw [integral_sub (hi x) (integrable_const _), integral_const]
      simp
    rw [dist_eq_norm, ← he]
    have ht : ∀ᵐ u ∂ν, ‖b x u - f.val x‖ ≤ ε :=
      Eventually.of_forall fun u => (dist_eq_norm (b x u) (f.val x)).symm.le.trans (h u x hx)
    simpa using norm_integral_le_of_norm_le_const ht

/-- Smooth vectors for the normal subgroup are dense in the continuous
coinduction for the compact-open topology. -/
theorem dense_smoothAlong_coind : Dense ((smoothAlong N R).toSubmodule : Set F) := by
  intro f
  rw [closure_subtype, mem_closure_iff_nhds_basis
    (nhds_basis_uniformity Metric.uniformity_basis_dist_le.compactConvergenceUniformity)]
  rintro ⟨S,ε⟩ ⟨hS,hε⟩
  let t : N → C(G,Z) := fun u => f.val.comp (ContinuousMap.mulRight u.val)
  have ht : Continuous t := ContinuousMap.continuous_of_continuous_uncurry t
    (f.val.continuous.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst)))
  have h1 : t 1 = f.val := by ext x; change f.val (x * 1) = _; rw [mul_one]
  have hv : Tendsto t (𝓝 1) (𝓝 f.val) := h1 ▸ ht.tendsto 1
  have hu := (nhds_basis_uniformity Metric.uniformity_basis_dist_le.compactConvergenceUniformity
    (x := f.val)).tendsto_right_iff.mp hv (S,ε) ⟨hS,hε⟩
  obtain ⟨L,hL,hU⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig N).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ hu
  obtain ⟨a,ha,he⟩ := exists_fixed_average N σ f L hL S ε (fun u => hU u.property)
  exact ⟨a.val,⟨a,⟨L,ha⟩,rfl⟩,he⟩

end Langlands.KazhdanPatterson.KPSectionRealization
