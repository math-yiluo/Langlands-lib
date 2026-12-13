import Langlands.Representation.RealReductive.ProductChartInverse
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Langlands.Representation.RealReductive.AdjointExponential

noncomputable section

set_option autoImplicit false

open Filter Topology Langlands.LinearLieGroup
open scoped commutatorElement

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A

local notation "valG" => fun g : G => ((R.toUnits g : Aˣ) : A)

/-- Initial velocities of analytic curves in a subgroup, with analyticity tested
in the ambient algebra near the identity. No closedness of the subgroup is needed. -/
def subgroupVelocities (H : Subgroup G) : Submodule ℝ R.lieAlgebra where
  carrier := {X | ∃ f : ℝ → G, f 0 = 1 ∧ (∀ t, f t ∈ H) ∧
    AnalyticAt ℝ (valG ∘ f) 0 ∧ HasDerivAt (valG ∘ f) (X : A) 0}
  zero_mem' := ⟨fun _ => 1, rfl, fun _ => H.one_mem, analyticAt_const, hasDerivAt_const _ _⟩
  add_mem' := by
    rintro X Y ⟨f, hf, hfm, hfa, hfd⟩ ⟨g, hg, hgm, hga, hgd⟩
    refine ⟨fun t => f t * g t, by simp [hf, hg], fun t => H.mul_mem (hfm t) (hgm t), ?_⟩
    simp only [Function.comp_def, map_mul, Units.val_mul]
    refine ⟨hfa.mul hga, ?_⟩
    simpa [Function.comp_def, hf, hg] using! hfd.mul hgd
  smul_mem' := by
    rintro c X ⟨f, hf, hfm, hfa, hfd⟩
    let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
    refine ⟨f ∘ L, by simp [hf], fun t => hfm _, ?_⟩
    have he : L 0 = 0 := map_zero L
    rw [← Function.comp_assoc]
    refine ⟨hfa.comp_of_eq (L.analyticAt 0) he, ?_⟩
    have hd : HasDerivAt L c 0 := by simpa [L] using (L.hasFDerivAt (x := 0)).hasDerivAt
    simpa only [SetLike.val_smul] using hfd.scomp_of_eq 0 hd he.symm


theorem analyticAt_exp_smul_val (X : R.lieAlgebra) :
    AnalyticAt ℝ (fun t : ℝ => valG (R.exp (t • X))) 0 := by
  simp only [coe_toUnits_exp, SetLike.val_smul]
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (((ContinuousLinearMap.id ℝ ℝ).smulRight (X : A)).analyticAt 0)

theorem adjoint_sub_mem_subgroupVelocities (g : G) (Y : R.lieAlgebra) :
    R.adjoint g Y - Y ∈ R.subgroupVelocities (commutator G) := by
  refine ⟨fun t => R.exp (t • R.adjoint g Y) * R.exp (t • -Y), by simp, fun t => ?_, ?_⟩
  · dsimp only
    rw [← map_smul (R.adjoint g), R.exp_adjoint_eq, smul_neg, R.exp_neg, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · simp only [Function.comp_def, map_mul, Units.val_mul]
    refine ⟨(R.analyticAt_exp_smul_val _).mul (R.analyticAt_exp_smul_val _), ?_⟩
    simpa [sub_eq_add_neg] using! (R.hasDerivAt_toUnits_exp_smul (R.adjoint g Y)).mul
      (R.hasDerivAt_toUnits_exp_smul (-Y))

/-- The abstract commutator subgroup realizes the entire derived ideal as velocities. -/
theorem derived_le_subgroupVelocities_commutator :
    (LieAlgebra.derivedSeries ℝ R.lieAlgebra 1).toSubmodule ≤
      R.subgroupVelocities (commutator G) := by
  change (⁅(⊤ : LieIdeal ℝ R.lieAlgebra), (⊤ : LieIdeal ℝ R.lieAlgebra)⁆).toSubmodule ≤ _
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨X, -, Y, -, rfl⟩
  have hd := R.hasDerivAt_adjoint_exp_smul_apply X Y 0
  simp only [zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] at hd
  apply (R.subgroupVelocities (commutator G)).closed_of_finiteDimensional.mem_of_tendsto
    hd.tendsto_slope_zero
  filter_upwards with t
  simp only [zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq]
  exact Submodule.smul_mem _ _ (R.adjoint_sub_mem_subgroupVelocities _ _)

private theorem exists_velocity_map (H : Subgroup G) (h : ∀ X, X ∈ R.subgroupVelocities H) :
    ∃ f : R.lieAlgebra → G, f 0 = 1 ∧ (∀ X, f X ∈ H) ∧
      AnalyticAt ℝ (valG ∘ f) 0 ∧ HasFDerivAt (valG ∘ f) R.lieAlgebra.toSubmodule.subtypeL 0 := by
  classical
  let b := Module.finBasis ℝ R.lieAlgebra
  let L := fun i => (b.coord i).toContinuousLinearMap
  let T := fun i => (L i).smulRight (b i : A)
  have hs (s : Finset (Fin (Module.finrank ℝ R.lieAlgebra))) :
      ∃ f : R.lieAlgebra → G, f 0 = 1 ∧ (∀ X, f X ∈ H) ∧
        AnalyticAt ℝ (valG ∘ f) 0 ∧ HasFDerivAt (valG ∘ f) (∑ i ∈ s, T i) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨fun _ => 1, rfl, fun _ => H.one_mem, analyticAt_const, hasFDerivAt_const _ _⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg, hgm, hga, hgd⟩ := ih
      obtain ⟨f, hf, hfm, hfa, hfd⟩ := h (b i)
      have hd : HasFDerivAt (valG ∘ f ∘ L i) (T i) 0 := by
        have hd := hfd.hasFDerivAt
        rw [← map_zero (L i)] at hd
        exact (hd.comp 0 (L i).hasFDerivAt).congr_fderiv (by ext; simp [T])
      have ha := hfa.comp_of_eq ((L i).analyticAt 0) (map_zero _)
      refine ⟨fun X => f (L i X) * g X, by simp [hf, hg], fun X => H.mul_mem (hfm _) (hgm _), ?_⟩
      simp only [Function.comp_def, map_mul, Units.val_mul]
      refine ⟨ha.mul hga, (hd.fun_mul' hgd).congr_fderiv ?_⟩
      rw [Finset.sum_insert hi]
      ext X
      simp [hf, hg, add_comm]
  obtain ⟨f, hf, hfm, hfa, hfd⟩ := hs Finset.univ
  refine ⟨f, hf, hfm, hfa, hfd.congr_fderiv ?_⟩
  ext X
  have he := congrArg (R.lieAlgebra.toSubmodule.subtypeL) (b.sum_repr X)
  rw [map_sum] at he
  simpa [T, L] using! he

/-- A subgroup whose analytic curves realize all velocities is open. -/
theorem isOpen_of_subgroupVelocities (H : Subgroup G) (h : ∀ X, X ∈ R.subgroupVelocities H) :
    IsOpen (H : Set G) := by
  obtain ⟨f, hf, hfm, hfa, hfd⟩ := R.exists_velocity_map H h
  let p := subspaceProj R.lieAlgebra.toSubmodule
  let F := R.expChart 1 ∘ f
  have he (g : G) : R.expChart 1 g = p ((expPartialHomeomorph A).symm (valG g)) := by
    change p ((expPartialHomeomorph A).symm (((((R.toUnits.rangeRestrict 1)⁻¹ *
      R.toUnits.rangeRestrict g : R.toUnits.range) : Aˣ) : A))) = _
    rw [map_one, inv_one, one_mul]
    rfl
  have hv : (valG ∘ f) 0 = 1 := by simp [hf]
  have ha : AnalyticAt ℝ F 0 := by
    simp only [F, Function.comp_def, he]
    exact (p.analyticAt _).comp (analyticAt_expSymm_one.comp_of_eq hfa hv)
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ R.lieAlgebra) 0 := by
    have hl := hasFDerivAt_expSymm_one (𝔸 := A)
    rw [← hv] at hl
    simp only [F, Function.comp_def, he]
    refine (p.hasFDerivAt.comp 0 (hl.comp 0 hfd)).congr_fderiv ?_
    ext X
    exact congrArg Subtype.val (subspaceProj_coe R.lieAlgebra.toSubmodule X)
  have h0 : R.expChart 1 1 = 0 := R.isExpLieAlgebra.chart_self (R.rangeEquiv 1)
  have hF : F 0 = 0 := by rw [show F 0 = R.expChart 1 (f 0) by rfl, hf, h0]
  obtain ⟨ψ, hψa, hψ, hi⟩ := exists_analyticAt_localInverse ha hF hd
  have hs : (1 : G) ∈ (R.expChart 1).source := by
    let := R.expChartedSpace
    exact mem_chart_source R.lieAlgebra (1 : G)
  have hfc : ContinuousAt f 0 :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuousAt_iff.2 hfa.continuousAt
  have hn : ∀ᶠ X in 𝓝 (0 : R.lieAlgebra), f (ψ X) ∈ (R.expChart 1).source := by
    have hc : ContinuousAt (f ∘ ψ) 0 := hfc.comp_of_eq hψa.continuousAt hψ
    exact hc.preimage_mem_nhds ((R.expChart 1).open_source.mem_nhds (by simpa [hψ, hf]))
  have ht := (R.expChart 1).continuousAt hs
  rw [ContinuousAt, h0] at ht
  apply H.isOpen_of_mem_nhds
  filter_upwards [ht.eventually hi, ht.eventually hn, (R.expChart 1).open_source.mem_nhds hs]
    with g hg hg' hg''
  exact (show f (ψ (R.expChart 1 g)) = g from (R.expChart 1).injOn hg' hg'' hg) ▸ hfm _

end Langlands.RealReductive.RealReductiveGroup
