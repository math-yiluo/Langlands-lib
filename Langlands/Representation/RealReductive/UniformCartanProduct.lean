import Langlands.Representation.RealReductive.ProductChartInverse
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Uniform exponential products with a compact parameter -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Langlands.LinearLieGroup Filter Set Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "V" => R.lieAlgebra
local notation "EndV" => V →L[ℝ] V
local notation "D" => (EndV) × V
local notation "valG" => fun g : G => ((R.toUnits g : Aˣ) : A)

private theorem strict_exp_zero {f : D → V} {f' : D →L[ℝ] V} {z : D}
    (hf : HasStrictFDerivAt f f' z) (hz : f z = 0) :
    HasStrictFDerivAt (fun t => valG (R.exp (f t)))
      (R.lieAlgebra.toSubmodule.subtypeL.comp f') z := by
  let j := R.lieAlgebra.toSubmodule.subtypeL
  have he : HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (j (f z)) := by
    rw [hz, map_zero]
    exact hasStrictFDerivAt_exp_zero
  simp only [coe_toUnits_exp]
  exact he.comp z (j.hasStrictFDerivAt.comp z hf)

set_option maxHeartbeats 600000 in
private theorem strict_threeExp {f g h : D → V} {f' g' h' : D →L[ℝ] V} {z : D}
    (hf : HasStrictFDerivAt f f' z) (hg : HasStrictFDerivAt g g' z)
    (hh : HasStrictFDerivAt h h' z) (hf₀ : f z = 0) (hg₀ : g z = 0) (hh₀ : h z = 0) :
    HasStrictFDerivAt (fun t => R.expChart 1 (R.exp (f t) * R.exp (g t) * R.exp (h t)))
      (f' + g' + h') z := by
  let p := subspaceProj R.lieAlgebra.toSubmodule
  let a (t : D) := valG (R.exp (f t) * R.exp (g t) * R.exp (h t))
  have heq (b : G) : R.expChart 1 b = p ((expPartialHomeomorph A).symm (valG b)) := by
    change p ((expPartialHomeomorph A).symm (((((R.toUnits.rangeRestrict 1)⁻¹ *
      R.toUnits.rangeRestrict b : R.toUnits.range) : Aˣ) : A))) = _
    rw [map_one, inv_one, one_mul]
    rfl
  have hd : HasStrictFDerivAt a (R.lieAlgebra.toSubmodule.subtypeL.comp (f' + g' + h')) z := by
    dsimp only [a]
    simp only [map_mul, Units.val_mul]
    have hfg := (R.strict_exp_zero hf hf₀).mul' (𝕜 := ℝ) (E := D) (𝔸 := A) (R.strict_exp_zero hg hg₀)
    have hfull := hfg.mul' (𝕜 := ℝ) (E := D) (𝔸 := A)
      (R.strict_exp_zero hh hh₀)
    refine hfull.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro t
    simp [hf₀, hg₀, hh₀]
    abel
  have hl : HasStrictFDerivAt (expPartialHomeomorph A).symm (1 : A →L[ℝ] A) (a z) := by
    have hl := (analyticAt_expSymm_one (𝔸 := A)).hasStrictFDerivAt
    rw [hasFDerivAt_expSymm_one.fderiv] at hl
    simpa [a, hf₀, hg₀, hh₀] using hl
  simp only [heq]
  exact (p.hasStrictFDerivAt.comp z (hl.comp z hd)).congr_fderiv (by apply ContinuousLinearMap.ext; intro t; simp [p])

/-- The parameter `L` governs the two outer exponential factors. Their first-order
contributions sum to `X - P X`, independently of `L`. -/
def cartanExponentialProduct (P L : EndV) (X : V) : G :=
  R.exp (L X + X - P X) * R.exp (P X) * R.exp (-(L X))

set_option maxHeartbeats 900000 in
private theorem strict_cartanExponentialProduct (P L : EndV) :
    HasStrictFDerivAt (fun z : D => (z.1, R.expChart 1 (R.cartanExponentialProduct P z.1 z.2)))
      (ContinuousLinearEquiv.refl ℝ (D) : D →L[ℝ] D) (L, 0) := by
  have h₁ := (ContinuousLinearMap.fst ℝ (EndV) (V)).hasStrictFDerivAt (x := (L, 0))
  have h₂ := (ContinuousLinearMap.snd ℝ (EndV) (V)).hasStrictFDerivAt (x := (L, 0))
  have hL := h₁.clm_apply (𝕜 := ℝ) (E := D) h₂
  have hP := P.hasStrictFDerivAt.comp (L, (0 : V)) h₂
  have h := R.strict_threeExp ((hL.add h₂).sub hP) hP hL.neg (by simp) (by simp) (by simp)
  have hp := h₁.prodMk (𝕜 := ℝ) (E := D) (F := EndV) (G := V) h
  refine hp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  refine Prod.ext rfl ?_
  simp

/-- The products with parameter in a compact set cover a common neighborhood of one,
even with the Lie variable restricted to any prescribed neighborhood of zero. -/
theorem exists_nhds_cartanExponentialProduct (P : EndV) {K : Set (EndV)} (hK : IsCompact K)
    {W : Set V} (hW : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (1 : G), ∀ L ∈ K, ∀ u ∈ U, ∃ X ∈ W, R.cartanExponentialProduct P L X = u := by
  let : CompleteSpace (D) := FiniteDimensional.complete ℝ _
  let : ChartedSpace V G := R.expChartedSpace
  let e := R.expChart 1
  have he : (1 : G) ∈ e.source := mem_chart_source (V) (1 : G)
  let a (z : D) := R.cartanExponentialProduct P z.1 z.2
  have ha : Continuous a := by
    unfold a cartanExponentialProduct
    have := R.continuous_exp
    fun_prop
  have ha₀ (L : EndV) : a (L, 0) = 1 := by simp [a, cartanExponentialProduct]
  let Φ (z : D) := (z.1, e (a z))
  let S : Set (D) := {z | z.2 ∈ W ∧ a z ∈ e.source}
  have hsub : K ×ˢ ({0} : Set V) ⊆ interior (Φ '' S) := by
    rintro ⟨L, X⟩ ⟨_, hX⟩
    change X = 0 at hX
    subst X
    refine mem_interior_iff_mem_nhds.mpr ?_
    have ht : map Φ (𝓝 (L, 0)) = 𝓝 (L, 0) := by
      have hm : map Φ (𝓝 (L, 0)) = 𝓝 (Φ (L, 0)) :=
        (R.strict_cartanExponentialProduct P L).map_nhds_eq_of_equiv
          (𝕜 := ℝ) (E := D) (F := D) (f := Φ) (f' := ContinuousLinearEquiv.refl ℝ (D))
      simpa only [Φ, ha₀, e, R.expChart_self] using hm
    rw [← ht]
    exact image_mem_map (inter_mem (continuous_snd.continuousAt.preimage_mem_nhds hW)
      (ha.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [ha₀]; exact he))))
  obtain ⟨_, T, _, hT, hKL, hT₀, hinc⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hsub
  have hT' : T ∈ 𝓝 (e 1) := hT.mem_nhds (by rw [show e 1 = 0 from R.expChart_self 1]; exact hT₀ rfl)
  refine ⟨e.source ∩ e ⁻¹' T, inter_mem (e.open_source.mem_nhds he)
    ((e.continuousAt he).preimage_mem_nhds hT'), ?_⟩
  rintro L hL u ⟨hu, hut⟩
  obtain ⟨⟨M, X⟩, ⟨hX, hmem⟩, heq⟩ := interior_subset (hinc (a := (L, e u)) ⟨hKL hL, hut⟩)
  have hML : M = L := congrArg Prod.fst heq
  subst M
  exact ⟨X, hX, e.injOn hmem hu (congrArg Prod.snd heq)⟩

/-- A compact family of solutions of the linearized conjugation equations yields
uniform local conjugacy to the exponential of the image of `P`. -/
theorem exists_nhds_conj_exp_of_compact (P : EndV) {K : Set (EndV)} (hK : IsCompact K)
    {W : Set V} (hW : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g : G, (∃ L ∈ K, ∀ X : V, R.adjoint g⁻¹ (L X) = L X + X - P X) →
      ∀ u ∈ U, ∃ X ∈ W, ∃ k : G, g * u = k * (g * R.exp (P X)) * k⁻¹ := by
  obtain ⟨U, hU, h⟩ := R.exists_nhds_cartanExponentialProduct P hK hW
  refine ⟨U, hU, ?_⟩
  rintro g ⟨L, hL, heq⟩ u hu
  obtain ⟨X, hX, rfl⟩ := h L hL u hu
  refine ⟨X, hX, R.exp (L X), ?_⟩
  rw [cartanExponentialProduct, ← heq, R.exp_adjoint_eq, R.exp_neg]
  group

end Langlands.RealReductive.RealReductiveGroup
