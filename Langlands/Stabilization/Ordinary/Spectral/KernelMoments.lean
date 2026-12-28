import Langlands.Stabilization.Ordinary.Spectral.KernelDetection

/-! # Finite moments of translated kernel families -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 95000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w

variable {G : Type u} [TopologicalSpace G] [Group G] {ι : Type*}

namespace KernelAlgebra

/-- Left translates of the generators need only belong to their linear span. -/
def Translated (k : ι → C_c(G, ℂ)) : Prop :=
  ∀ x : G, ∀ i, ∃ b ∈ Submodule.span ℂ (range k), ∀ y, b (x * y) = k i y

variable {k : ι → C_c(G, ℂ)} (H : KernelAlgebra k) (ht : Translated k)
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
  (dg : Measure G) [dg.IsHaarMeasure]

include H ht

theorem vanishes {φ : G → ℂ} (hc : Continuous φ)
    (hz : ∀ g ∈ Submodule.span ℂ (range k), (∫ y, g y * φ y ∂dg) = 0) (x : G) : φ x = 0 := by
  have hs (g : C_c(G, ℂ)) (hg : g ∈ Submodule.span ℂ (range k)) :
      ∃ b ∈ Submodule.span ℂ (range k), ∀ y, b (x * y) = g y := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨i,rfl⟩ := hg; exact ht x i
    | zero => exact ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
    | add g h _ _ h₁ h₂ =>
      obtain ⟨b,hb,hb'⟩ := h₁
      obtain ⟨c,hc',hc''⟩ := h₂
      exact ⟨b + c, Submodule.add_mem _ hb hc', fun y => congrArg₂ (· + ·) (hb' y) (hc'' y)⟩
    | smul a g _ h =>
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨a • b, Submodule.smul_mem _ a hb, fun y => congrArg (a • ·) (hb' y)⟩
  suffices φ (x * 1) = 0 by simpa using this
  refine H.vanishes_at_one dg (φ := fun y => φ (x * y)) (hc.comp (continuous_const.mul continuous_id)) ?_
  intro g hg
  obtain ⟨b,hb,he⟩ := hs g hg
  have h := hz b hb
  rw [← integral_mul_left_eq_self _ x] at h
  simpa only [he] using h

/-- Match finitely many continuous moments exactly with a single function
in the span. The moment map can be vector-valued. -/
theorem moments {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    (T : C_c(G, ℂ) →ₗ[ℂ] Y) (F : G → Y) (hc : Continuous F)
    (he : ∀ b : C_c(G, ℂ), T b = ∫ y, b y • F y ∂dg) (b : C_c(G, ℂ)) :
    ∃ f ∈ Submodule.span ℂ (range k), T f = T b := by
  let S := (Submodule.span ℂ (range k)).map T
  suffices T b ∈ S from this
  by_contra hn
  obtain ⟨d,hd,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let L := LinearMap.toContinuousLinearMap d
  have hpair (g : C_c(G, ℂ)) : (∫ y, g y * L (F y) ∂dg) = L (T g) := by
    have hi : Integrable (fun y => g y • F y) dg :=
      (g.continuous.smul hc).integrable_of_hasCompactSupport g.hasCompactSupport.smul_right
    rw [he, ← L.integral_comp_comm hi]
    simp only [map_smul, smul_eq_mul]
  have hzero (x : G) : L (F x) = 0 := by
    refine H.vanishes ht dg (L.continuous.comp hc) ?_ x
    intro g hg
    simp only [Function.comp_apply, hpair]
    apply (Submodule.mem_bot ℂ).mp
    rw [← hz]
    exact ⟨T g, ⟨g,hg,rfl⟩, rfl⟩
  apply hd
  change L (T b) = 0
  rw [← hpair]
  simp [hzero]

open UnitaryOrbit

variable [SecondCountableTopology G] {X : Type*} (r : X → UnitaryClass.{u,v} G)
  (A : ∀ a, Space r a →L[ℂ] Space r a) [∀ a, FiniteDimensional ℂ (A a).range]

/-- A common middle kernel for all entries of a finite family of compressed
operators. Equality holds on the full representation spaces. -/
theorem match_operators (s : Finset X) (b : C_c(G, ℂ)) :
    ∃ f ∈ Submodule.span ℂ (range k), ∀ a ∈ s,
      A a * (r a).integratedLinear dg f * (A a).adjoint =
      A a * (r a).integratedLinear dg b * (A a).adjoint := by
  let V := fun a => (A a).range
  let J := Σ a : ↥s, Fin (Module.finrank ℂ (V a.val))
  let l (i : J) := i.1.val
  let e (a : X) := Module.finBasis ℂ (V a)
  let x (i : J) := (A (l i)).adjoint (e (l i) i.2).val
  let F (g : G) (i : J) := (A (l i)).rangeRestrict (action (r (l i)).model g (x i))
  have hc : Continuous F := continuous_pi fun i =>
    (A (l i)).rangeRestrict.continuous.comp
      (show Continuous (fun g => action (r (l i)).model g (x i)) from
        continuous_induced_rng.mpr ((r (l i)).model.continuous (x i).val))
  let T : C_c(G, ℂ) →ₗ[ℂ] (∀ i : J, V (l i)) := LinearMap.pi fun i =>
    (A (l i)).rangeRestrict.toLinearMap.comp
      ((ContinuousLinearMap.apply ℂ (Space r (l i)) (x i)).toLinearMap.comp ((r (l i)).integratedLinear dg))
  have he (g : C_c(G, ℂ)) : T g = ∫ y, g y • F y ∂dg := by
    have hi : Integrable (fun y => g y • F y) dg :=
      (g.continuous.smul hc).integrable_of_hasCompactSupport g.hasCompactSupport.smul_right
    funext i
    have hci : Continuous (fun y => (r (l i)).model.act y (x i)) :=
      continuous_induced_rng.mpr ((r (l i)).model.continuous (x i).val)
    have hi' : Integrable (fun y => g y • (r (l i)).model.act y (x i)) dg :=
      (g.continuous.smul hci).integrable_of_hasCompactSupport g.hasCompactSupport.smul_right
    refine Eq.trans ?_ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun j => ↥(V (l j))) i).integral_comp_comm hi)
    change (A (l i)).rangeRestrict ((r (l i)).model.integrated dg g (x i)) = _
    rw [UnitaryModel.integrated_apply, ← (A (l i)).rangeRestrict.integral_comp_comm hi']
    exact integral_congr_ae (ae_of_all _ fun y => map_smul (A (l i)).rangeRestrict _ _)
  obtain ⟨f,hf,heq⟩ := H.moments ht dg T F hc he b
  refine ⟨f,hf,fun a ha => ?_⟩
  let R (g : C_c(G, ℂ)) := A a * (r a).integratedLinear dg g * (A a).adjoint
  have hr : (R f).toLinearMap.comp (V a).subtype = (R b).toLinearMap.comp (V a).subtype :=
    (e a).ext fun j => congrArg Subtype.val (congrFun heq ⟨⟨a,ha⟩,j⟩)
  apply ContinuousLinearMap.ext
  intro y
  have hmem := Submodule.sub_starProjection_mem_orthogonal (K := (A a).range) y
  rw [ContinuousLinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero] at hmem
  change A a ((r a).integratedLinear dg f ((A a).adjoint y)) =
    A a ((r a).integratedLinear dg b ((A a).adjoint y))
  change (A a).adjoint y = (A a).adjoint ((V a).starProjection y) at hmem
  rw [hmem]
  exact DFunLike.congr_fun hr ((V a).orthogonalProjectionOnto y)

end KernelAlgebra
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.KernelAlgebra.Translated
