import Langlands.Covering.KazhdanPatterson.KPSectionTorusSlice
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Local regularity of maps on Eisenstein section slices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.Global NumberField
open scoped _root_.Topology

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {p : E →* AdelicGL K r}

/-- In a function space on the torus preimage, the subspace of vectors right invariant
under the finite-adelic elements of `U`. -/
def kpTorusRightInvariantSubmodule (p : E →* AdelicGL K r) (T : Subgroup E)
    (V : Submodule ℂ (T → ℂ)) (U : Set T) : Submodule ℂ V where
  carrier := {f | ∀ u ∈ U, AdelicGL.infinite K r (p u) = 1 →
    ∀ x : T, (f : T → ℂ) (x * u) = f.val x}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro f g hf hg u hu hfin x
    change (f : T → ℂ) (x * u) + (g : T → ℂ) (x * u) = f.val x + g.val x
    rw [hf u hu hfin x, hg u hu hfin x]
  smul_mem' := by
    intro a f hf u hu hfin x
    change a * (f : T → ℂ) (x * u) = a * f.val x
    rw [hf u hu hfin x]

variable [TopologicalSpace E]

/-- If the right cosets `H y` for one finite set `F` cover the nonzero loci of all
functions at the prescribed level, evaluation on `F` embeds the fixed-level
subspace into a finite-dimensional function space. -/
theorem finiteDimensional_kpTorusRightInvariantSubmodule
    (T H : Subgroup E) (hH : H ≤ T) (χ : H →* ℂˣ) (U : Set T) (F : Finset T)
    (hF : ∀ φ : T → ℂ,
      (∀ (m : H) (x : T), φ (⟨m, hH m.2⟩ * x) = (χ m : ℂ) * φ x) →
      (∀ u ∈ U, AdelicGL.infinite K r (p u) = 1 → ∀ e, φ (e * u) = φ e) →
      ∀ x, φ x ≠ 0 → ∃ y ∈ F, ((x * y⁻¹ : T) : E) ∈ H) :
    FiniteDimensional ℂ (kpTorusRightInvariantSubmodule p T
      (kpTorusInducedFunctions p T H hH χ) U) := by
  let V := kpTorusInducedFunctions p T H hH χ
  let W := kpTorusRightInvariantSubmodule p T V U
  let j : W →ₗ[ℂ] (T → ℂ) := V.subtype.comp W.subtype
  let i : W →ₗ[ℂ] (F → ℂ) := LinearMap.pi fun y => (LinearMap.proj y.val).comp j
  classical
  change FiniteDimensional ℂ W
  refine FiniteDimensional.of_injective i ?_
  intro f g hfg
  let k := f - g
  have hk : i k = 0 := (map_sub i f g).trans (sub_eq_zero.mpr hfg)
  have hk₀ : k = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change j k x = 0
    by_contra hx
    obtain ⟨y, hy, hxy⟩ := hF (j k) k.val.property.2.2 k.property x hx
    let m : H := ⟨(x * y⁻¹ : T), hxy⟩
    have hmy : (⟨m, hH m.2⟩ : T) * y = x := inv_mul_cancel_right x y
    have hy₀ : j k y = 0 := congrFun hk ⟨y, hy⟩
    exact hx (by
      rw [← hmy]
      have h := k.val.property.2.2 m y
      change j k ((⟨m, hH m.2⟩ : T) * y) = (χ m : ℂ) * j k y at h
      rw [h, hy₀, mul_zero])
  exact sub_eq_zero.mp hk₀

/-- A linear functional on a finite-dimensional space embedded in a function space is
a finite linear combination of point evaluations. -/
theorem exists_finset_pointEvaluations_of_finiteDimensional {X : Type v} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (j : V →ₗ[ℂ] (X → ℂ)) (hj : Function.Injective j) (L : V →ₗ[ℂ] ℂ) :
    ∃ (F : Finset X) (c : X → ℂ), ∀ f : V, L f = ∑ t ∈ F, c t * j f t := by
  classical
  let ev (t : X) : Module.Dual ℂ V := (LinearMap.proj t).comp j
  let A := Submodule.span ℂ (Set.range ev)
  have hA : A.dualCoannihilator = ⊥ := by
    refine A.dualCoannihilator.eq_bot_iff.mpr fun f hf => hj ?_
    funext t
    have ht := (Submodule.mem_dualCoannihilator f).mp hf (ev t) (Submodule.subset_span ⟨t, rfl⟩)
    simpa only [ev, LinearMap.comp_apply, LinearMap.proj_apply, map_zero, Pi.zero_apply] using ht
  have htop : A = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := A), hA,
      Submodule.dualAnnihilator_bot]
  have hL : L ∈ A := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  refine ⟨c.support, c, fun f => ?_⟩
  simpa only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ev,
    LinearMap.comp_apply, LinearMap.proj_apply] using congrArg (fun ℓ : Module.Dual ℂ V => ℓ f) hc.symm

variable [IsTopologicalGroup E]

/-- Near a point of the cover, its torus slices share a common finite level. -/
theorem exists_nhds_kpSectionTorusSlice_rightInvariant (hp : Continuous p)
    (T : Subgroup E) (hTT : T ≤ borelTorusPreimage p) (hT : T ≤ borelPreimage p)
    {f : E → ℂ} (hf : HasFiniteLevel p f) (g : E) :
    ∃ V ∈ 𝓝 g, ∃ U ∈ 𝓝 (1 : T), ∀ z ∈ V, ∀ u ∈ U,
      AdelicGL.infinite K r (p u) = 1 → ∀ x : T,
        kpSectionTorusSlice p T hT f z (x * u) = kpSectionTorusSlice p T hT f z x := by
  let C (zu : E × T) := zu.1⁻¹ * (zu.2 : E) * zu.1
  have hC : Continuous C :=
    (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst
  have hC1 : C (g, (1 : T)) = 1 := by simp [C]
  have h := (hC.tendsto' (g, (1 : T)) 1 hC1).eventually hf
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.mp h
  let U₁ : Set T := {u | AdelicGL.infinite K r (p u) = 1 →
    borelHalfModulus p ⟨u, hT u.2⟩ = 1}
  have hU₁ : U₁ ∈ 𝓝 (1 : T) := eventually_borelHalfModulus_eq_one hp hTT hT
  refine ⟨V, hV, U ∩ U₁, inter_mem hU hU₁, fun z hz u hu hfin x => ?_⟩
  have hfin' : AdelicGL.infinite K r (p (C (z, u))) = 1 := by
    simp only [C, map_mul, map_inv, hfin, mul_one, inv_mul_cancel]
  have htrans := hVU (Set.mk_mem_prod hz hu.1) hfin' ((x : E) * z)
  have hmul : (x : E) * z * C (z, u) = (x : E) * u * z := by
    dsimp only [C]
    group
  rw [hmul] at htrans
  have hδ : (borelHalfModulus p ⟨u, hT u.2⟩ : ℂ) = 1 := by
    have hu₁ : borelHalfModulus p ⟨u, hT u.2⟩ = 1 := hu.2 hfin
    rw [hu₁, Units.val_one]
  rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul,
    hδ, mul_one, Subgroup.coe_mul, htrans]

/-- Local expressions by finite sums of point evaluations of torus slices preserve
continuity and archimedean smoothness. -/
theorem regular_of_eventually_eq_kpSectionTorusSlice_sum
    (T : Subgroup E) (hT : T ≤ borelPreimage p) {f φ : E → ℂ}
    (hfc : Continuous f) (hfs : IsArchimedeanSmooth p f)
    (hφ : ∀ g, ∃ (F : Finset T) (c : T → ℂ),
      φ =ᶠ[𝓝 g] fun z => ∑ t ∈ F, c t * kpSectionTorusSlice p T hT f z t) :
    Continuous φ ∧ IsArchimedeanSmooth p φ := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨F, c, hfg⟩ := hφ g
    have hcont : Continuous (fun z => ∑ t ∈ F, c t * kpSectionTorusSlice p T hT f z t) := by
      simp only [kpSectionTorusSlice_apply]
      exact continuous_finsetSum F fun t _ => continuous_const.mul
        (continuous_const.mul (hfc.comp (continuous_const.mul continuous_id)))
    exact hcont.continuousAt.congr hfg.symm
  · intro g
    obtain ⟨F, c, hfg⟩ := hφ g
    have ht (t : T) : IsArchimedeanSmooth p (fun z => f ((t : E) * z)) := by
      intro z
      obtain ⟨h, hh⟩ := hfs ((t : E) * z)
      exact ⟨h, by simpa only [IsArchimedeanSlice, mul_assoc] using hh⟩
    have hterm (t : T) : IsArchimedeanSmooth p
        (fun z => c t * kpSectionTorusSlice p T hT f z t) := by
      simp only [kpSectionTorusSlice_apply]
      exact ((ht t).smul (borelHalfModulus p ⟨t, hT t.2⟩ : ℂ)⁻¹).smul (c t)
    have hsum : IsArchimedeanSmooth p
        (fun z => ∑ t ∈ F, c t * kpSectionTorusSlice p T hT f z t) := by
      classical
      clear hfg
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact isArchimedeanSmooth_zero (p := p)
      | @insert t F htF hF =>
        simp only [Finset.sum_insert htF]
        exact (hterm t).add hF
    obtain ⟨h, hh⟩ := hsum g
    have heq := ((continuous_const.mul continuous_id : Continuous fun y : E => g * y).tendsto'
      1 g (mul_one g)).eventually hfg
    refine ⟨h, ?_⟩
    filter_upwards [hh, heq] with y hy hy' x hx
    exact hy'.trans (hy x hx)

end Langlands.KazhdanPatterson
