import Langlands.Automorphic.GroupSchemeUniformGrowthRemovableSingularity
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-! # Removable singularities of weakly holomorphic quotients

Let `V` be a complex topological vector space in which every weakly holomorphic curve has
Taylor coefficients, and let `obs i` be a family of continuous linear forms on `V` that
separates points. If every observation `obs i ∘ num` of a weakly holomorphic family `num` is
`den` times a holomorphic scalar function `Φ(·) i`, then near a point where `den` has nonzero
germ the quotient `num / den` is a weakly holomorphic family whose observations are the `Φ(·) i`.
-/

noncomputable section

open Filter Metric Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- On a complex line: if a scalar analytic germ `den` of finite order divides every
observation of a weakly holomorphic curve, then it divides every continuous linear form of the
curve. -/
theorem analyticallyDividesAt_of_observations
    (htaylor : ∀ (U : Set ℂ) (f : ℂ → V), IsOpen U →
      (∀ ℓ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => ℓ (f t)) U) →
      ∀ (n : ℕ), ∀ z ∈ U, ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ, ℓ w = iteratedDeriv n (fun t => ℓ (f t)) z)
    {ι : Type*} (obs : ι → V →L[ℂ] ℂ) (hsep : ∀ w : V, (∀ i, obs i w = 0) → w = 0)
    {U : Set ℂ} (hUo : IsOpen U) (f : ℂ → V)
    (hf : ∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => test (f t)) U)
    {z : ℂ} (hz : z ∈ U) (den : ℂ → ℂ) (hd : AnalyticAt ℂ den z)
    (hdne : analyticOrderAt den z ≠ ⊤)
    (hobs : ∀ i, AnalyticallyDividesAt den (fun t => obs i (f t)) z)
    (test : V →L[ℂ] ℂ) : AnalyticallyDividesAt den (fun t => test (f t)) z := by
  let m := analyticOrderNatAt den z
  have hm : (m : ℕ∞) = analyticOrderAt den z := Nat.cast_analyticOrderNatAt hdne
  have han (φ : V →L[ℂ] ℂ) : AnalyticAt ℂ (fun t => φ (f t)) z :=
    (hf φ).analyticOnNhd hUo _ hz
  have hobsderiv (i : ι) : ∀ k < m, iteratedDeriv k (fun t => obs i (f t)) z = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han (obs i))).mp
    obtain ⟨b, hb, hbeq⟩ := hobs i
    rw [hm, analyticOrderAt_congr hbeq, analyticOrderAt_mul hd hb]
    exact le_add_of_nonneg_right zero_le
  apply analyticallyDividesAt_of_order_le hd (han test) hdne
  rw [← hm, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han test)]
  intro k hk
  obtain ⟨w, hw⟩ := htaylor U f hUo hf k z hz
  have hzero : w = 0 := hsep w fun i => by rw [hw, hobsderiv i k hk]
  rw [← hw test, hzero, map_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Removable singularities for separating observations.** Let `num` be weakly holomorphic on
an open `U` with values in `V`, `den` holomorphic on `U` with nonzero germ at `s₀ ∈ U`, and
`Φ s i` holomorphic in `s ∈ U` for every index `i`, with `obs i (num s) = den s * Φ s i` on `U`.
Then on a neighbourhood `W` of `s₀` there is a weakly holomorphic family `v` with
`obs i (v s) = Φ s i` and `den s • v s = num s`. -/
theorem exists_weaklyHolomorphic_of_mul_eq_observation
    (htaylor : ∀ (U : Set ℂ) (f : ℂ → V), IsOpen U →
      (∀ ℓ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => ℓ (f t)) U) →
      ∀ (n : ℕ), ∀ z ∈ U, ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ, ℓ w = iteratedDeriv n (fun t => ℓ (f t)) z)
    {ι : Type*} (obs : ι → V →L[ℂ] ℂ) (hsep : ∀ w : V, (∀ i, obs i w = 0) → w = 0)
    {U : Set E} (hU : IsOpen U) {s₀ : E} (hs₀ : s₀ ∈ U)
    {num : E → V} {den : E → ℂ} {Φ : E → ι → ℂ}
    (hd : DifferentiableOn ℂ den U) (hdne : ¬ den =ᶠ[𝓝 s₀] 0)
    (hn : ∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (num s)) U)
    (hΦ : ∀ i, DifferentiableOn ℂ (fun s => Φ s i) U)
    (heq : ∀ s ∈ U, ∀ i, obs i (num s) = den s * Φ s i) :
    ∃ W ⊆ U, IsOpen W ∧ s₀ ∈ W ∧ ∃ v : E → V,
      (∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (v s)) W) ∧
      (∀ s ∈ W, ∀ i, obs i (v s) = Φ s i) ∧ ∀ s ∈ W, den s • v s = num s := by
  classical
  obtain ⟨u, r, W, hWo, hsW, hWU, hr, hr2, hline, hcircle⟩ :=
    exists_open_division_circle hU hs₀ hd hdne
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have hsr : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [hr.le]
  have hbr : (r : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball.mpr ((mem_sphere.mp hsr).trans_lt hr2)
  -- data on the slice through `s`
  have hlined (s : E) : Differentiable ℂ (fun t : ℂ => s + t • u) := by fun_prop
  have hnl (s : E) (hs : s ∈ W) (test : V →L[ℂ] ℂ) :
      DifferentiableOn ℂ (fun t : ℂ => test (num (s + t • u))) (ball 0 2) :=
    (hn test).comp (hlined s).differentiableOn (hline s hs)
  have hda (s : E) (hs : s ∈ W) :
      AnalyticOnNhd ℂ (fun t : ℂ => den (s + t • u)) (ball 0 2) :=
    (hd.comp (hlined s).differentiableOn (hline s hs)).analyticOnNhd isOpen_ball
  have hfin (s : E) (hs : s ∈ W) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) :
      analyticOrderAt (fun t : ℂ => den (s + t • u)) z ≠ ⊤ :=
    (hda s hs).analyticOrderAt_ne_top_of_isPreconnected
      (convex_ball (0 : ℂ) 2).isPreconnected hbr hz
      (((hda s hs) r hbr).analyticOrderAt_eq_zero.mpr (hcircle s hs r hsr) ▸ ENat.zero_ne_top)
  -- division of every test along every slice
  have hdiv (s : E) (hs : s ∈ W) (test : V →L[ℂ] ℂ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) :
      AnalyticallyDividesAt (fun t : ℂ => den (s + t • u))
        (fun t : ℂ => test (num (s + t • u))) z := by
    apply analyticallyDividesAt_of_observations htaylor obs hsep isOpen_ball
      (fun t : ℂ => num (s + t • u)) (hnl s hs) hz _ (hda s hs z hz) (hfin s hs z hz)
      _ test
    intro i
    refine ⟨fun t => Φ (s + t • u) i,
      ((hΦ i).comp (hlined s).differentiableOn (hline s hs)).analyticOnNhd isOpen_ball z hz, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact heq _ (hline s hs ht) i
  -- the holomorphic quotients of the tests
  let b (test : V →L[ℂ] ℂ) : E → ℂ := circleDivision den (fun s => test (num s)) u r
  have hb (test : V →L[ℂ] ℂ) : DifferentiableOn ℂ (b test) W :=
    differentiableOn_circleDivision hU hd (hn test) u hr
      (fun s hs z hz => ⟨hline s hs (mem_ball.mpr ((mem_sphere.mp hz).trans_lt hr2)),
        hcircle s hs z hz⟩)
  have hmul (test : V →L[ℂ] ℂ) (s : E) (hs : s ∈ W) : den s * b test s = test (num s) :=
    mul_circleDivision_eq (num := fun t => test (num t)) hd u s hr hr2 (hline s hs)
      (hcircle s hs) (fun z hz => hdiv s hs test z hz)
  -- the Taylor quotient on the slice through `s`
  let k (s : E) : ℕ := analyticOrderNatAt (fun t : ℂ => den (s + t • u)) 0
  have htay (s : E) (hs : s ∈ W) : ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ,
      ℓ w = iteratedDeriv (k s) (fun t : ℂ => ℓ (num (s + t • u))) 0 :=
    htaylor _ _ isOpen_ball (hnl s hs) (k s) 0 h0
  let v (s : E) : V := if hs : s ∈ W then
      (iteratedDeriv (k s) (fun t : ℂ => den (s + t • u)) 0)⁻¹ • (htay s hs).choose
    else 0
  have hv (s : E) (hs : s ∈ W) (test : V →L[ℂ] ℂ) {χ : ℂ → ℂ} (hχ : AnalyticAt ℂ χ 0)
      (hχeq : (fun t : ℂ => test (num (s + t • u))) =ᶠ[𝓝 0]
        (fun t : ℂ => den (s + t • u)) * χ) :
      test (v s) = χ 0 := by
    have hk : analyticOrderAt (fun t : ℂ => den (s + t • u)) 0 = (k s : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt (hfin s hs 0 h0)).symm
    obtain ⟨h1, h2⟩ := iteratedDeriv_eq_mul_of_analyticOrderAt_eq (hda s hs 0 h0) hχ hk hχeq
    simp only [v, hs, dite_true, map_smul, smul_eq_mul,
      (htay s hs).choose_spec test, h1]
    field_simp
  have hvobs (s : E) (hs : s ∈ W) (i : ι) : obs i (v s) = Φ s i := by
    have hχ : AnalyticAt ℂ (fun t : ℂ => Φ (s + t • u) i) 0 :=
      ((hΦ i).comp (hlined s).differentiableOn (hline s hs)).analyticOnNhd isOpen_ball 0 h0
    refine (hv s hs (obs i) hχ ?_).trans (by simp)
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact heq _ (hline s hs ht) i
  refine ⟨W, hWU, hWo, hsW, v, fun test => (hb test).congr fun s hs => ?_, hvobs,
    fun s hs => ?_⟩
  · -- `test ∘ v` is the holomorphic quotient `b test`
    let O : Set ℂ := (fun t : ℂ => s + t • u) ⁻¹' W
    have hOo : IsOpen O := hWo.preimage (hlined s).continuous
    have h0O : (0 : ℂ) ∈ O := by simpa [O] using hs
    have hcomp : AnalyticAt ℂ (fun t : ℂ => b test (s + t • u)) 0 :=
      ((hb test).comp (hlined s).differentiableOn (fun t ht => ht)).analyticOnNhd hOo 0 h0O
    refine (hv s hs test hcomp ?_).trans (by simp)
    filter_upwards [hOo.mem_nhds h0O] with t ht
    exact (hmul test _ ht).symm
  · -- the product `den • v` agrees with `num`, since the observations separate points
    rw [← sub_eq_zero]
    refine hsep _ fun i => ?_
    rw [map_sub, map_smul, smul_eq_mul, hvobs s hs i, heq s (hWU hs) i, sub_self]

section Opens

open Langlands.Analysis.Meromorphic
open scoped Manifold

variable {n : ℕ}

/-- Removal of the singularities of a meromorphic function `f` on an open subset `W` of `ℂⁿ`
with values in `V`, near a point `s₀` of an open set `Ω` on which a separating family of
continuous linear forms carries `f` to holomorphic functions `Φ(·) i`: near `s₀` there is a
weakly holomorphic function whose observations are the `Φ(·) i` and which agrees with `f` on
the domain of holomorphy of `f`. -/
theorem IsMeromorphicOn.exists_weaklyHolomorphic_of_observations
    (htaylor : ∀ (U : Set ℂ) (f : ℂ → V), IsOpen U →
      (∀ ℓ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => ℓ (f t)) U) →
      ∀ (n : ℕ), ∀ z ∈ U, ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ, ℓ w = iteratedDeriv n (fun t => ℓ (f t)) z)
    {ι : Type*} (obs : ι → V →L[ℂ] ℂ) (hsep : ∀ w : V, (∀ i, obs i w = 0) → w = 0)
    {W : TopologicalSpace.Opens (Fin n → ℂ)} {f : W → V} {D : Set W}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D)
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {Φ : (Fin n → ℂ) → ι → ℂ}
    (hΦ : ∀ i, DifferentiableOn ℂ (fun s => Φ s i) Ω)
    (hagree : ∀ t ∈ D, (t : Fin n → ℂ) ∈ Ω → ∀ i, obs i (f t) = Φ t i)
    {s₀ : Fin n → ℂ} (hs₀W : s₀ ∈ W) (hs₀Ω : s₀ ∈ Ω) :
    ∃ W' ⊆ (W : Set (Fin n → ℂ)) ∩ Ω, IsOpen W' ∧ s₀ ∈ W' ∧ ∃ v : (Fin n → ℂ) → V,
      (∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (v s)) W') ∧
      (∀ s ∈ W', ∀ i, obs i (v s) = Φ s i) ∧
      ∀ t ∈ D, (t : Fin n → ℂ) ∈ W' → v t = f t := by
  obtain ⟨hDo, hDd, -, hloc⟩ := hf
  obtain ⟨W₀, hW₀o, hW₀c, hsW₀, g, h, hg, ⟨s₁, hs₁W₀, hgs₁⟩, hh, hgh⟩ := hloc ⟨s₀, hs₀W⟩
  have hopen : ∀ {S : Set W}, IsOpen S → IsOpen (Subtype.val '' S) := fun hS =>
    W.isOpen.isOpenMap_subtype_val _ hS
  set U : Set (Fin n → ℂ) := Subtype.val '' W₀ ∩ Ω with hUdef
  have hUo : IsOpen U := (hopen hW₀o).inter hΩ
  have hs₀U : s₀ ∈ U := ⟨⟨_, hsW₀, rfl⟩, hs₀Ω⟩
  have hgd : DifferentiableOn ℂ (extendOpens g) (Subtype.val '' W₀) :=
    differentiableOn_extendOpens hW₀o hg
  have hhd (test : V →L[ℂ] ℂ) :
      DifferentiableOn ℂ (fun s => test (extendOpens h s)) (Subtype.val '' W₀) := by
    refine (differentiableOn_extendOpens hW₀o (hh test)).congr ?_
    rintro _ ⟨t, -, rfl⟩
    rw [extendOpens_coe, extendOpens_coe]
  have hdne : ¬ extendOpens g =ᶠ[𝓝 s₀] 0 := by
    intro h0
    have hz := eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hgd (hopen hW₀o)
      (hW₀c.isPreconnected.image _ continuous_subtype_val.continuousOn) ⟨_, hsW₀, rfl⟩ h0
    have h1 := hz ⟨s₁, hs₁W₀, rfl⟩
    rw [extendOpens_coe] at h1
    exact hgs₁ h1
  have hcl : U ⊆ closure (U ∩ Subtype.val '' D) := by
    intro s hs
    obtain ⟨⟨t, -, rfl⟩, -⟩ := id hs
    have htD : t ∈ closure D := by rw [hDd.closure_eq]; trivial
    exact hUo.inter_closure ⟨hs, image_closure_subset_closure_image continuous_subtype_val
      ⟨t, htD, rfl⟩⟩
  have heq : ∀ s ∈ U, ∀ i, obs i (extendOpens h s) = extendOpens g s * Φ s i := by
    intro s hs i
    refine EqOn.of_subset_closure (s := U ∩ Subtype.val '' D) (t := U)
      (f := fun s => obs i (extendOpens h s)) (g := fun s => extendOpens g s * Φ s i)
      ?_ ?_ ?_ inter_subset_left hcl hs
    · rintro _ ⟨hsU, ⟨t, htD, rfl⟩⟩
      obtain ⟨t', ht'W₀, htt'⟩ := hsU.1
      obtain rfl := Subtype.val_injective htt'
      simp only [extendOpens_coe]
      rw [← hgh t' ⟨htD, ht'W₀⟩, map_smul, smul_eq_mul, hagree t' htD hsU.2 i]
    · exact ((hhd (obs i)).mono inter_subset_left).continuousOn
    · exact ((hgd.mono inter_subset_left).mul ((hΦ i).mono inter_subset_right)).continuousOn
  obtain ⟨W', hW'U, hW'o, hs₀W', v, hv, hvobs, -⟩ :=
    exists_weaklyHolomorphic_of_mul_eq_observation htaylor obs hsep hUo hs₀U
      (hgd.mono inter_subset_left) hdne (fun test => (hhd test).mono inter_subset_left)
      (fun i => (hΦ i).mono inter_subset_right) heq
  refine ⟨W', fun s hs => ?_, hW'o, hs₀W', v, hv, hvobs, fun t htD htW' => ?_⟩
  · obtain ⟨⟨t, -, rfl⟩, hsΩ⟩ := hW'U hs
    exact ⟨t.2, hsΩ⟩
  · rw [← sub_eq_zero]
    refine hsep _ fun i => ?_
    rw [map_sub, hvobs _ htW' i, hagree t htD (hW'U htW').2 i, sub_self]

/-- A continuous linear form of a meromorphic function on an open subset `W` of `ℂⁿ` gives
local scalar denominators at every point of `W` to any scalar function `Ψ` that agrees with it on
the domain of holomorphy, and `Ψ` is holomorphic on that domain. -/
theorem IsMeromorphicOn.hasLocalDenominators_of_eqOn {W : TopologicalSpace.Opens (Fin n → ℂ)}
    {f : W → V} {D' : Set W} (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D') (μ : V →L[ℂ] ℂ)
    {Ψ : (Fin n → ℂ) → ℂ} {D : Set (Fin n → ℂ)} (hD : ∀ t : W, t ∈ D' ↔ (t : Fin n → ℂ) ∈ D)
    (hΨ : ∀ t ∈ D', μ (f t) = Ψ t) :
    HasLocalDenominators Ψ D W ∧ DifferentiableOn ℂ Ψ ((W : Set (Fin n → ℂ)) ∩ D) := by
  obtain ⟨hDo, -, hfh, hloc⟩ := hf
  have hopen : ∀ {S : Set W}, IsOpen S → IsOpen (Subtype.val '' S) := fun hS =>
    W.isOpen.isOpenMap_subtype_val _ hS
  have himage : Subtype.val '' D' = (W : Set (Fin n → ℂ)) ∩ D := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.2, (hD t).1 ht⟩
    · rintro ⟨hsW, hsD⟩
      exact ⟨⟨s, hsW⟩, (hD _).2 hsD, rfl⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨W₀, hW₀o, hW₀c, htW₀, g, h, hg, ⟨s, hsW₀, hgs⟩, hh, heq⟩ := hloc ⟨t, ht⟩
    refine ⟨Subtype.val '' W₀, hopen hW₀o,
      hW₀c.isPreconnected.image _ continuous_subtype_val.continuousOn, ⟨_, htW₀, rfl⟩,
      extendOpens g, extendOpens fun s => μ (h s), differentiableOn_extendOpens hW₀o hg,
      ⟨s, ⟨s, hsW₀, rfl⟩, by rwa [extendOpens_coe]⟩,
      differentiableOn_extendOpens hW₀o (hh μ), ?_⟩
    rintro _ ⟨hbD, ⟨b, hbW₀, rfl⟩⟩
    have hb : b ∈ D' := (hD b).2 hbD
    rw [extendOpens_coe, extendOpens_coe, ← hΨ b hb, ← heq b ⟨hb, hbW₀⟩, map_smul, smul_eq_mul]
  · rw [← himage]
    refine (differentiableOn_extendOpens hDo (hfh μ)).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [extendOpens_coe, hΨ t ht]

/-- Gluing local scalar denominators and holomorphy given near every point of `ℂⁿ`. -/
theorem hasLocalDenominators_univ_of_forall_opens {Ψ : (Fin n → ℂ) → ℂ}
    {D : Set (Fin n → ℂ)} (hDo : IsOpen D)
    (hloc : ∀ s₀, ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
      HasLocalDenominators Ψ D W ∧ DifferentiableOn ℂ Ψ ((W : Set (Fin n → ℂ)) ∩ D)) :
    HasLocalDenominators Ψ D univ ∧ DifferentiableOn ℂ Ψ D := by
  refine ⟨fun t _ => ?_, fun s hs => ?_⟩
  · obtain ⟨W, htW, hW, -⟩ := hloc t
    exact hW t htW
  · obtain ⟨W, hsW, -, hd⟩ := hloc s
    exact ((hd s ⟨hsW, hs⟩).differentiableAt
      ((W.isOpen.inter hDo).mem_nhds ⟨hsW, hs⟩)).differentiableWithinAt

/-- Enlarging the domain of holomorphy of a meromorphic function `f` on an open subset `W` of
`ℂⁿ` with values in `V`: if a separating family of continuous linear forms carries `f`, on its
domain of holomorphy, to functions `Φ(·) i` holomorphic on an open dense set `Ω`, then some
meromorphic function with domain of holomorphy `W ∩ Ω` has the observations `Φ(·) i` on
`W ∩ Ω` and agrees with `f` where both are holomorphic. -/
theorem IsMeromorphicOn.exists_isMeromorphicOn_of_observations
    (htaylor : ∀ (U : Set ℂ) (f : ℂ → V), IsOpen U →
      (∀ ℓ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => ℓ (f t)) U) →
      ∀ (n : ℕ), ∀ z ∈ U, ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ, ℓ w = iteratedDeriv n (fun t => ℓ (f t)) z)
    {ι : Type*} (obs : ι → V →L[ℂ] ℂ) (hsep : ∀ w : V, (∀ i, obs i w = 0) → w = 0)
    {W : TopologicalSpace.Opens (Fin n → ℂ)} {f : W → V} {D : Set W}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D)
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hΩd : Dense Ω) {Φ : (Fin n → ℂ) → ι → ℂ}
    (hΦ : ∀ i, DifferentiableOn ℂ (fun s => Φ s i) Ω)
    (hagree : ∀ t ∈ D, (t : Fin n → ℂ) ∈ Ω → ∀ i, obs i (f t) = Φ t i) :
    ∃ f' : W → V, IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f' {t | (t : Fin n → ℂ) ∈ Ω} ∧
      (∀ t : W, (t : Fin n → ℂ) ∈ Ω → ∀ i, obs i (f' t) = Φ t i) ∧
      ∀ t ∈ D, (t : Fin n → ℂ) ∈ Ω → f' t = f t := by
  classical
  have huniq : ∀ w w' : V, (∀ i, obs i w = obs i w') → w = w' := fun w w' h =>
    sub_eq_zero.mp (hsep _ fun i => by rw [map_sub, h i, sub_self])
  have hloc (t : W) (ht : (t : Fin n → ℂ) ∈ Ω) :=
    IsMeromorphicOn.exists_weaklyHolomorphic_of_observations htaylor obs hsep hf hΩ hΦ hagree
      t.2 ht
  have hex (t : W) (ht : (t : Fin n → ℂ) ∈ Ω) : ∃ w : V, ∀ i, obs i w = Φ t i := by
    obtain ⟨W', -, -, htW', v, -, hv, -⟩ := hloc t ht
    exact ⟨v t, hv _ htW'⟩
  let f' : W → V := fun t => if ht : (t : Fin n → ℂ) ∈ Ω then (hex t ht).choose else f t
  have hf'obs (t : W) (ht : (t : Fin n → ℂ) ∈ Ω) (i : ι) : obs i (f' t) = Φ t i := by
    simp only [f', ht, ↓reduceDIte]
    exact (hex t ht).choose_spec i
  have hf'f (t : W) (htD : t ∈ D) (ht : (t : Fin n → ℂ) ∈ Ω) : f' t = f t :=
    huniq _ _ fun i => by rw [hf'obs t ht, hagree t htD ht]
  obtain ⟨hDo, hDd, -, hmer⟩ := hf
  have hUo : IsOpen {t : W | (t : Fin n → ℂ) ∈ Ω} := hΩ.preimage continuous_subtype_val
  have hUd : Dense {t : W | (t : Fin n → ℂ) ∈ Ω} := hΩd.preimage W.isOpen.isOpenMap_subtype_val
  have hhol : IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) f' {t | (t : Fin n → ℂ) ∈ Ω} := by
    intro μ t ht
    obtain ⟨W', hW'sub, hW'o, htW', v, hv, hvobs, -⟩ := hloc t ht
    have hd : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (fun s => μ (v s)) (t : Fin n → ℂ) :=
      mdifferentiableAt_iff_differentiableAt.mpr
        ((hv μ _ htW').differentiableAt (hW'o.mem_nhds htW'))
    have hd' : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ)
        ((fun s => μ (v s)) ∘ Subtype.val) t :=
      (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ t).mp hd
    refine (hd'.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [(hW'o.preimage continuous_subtype_val).mem_nhds htW'] with s hs
    simp only [Function.comp_apply]
    rw [huniq (f' s) (v s) fun i => by rw [hf'obs s (hW'sub hs).2, hvobs _ hs i]]
  refine ⟨f', ⟨hUo, hUd, hhol, fun s₀ => ?_⟩, hf'obs, hf'f⟩
  obtain ⟨W₀, hW₀o, hW₀c, hsW₀, g, h, hg, hg0, hh, hgh⟩ := hmer s₀
  refine ⟨W₀, hW₀o, hW₀c, hsW₀, g, h, hg, hg0, hh, fun s hs => ?_⟩
  have hcl : {t : W | (t : Fin n → ℂ) ∈ Ω} ∩ W₀ ⊆ closure (D ∩ ({t | (t : Fin n → ℂ) ∈ Ω} ∩ W₀)) :=
    fun t ht => (hUo.inter hW₀o).inter_closure ⟨ht, hDd t⟩ |> fun h => by rwa [inter_comm] at h
  refine huniq _ _ fun i => ?_
  have hcont₁ : ContinuousOn (fun t : W => g t * Φ t i) ({t | (t : Fin n → ℂ) ∈ Ω} ∩ W₀) :=
    (hg.continuousOn.mono inter_subset_right).mul
      ((hΦ i).continuousOn.comp continuous_subtype_val.continuousOn
        fun t ht => ht.1)
  have hcont₂ : ContinuousOn (fun t : W => obs i (h t)) ({t | (t : Fin n → ℂ) ∈ Ω} ∩ W₀) :=
    ((hh (obs i)).continuousOn).mono inter_subset_right
  have key := EqOn.of_subset_closure (s := D ∩ ({t | (t : Fin n → ℂ) ∈ Ω} ∩ W₀))
    (t := {t | (t : Fin n → ℂ) ∈ Ω} ∩ W₀) (f := fun t : W => g t * Φ t i)
    (g := fun t : W => obs i (h t)) (fun t ht => by
      simp only
      rw [← hgh t ⟨ht.1, ht.2.2⟩, map_smul, smul_eq_mul, hagree t ht.1 ht.2.1 i])
    hcont₁ hcont₂ inter_subset_right hcl hs
  simp only at key
  rw [map_smul, smul_eq_mul, hf'obs s hs.1, key]

end Opens

end Langlands.Analysis
