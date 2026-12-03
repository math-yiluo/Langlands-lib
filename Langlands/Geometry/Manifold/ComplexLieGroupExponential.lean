import Langlands.Geometry.Manifold.OneParameterSubgroupExistence
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected

/-! # The exponential of a commutative complex Lie group -/

noncomputable section

open Function Filter Set
open scoped BigOperators ContDiff Manifold Topology

namespace Langlands.Geometry.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N]

/-- In the same charts, a complex analytic map is smooth over the real field. -/
theorem contMDiff_real_of_complex [CompleteSpace F] {f : M → N}
    (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  intro x
  have hx := h x
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff] at hx ⊢
  simp only [modelWithCornersSelf_coe, range_id, preimage_univ, inter_univ,
    contDiffWithinAt_univ] at hx ⊢
  exact ⟨hx.1, (hx.2.analyticAt.restrictScalars (𝕜 := ℝ)).contDiffAt⟩

variable [CompleteSpace E] {G : Type*} [CommGroup G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ, E) ω G]

/-- The underlying real Lie group uses the complex atlas and its restriction of scalars. -/
theorem realLieGroup_of_complex : LieGroup 𝓘(ℝ, E) ∞ G := by
  have hM : IsManifold 𝓘(ℝ, E) ∞ G := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    have hc := ((contDiffGroupoid ω 𝓘(ℂ, E)).compatible he he').1
    change ContDiffOn ℂ ω (𝓘(ℂ, E) ∘ e.symm ≫ₕ e' ∘ 𝓘(ℂ, E).symm)
      (𝓘(ℂ, E).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range 𝓘(ℂ, E)) at hc
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      preimage_id_eq, inter_univ, id_comp, comp_id] at hc ⊢
    intro x hx
    have ha := ((hc x hx).contDiffAt ((e.symm ≫ₕ e').open_source.mem_nhds hx)).analyticAt
    exact (ha.restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  refine { hM with contMDiff_mul := ?_, contMDiff_inv := contMDiff_real_of_complex ?_ }
  · intro x
    have hx := contMDiff_mul 𝓘(ℂ, E) ω x
    rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff] at hx ⊢
    simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id,
      univ_prod_univ, preimage_univ, inter_univ, contDiffWithinAt_univ] at hx ⊢
    exact ⟨hx.1, (hx.2.analyticAt.restrictScalars (𝕜 := ℝ)).contDiffAt⟩
  · exact LieGroup.contMDiff_inv (I := 𝓘(ℂ, E)) (n := ω)

/-- A complex-differentiable curve in a complex manifold is analytic. -/
private theorem contMDiff_complexCurve {γ : ℂ → G}
    (h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) γ) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω γ := by
  intro z
  let e := extChartAt 𝓘(ℂ, E) (γ z)
  rw [contMDiffAt_iff_target]
  refine ⟨(h z).continuousAt, ?_⟩
  have hu : γ ⁻¹' e.source ∈ 𝓝 z :=
    (h z).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have hd : DifferentiableOn ℂ (e ∘ γ) (γ ⁻¹' e.source) := by
    intro w hw
    have he : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (γ w) :=
      mdifferentiableAt_extChartAt (by simpa [e] using hw)
    exact (he.comp w (h w)).differentiableAt.differentiableWithinAt
  exact (hd.analyticAt hu).contDiffAt.contMDiffAt

/-- A complex one-parameter subgroup with any prescribed complex tangent vector. -/
theorem exists_complexOneParameterSubgroup (v : E) :
    ∃ γ : ℂ → G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω γ ∧
      (∀ s t, γ (s + t) = γ s * γ t) ∧
      HasDerivAt (chartAt E (1 : G) ∘ γ) v 0 := by
  have : LieGroup 𝓘(ℝ, E) ∞ G := realLieGroup_of_complex
  obtain ⟨α, hα, hαadd, hαd⟩ := exists_oneParameterSubgroup_hasDerivAt (G := G) v
  obtain ⟨β, hβ, hβadd, hβd⟩ :=
    exists_oneParameterSubgroup_hasDerivAt (G := G) (Complex.I • v)
  have hα0 : α 0 = 1 := by simpa using hαadd 0 0
  have hβ0 : β 0 = 1 := by simpa using hβadd 0 0
  let g : ℝ × ℝ → G := fun p => α p.1 * β p.2
  let φ := chartAt E (1 : G)
  let ψ := φ ∘ g
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ g :=
    (hα.comp contDiff_fst.contMDiff).mul (hβ.comp contDiff_snd.contMDiff)
  have hg0 : g 0 = 1 := by simp [g, hα0, hβ0]
  have hψ : ContDiffAt ℝ ∞ ψ 0 := by
    have h := (contMDiffAt_iff_target.mp (hg 0)).2.contDiffAt
    rw [hg0] at h
    exact h
  let L := fderiv ℝ ψ 0
  have hL : HasFDerivAt ψ L 0 := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hL₁ : L (1, 0) = v := by
    let l : ℝ → ℝ × ℝ := fun t => (t, 0)
    have hl : HasDerivAt l (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hL' : HasFDerivAt ψ L (l 0) := hL
    exact (by simpa [ψ, g, l, hβ0, Function.comp_def] using hL'.comp_hasDerivAt 0 hl :
      HasDerivAt (φ ∘ α) (L (1, 0)) 0).unique hαd
  have hL₂ : L (0, 1) = Complex.I • v := by
    let l : ℝ → ℝ × ℝ := fun t => (0, t)
    have hl : HasDerivAt l (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hL' : HasFDerivAt ψ L (l 0) := hL
    exact (by simpa [ψ, g, l, hα0, Function.comp_def] using hL'.comp_hasDerivAt 0 hl :
      HasDerivAt (φ ∘ β) (L (0, 1)) 0).unique hβd
  let j := Complex.reCLM.prod Complex.imCLM
  let γ : ℂ → G := g ∘ j
  have hγ0 : γ 0 = 1 := by rw [show γ 0 = g 0 from congrArg g (map_zero j), hg0]
  have hγadd (s t : ℂ) : γ (s + t) = γ s * γ t := by
    simp only [γ, Function.comp_apply, map_add, j, ContinuousLinearMap.prod_apply, g,
      Prod.fst_add, Prod.snd_add, Complex.reCLM_apply, Complex.imCLM_apply, hαadd, hβadd]
    ac_rfl
  have hj : (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ = L.comp j := by
    rw [Complex.restrictScalars_toSpanSingleton']
    ext z
    have hpair : j z = z.re • ((1 : ℝ), 0) + z.im • ((0 : ℝ), 1) := by
      ext <;> simp [j]
    rw [ContinuousLinearMap.comp_apply, hpair, map_add, map_smul, map_smul, hL₁, hL₂]
    simp [smul_comm z.im Complex.I v]
  have hφγ : HasFDerivAt (φ ∘ γ) (ContinuousLinearMap.toSpanSingleton ℂ v) 0 := by
    have hL' : HasFDerivAt ψ L (j 0) := by simpa only [map_zero] using hL
    exact hasFDerivAt_of_restrictScalars ℝ (hL'.comp 0 j.hasFDerivAt) hj
  refine ⟨γ, ?_, hγadd, by simpa [φ] using hφγ.hasDerivAt⟩
  apply contMDiff_complexCurve
  have hγc : Continuous γ := hg.continuous.comp j.continuous
  have hm0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) γ 0 := by
    rw [mdifferentiableAt_iff_target]
    refine ⟨hγc.continuousAt, ?_⟩
    rw [hγ0]
    exact hφγ.differentiableAt.mdifferentiableAt
  intro z
  have hshift : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => w - z) z :=
    (differentiableAt_id.sub_const z).mdifferentiableAt
  have h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (fun a => γ z * a) (γ (z - z)) :=
    (contMDiffAt_mul_left (n := ω)).mdifferentiableAt (by simp)
  have hz : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun w => γ (w - z)) z :=
    MDifferentiableAt.comp (f := fun w : ℂ => w - z) z (by simpa using hm0) hshift
  refine (h.comp z hz).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  exact (congrArg γ (show w = z + (w - z) by abel)).trans (hγadd z (w - z))

section FiniteDimensional

variable {d : ℕ} {H : Type*} [CommGroup H] [TopologicalSpace H]
  [ChartedSpace (Fin d → ℂ) H] [LieGroup 𝓘(ℂ, Fin d → ℂ) ω H]

/-- In the identity chart of a finite-dimensional commutative complex Lie group, the
exponential has derivative the identity and agrees locally with a homeomorphism. -/
theorem exists_complexLieGroupExponential :
    ∃ (f : Multiplicative (Fin d → ℂ) →* H),
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (f ∘ Multiplicative.ofAdd) ∧
      HasFDerivAt (chartAt (Fin d → ℂ) (1 : H) ∘ f ∘ Multiplicative.ofAdd)
        (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 ∧
      ∃ e : OpenPartialHomeomorph (Fin d → ℂ) H,
        0 ∈ e.source ∧ (f ∘ Multiplicative.ofAdd) =ᶠ[𝓝 0] e := by
  classical
  choose γ hγ hγadd hγd using
    fun i : Fin d =>
      exists_complexOneParameterSubgroup (G := H) (Pi.single (M := fun _ => ℂ) i 1)
  have hγ0 (i : Fin d) : γ i 0 = 1 := by simpa using hγadd i 0 0
  let Φ : (Fin d → ℂ) → H := fun x => ∏ i, γ i (x i)
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hγ0]
  let f : Multiplicative (Fin d → ℂ) →* H :=
    { toFun := Φ ∘ Multiplicative.toAdd
      map_one' := hΦ0
      map_mul' := fun x y => by
        change (∏ i, γ i (x.toAdd i + y.toAdd i)) =
          (∏ i, γ i (x.toAdd i)) * ∏ i, γ i (y.toAdd i)
        simp only [hγadd, Finset.prod_mul_distrib] }
  have hΦ : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω Φ :=
    contMDiff_finsetProd fun i _ =>
      (hγ i).comp (contDiff_apply ℂ (fun _ : Fin d => ℂ) i).contMDiff
  have hsingle (i : Fin d) (z : ℂ) : Φ (Pi.single i z) = γ i z := by
    dsimp only [Φ]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj, hγ0]
  let φ := chartAt (Fin d → ℂ) (1 : H)
  let ψ := φ ∘ Φ
  have hψ : ContDiffAt ℂ ω ψ 0 := by
    have h := (contMDiffAt_iff_target.mp (hΦ 0)).2.contDiffAt
    rw [hΦ0] at h
    exact h
  have hs : HasStrictFDerivAt ψ (fderiv ℂ ψ 0) 0 := hψ.hasStrictFDerivAt (by simp)
  have hL (i : Fin d) : fderiv ℂ ψ 0 (Pi.single i 1) = Pi.single i 1 := by
    have hd : HasFDerivAt ψ (fderiv ℂ ψ 0) (Pi.single (M := fun _ : Fin d => ℂ) i 0) := by
      simpa using hs.hasFDerivAt
    have hc := hd.comp_hasDerivAt 0 (hasDerivAt_single i (0 : ℂ))
    have heq : ψ ∘ Pi.single (M := fun _ : Fin d => ℂ) i = φ ∘ γ i := by
      funext z
      simp [ψ, hsingle]
    rw [heq] at hc
    exact hc.unique (hγd i)
  have hId : fderiv ℂ ψ 0 = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    ext x : 1
    let L := fderiv ℂ ψ 0
    change L x = x
    calc
      L x = L (∑ i, Pi.single i (x i)) := congrArg L (Finset.univ_sum_single x).symm
      _ = ∑ i, L (Pi.single i (x i)) := map_sum L _ _
      _ = ∑ i, Pi.single i (x i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hsmul : Pi.single i (x i) = x i • Pi.single i (1 : ℂ) := by
          ext j
          by_cases hj : j = i
          · subst j
            simp
          · simp [Pi.single_eq_of_ne hj]
        rw [hsmul, map_smul, hL i]
      _ = x := Finset.univ_sum_single x
  rw [hId] at hs
  have hs' : HasStrictFDerivAt ψ
      (ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) 0 := hs
  let e := hs'.toOpenPartialHomeomorph ψ
  let e' := e.trans φ.symm
  have hu : Φ ⁻¹' φ.source ∈ 𝓝 (0 : Fin d → ℂ) :=
    hΦ.continuous.continuousAt.preimage_mem_nhds
      (hΦ0.symm ▸ φ.open_source.mem_nhds (ChartedSpace.mem_chart_source _))
  have he' : (0 : Fin d → ℂ) ∈ e'.source := by
    refine ⟨hs'.mem_toOpenPartialHomeomorph_source, ?_⟩
    exact φ.map_source (mem_of_mem_nhds hu : (0 : Fin d → ℂ) ∈ Φ ⁻¹' φ.source)
  refine ⟨f, hΦ, hs.hasFDerivAt, e', he', ?_⟩
  filter_upwards [hu] with x hx
  exact (φ.left_inv hx).symm

end FiniteDimensional

omit [CompleteSpace E] in
/-- A homomorphism from a complex vector group to a commutative complex Lie group
that is differentiable at zero is determined by its derivative there. -/
theorem complexLieGroupHom_ext {f g : Multiplicative F →* G} {L : F →L[ℂ] E}
    (hf : HasMFDerivAt 𝓘(ℂ, F) 𝓘(ℂ, E) (f ∘ Multiplicative.ofAdd) 0 L)
    (hg : HasMFDerivAt 𝓘(ℂ, F) 𝓘(ℂ, E) (g ∘ Multiplicative.ofAdd) 0 L) :
    f = g := by
  let I := 𝓘(ℂ, E)
  let J := 𝓘(ℂ, F)
  let p : F → G × G := fun x => (f (Multiplicative.ofAdd x), g (Multiplicative.ofAdd x))
  let p' : F → G × G := fun x => (f (Multiplicative.ofAdd x), f (Multiplicative.ofAdd x))
  let δ : G × G → G := fun a => a.1 / a.2
  let q : F → G := (f / g) ∘ Multiplicative.ofAdd
  have hp0 : p 0 = (1, 1) := by simp [p]
  have hp'0 : p' 0 = (1, 1) := by simp [p']
  have hδ : MDifferentiableAt (I.prod I) I δ (1, 1) := by
    have h : ContMDiff (I.prod I) I ω δ := contMDiff_fst.div contMDiff_snd
    exact (h _).mdifferentiableAt (by simp)
  let D := mfderiv (I.prod I) I δ (1, 1)
  have hD (a : G × G) (ha : a = (1, 1)) : HasMFDerivAt (I.prod I) I δ a D := by
    subst a
    exact hδ.hasMFDerivAt
  have hq : HasMFDerivAt J I q 0 (D.comp (L.prod L)) :=
    (hD (p 0) hp0).comp 0 (hf.prodMk hg)
  have hconst : HasMFDerivAt J I (fun _ : F => (1 : G)) 0 (D.comp (L.prod L)) := by
    exact ((hD (p' 0) hp'0).comp 0 (hf.prodMk hf)).congr_of_eventuallyEq_abuse
      (Eventually.of_forall fun x => (div_self' (f (Multiplicative.ofAdd x))).symm)
  have hzero : D.comp (L.prod L) = 0 :=
    hconst.mfderiv.symm.trans (hasMFDerivAt_const (I := J) (I' := I) (1 : G) (0 : F)).mfderiv
  have hq0 : HasMFDerivAt J I q 0 0 := hq.congr_mfderiv hzero
  have hq1 : q 0 = 1 := by simp [q]
  have hq_at (x : F) : HasMFDerivAt J I q x 0 := by
    let s : F → F := fun y => y - x
    have hs : HasMFDerivAt J J s x (ContinuousLinearMap.id ℂ F) :=
      ((hasFDerivAt_id x).sub_const x).hasMFDerivAt
    have hq_at_zero (y : F) (hy : y = 0) : HasMFDerivAt J I q y 0 := by
      subst y
      exact hq0
    have hqs := hq_at_zero (s x) (sub_self x)
    have hm : MDifferentiableAt I I (fun a : G => q x * a) (q (s x)) :=
      (contMDiffAt_mul_left (n := ω)).mdifferentiableAt (by simp)
    have heq : (fun a : G => q x * a) ∘ (q ∘ s) = q := by
      funext y
      calc
        q x * q (s y) = q (x + s y) := (map_mul (f / g) _ _).symm
        _ = q y := by rw [show x + s y = y by dsimp [s]; abel]
    have hs' : HasMFDerivAt J I (q ∘ s) x 0 :=
      (hqs.comp x hs).congr_mfderiv (ContinuousLinearMap.zero_comp _)
    have hh := (hm.hasMFDerivAt.comp x hs').congr_mfderiv (ContinuousLinearMap.comp_zero _)
    exact hh.congr_of_eventuallyEq_abuse (Eventually.of_forall (congrFun heq.symm))
  let φ := chartAt E (1 : G)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hq0.1.preimage_mem_nhds (hq1.symm ▸ φ.open_source.mem_nhds (ChartedSpace.mem_chart_source _)))
  have hd (x : F) (hx : x ∈ Metric.ball (0 : F) r) :
      HasFDerivAt (φ ∘ q) (0 : F →L[ℂ] E) x := by
    have hc : MDifferentiableAt I 𝓘(ℂ, E) φ (q x) := mdifferentiableAt_extChartAt (hball hx)
    exact ((hc.hasMFDerivAt.comp x (hq_at x)).congr_mfderiv
      (ContinuousLinearMap.comp_zero _)).hasFDerivAt
  have hloc (x) (hx : x ∈ Metric.ball (0 : F) r) : q x = 1 := by
    have h0 : (0 : F) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
    have heq := (convex_ball (0 : F) r).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ((hd y hy).hasFDerivWithinAt).fderivWithin (Metric.isOpen_ball.uniqueDiffOn y hy))
      hx h0
    exact (φ.injOn (hball hx) (hball h0) heq).trans hq1
  let K := (f / g).toAdditiveRight.ker
  have hK : (K : Set F) ∈ 𝓝 0 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hloc
  have ho : IsOpen (K : Set F) := K.isOpen_of_mem_nhds hK
  have hu : (K : Set F) = univ :=
    IsClopen.eq_univ ⟨K.isClosed_of_isOpen ho, ho⟩ ⟨0, K.zero_mem⟩
  apply MonoidHom.ext
  intro x
  have hx : Multiplicative.toAdd x ∈ K := by
    change Multiplicative.toAdd x ∈ (K : Set F)
    rw [hu]
    trivial
  exact div_eq_one.mp hx

end Langlands.Geometry.Manifold
