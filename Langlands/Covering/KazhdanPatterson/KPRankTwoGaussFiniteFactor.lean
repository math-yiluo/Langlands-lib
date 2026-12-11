import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussNormTwist
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussAbsoluteExponent
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal

/-! # The finite Hecke factor of the rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Global Langlands.Global.CompletionPadic
open scoped NumberField NNReal

namespace Langlands.KazhdanPatterson

open LocalFactor.PadicAbelian (lFactor uniformizerUnit)

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

private theorem eqOn_of_meromorphicNFOn {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsPreconnected U) (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    {a : ℂ} (ha : a ∈ U) (heq : f =ᶠ[𝓝 a] g) : Set.EqOn f g U := by
  have hd : MeromorphicOn (fun z => f z - g z) U :=
    fun _ hz => (hf hz).meromorphicAt.sub (hg hz).meromorphicAt
  have ht : meromorphicOrderAt (fun z => f z - g z) a = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact (heq.filter_mono nhdsWithin_le_nhds).mono fun _ hz => sub_eq_zero.mpr hz
  intro z hz
  have he : f =ᶠ[𝓝[≠] z] g :=
    (meromorphicOrderAt_eq_top_iff.mp
      (hd.meromorphicOrderAt_eq_top_of_isPreconnected hU ha hz ht)).mono
      fun _ hz' => sub_eq_zero.mp hz'
  exact (((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz)).mp he).eq_of_nhds

private def rawFiniteHeckeFactor (χ : HeckeCharacter K) : ℂ → ℂ :=
  (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose ∅

private theorem rawFiniteHeckeFactor_meromorphic (χ : HeckeCharacter K) :
    Meromorphic (rawFiniteHeckeFactor χ) :=
  (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose_spec.1 ∅

private theorem eventually_hasProd_rawFiniteHeckeFactor (χ : HeckeCharacter K) :
    ∃ b : ℝ, ∀ z : ℂ, b < z.re →
      HasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) z)
        (rawFiniteHeckeFactor χ z) := by
  refine ⟨(exists_meromorphic_partialHeckeEulerProduct χ).choose, fun z hz => ?_⟩
  have hp := ((exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose_spec.2 ∅ z hz).1
  let l (v : FinitePlace K) := lFactor (topologicalData v) (χ.finiteComponent v) z
  have hl := (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ (∅ : Finset (FinitePlace K))})
    (f := l)).mp hp
  have hs : {v | v ∉ (∅ : Finset (FinitePlace K))} = univ := by
    ext v
    simp
  rw [hs, Set.mulIndicator_univ] at hl
  exact hl

theorem kpGaussFiniteHeckeLFunction_meromorphicNFOn (χ : HeckeCharacter K) :
    MeromorphicNFOn (kpGaussFiniteHeckeLFunction χ) univ :=
  meromorphicNFOn_toMeromorphicNFOn _ _

private theorem eq_of_rawFiniteHeckeFactor_eventuallyEq (χ : HeckeCharacter K)
    {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicNFAt f z)
    (heq : rawFiniteHeckeFactor χ =ᶠ[𝓝[≠] z] f) :
    kpGaussFiniteHeckeLFunction χ z = f z := by
  have hraw : MeromorphicOn (rawFiniteHeckeFactor χ) univ :=
    fun x _ => rawFiniteHeckeFactor_meromorphic χ x
  have hnorm := hraw.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hnf := kpGaussFiniteHeckeLFunction_meromorphicNFOn χ (mem_univ z)
  exact ((hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hf).mp
    (hnorm.trans heq)).eq_of_nhds

/-- A norm-power twist translates the spectral variable of the finite `L`-function. -/
theorem kpGaussFiniteHeckeLFunction_mul_normPower (χ : HeckeCharacter K) (z t : ℂ) :
    kpGaussFiniteHeckeLFunction (χ * HeckeCharacter.normPower K t) z =
      kpGaussFiniteHeckeLFunction χ (z + t) := by
  let ψ := χ * HeckeCharacter.normPower K t
  obtain ⟨b, hb⟩ := eventually_hasProd_rawFiniteHeckeFactor χ
  obtain ⟨b', hb'⟩ := eventually_hasProd_rawFiniteHeckeFactor ψ
  let B := max (b - t.re) b'
  have hB (x : ℂ) (hx : B < x.re) :
      rawFiniteHeckeFactor ψ x = rawFiniteHeckeFactor χ (x + t) := by
    have h₁ := lt_of_le_of_lt (le_max_left (b - t.re) b') hx
    have h₂ := lt_of_le_of_lt (le_max_right (b - t.re) b') hx
    have h₃ : b < (x + t).re := by rw [Complex.add_re]; linarith
    exact (hb' x h₂).unique (by simpa only [ψ, finiteTateFactor_mul_normPower] using hb (x + t) h₃)
  have hshift : MeromorphicNFOn (fun x : ℂ => kpGaussFiniteHeckeLFunction χ (x + t)) univ :=
    fun {x} _ => (kpGaussFiniteHeckeLFunction_meromorphicNFOn χ (mem_univ (x + t))).comp_analyticAt
      (g := fun y => y + t) (x := x)
      (analyticAt_id.add analyticAt_const : AnalyticAt ℂ (fun y : ℂ => y + t) x)
  have hwell : IsOpen {x : ℂ | B < x.re} := isOpen_lt continuous_const Complex.continuous_re
  have he (x : ℂ) (hx : B < x.re) :
      kpGaussFiniteHeckeLFunction ψ x = kpGaussFiniteHeckeLFunction χ (x + t) := by
    apply eq_of_rawFiniteHeckeFactor_eventuallyEq ψ (f := fun y => kpGaussFiniteHeckeLFunction χ (y + t))
      (hshift (mem_univ x))
    have hraw : MeromorphicOn (rawFiniteHeckeFactor χ) univ :=
      fun y _ => rawFiniteHeckeFactor_meromorphic χ y
    have htend : Tendsto (fun y : ℂ => y + t) (𝓝[≠] x) (𝓝[≠] (x + t)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact fun h => hy (add_right_cancel h)
    have hcompare := ((hraw.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ (x + t))).comp_tendsto htend).symm
    filter_upwards [nhdsWithin_le_nhds (hwell.mem_nhds hx), hcompare] with y hy hcmp
    exact (hB y hy).trans hcmp
  let a : ℂ := ((B + 1 : ℝ) : ℂ)
  have ha : a ∈ {x : ℂ | B < x.re} := by simp [a]
  have hevent : kpGaussFiniteHeckeLFunction ψ =ᶠ[𝓝 a] fun x => kpGaussFiniteHeckeLFunction χ (x + t) := by
    filter_upwards [hwell.mem_nhds ha] with x hx using he x hx
  exact eqOn_of_meromorphicNFOn isPreconnected_univ (kpGaussFiniteHeckeLFunction_meromorphicNFOn ψ)
    hshift (mem_univ a) hevent (mem_univ z)

/-- On its absolute-convergence half-plane, the finite `L`-function equals
the inverse of the holomorphic reciprocal Euler product. -/
theorem kpGaussFiniteHeckeLFunction_eq_inverseEulerProduct (χ : HeckeCharacter K) {β : ℝ}
    (hβ : ∀ v : FinitePlace K, ‖(χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-β)) {z : ℂ} (hz : 1 < β + z.re) :
    kpGaussFiniteHeckeLFunction χ z = (HeckeEulerProduct.inverseEulerProduct χ z)⁻¹ := by
  let U := {x : ℂ | 1 - β < x.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 - β)).isPreconnected
  have hmem {x : ℂ} (hx : x ∈ U) : 1 < β + x.re := by
    change 1 - β < x.re at hx
    linarith
  let f : ℂ → ℂ := fun x => (HeckeEulerProduct.inverseEulerProduct χ x)⁻¹
  have hf (x : ℂ) (hx : x ∈ U) : AnalyticAt ℂ f x :=
    (((HeckeEulerProduct.differentiableOn_inverseEulerProduct hβ).mono
      (fun y hy => hmem (x := y) hy)).analyticAt (hU.mem_nhds hx)).inv
      (HeckeEulerProduct.inverseEulerProduct_ne_zero hβ (hmem hx))
  obtain ⟨b, hb⟩ := eventually_hasProd_rawFiniteHeckeFactor χ
  have hB : IsOpen (U ∩ {x : ℂ | b < x.re}) :=
    hU.inter (isOpen_lt continuous_const Complex.continuous_re)
  have he (x : ℂ) (hx : x ∈ U ∩ {x : ℂ | b < x.re}) :
      kpGaussFiniteHeckeLFunction χ x = f x := by
    apply eq_of_rawFiniteHeckeFactor_eventuallyEq χ (hf x hx.1).meromorphicNFAt
    filter_upwards [nhdsWithin_le_nhds (hB.mem_nhds hx)] with y hy
    exact (hb y hy.2).unique (HeckeEulerProduct.hasProd_lFactor hβ (hmem hy.1))
  let a : ℂ := ((max b (1 - β) + 1 : ℝ) : ℂ)
  have ha : a ∈ U ∩ {x : ℂ | b < x.re} := by
    constructor
    · change 1 - β < a.re
      simp only [a, Complex.ofReal_re]
      linarith [le_max_right b (1 - β)]
    · change b < a.re
      simp only [a, Complex.ofReal_re]
      linarith [le_max_left b (1 - β)]
  have hevent : kpGaussFiniteHeckeLFunction χ =ᶠ[𝓝 a] f := by
    filter_upwards [hB.mem_nhds ha] with x hx using he x hx
  have hzU : z ∈ U := by
    change 1 - β < z.re
    linarith
  exact eqOn_of_meromorphicNFOn hUc (fun {x} _ => kpGaussFiniteHeckeLFunction_meromorphicNFOn χ
    (mem_univ x)) (fun {x} hx => (hf x hx).meromorphicNFAt) ha.1 hevent hzU

/-- The Hecke extension on the norm line, with its pullback property. -/
def KPGaussSeriesCharacter.twistedHeckeExtension (φ : KPGaussSeriesCharacter K S n)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (s : ℂ) :
    {η : HeckeCharacter K // (φ.normTwist s).IsHeckeExtension η} :=
  ⟨χ.val * HeckeCharacter.normPower K (-(n : ℂ) * s), χ.property.normTwist s⟩

variable [NeZero n]

/-- On the half-plane above absolute exponent one, the finite factor on the
Gauss norm line is holomorphic and nonzero. -/
theorem kpGaussFiniteHeckeLFunction_on_normLine {φ : KPGaussSeriesCharacter K S n} {σ : ℝ}
    (hφ : φ.HasAbsoluteExponent σ) {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ)
    {s : ℂ} (hs : 1 < σ + s.re) :
    AnalyticAt ℂ (fun z : ℂ => kpGaussFiniteHeckeLFunction χ⁻¹ (1 - (n : ℂ) + (n : ℂ) * z)) s ∧
      kpGaussFiniteHeckeLFunction χ⁻¹ (1 - (n : ℂ) + (n : ℂ) * s) ≠ 0 := by
  obtain ⟨t, ht⟩ := KPRankTwoGaussHecke.exists_norm_eq_ideleClass_rpow χ
  have he := KPRankTwoGaussHecke.hasAbsoluteExponent_unique φ hφ
    (KPRankTwoGaussHecke.hasAbsoluteExponent_of_isHeckeExtension φ hχ t ht)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht' : t = -(n : ℝ) * σ := by
    have h := div_mul_cancel₀ t hn.ne'
    rw [show t / n = -σ by linarith] at h
    rw [← h]
    ring
  have hβ (v : FinitePlace K) :
      ‖(χ⁻¹.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ)‖ =
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-((n : ℝ) * σ)) := by
    let a := uniformizerUnit (topologicalData v)
    rw [HeckeCharacter.finiteComponent_inv]
    change ‖(((χ.finiteComponent v a)⁻¹ : ℂˣ) : ℂ)‖ = _
    dsimp only [a]
    rw [Units.val_inv_eq_inv_val, norm_inv, KPRankTwoGaussHecke.norm_finiteComponent_eq_rpow χ t ht,
      HeckeEulerProduct.norm_uniformizerUnit, Real.inv_rpow (by positivity), inv_inv, ht', neg_mul]
  let g : ℂ → ℂ := fun z => 1 - (n : ℂ) + (n : ℂ) * z
  let V := {z : ℂ | 1 < (n : ℝ) * σ + z.re}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
  have hmem : g s ∈ V := by
    change 1 < (n : ℝ) * σ + (1 - (n : ℂ) + (n : ℂ) * s).re
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re, Complex.mul_re,
      Complex.natCast_im, zero_mul, sub_zero]
    nlinarith [mul_pos hn (sub_pos.mpr hs)]
  have hEuler := HeckeEulerProduct.inverseEulerProduct_ne_zero hβ hmem
  have hF : AnalyticAt ℂ (kpGaussFiniteHeckeLFunction χ⁻¹) (g s) := by
    refine (((HeckeEulerProduct.differentiableOn_inverseEulerProduct hβ).analyticAt
      (hV.mem_nhds hmem)).inv hEuler).congr ?_
    filter_upwards [hV.mem_nhds hmem] with z hz
    exact (kpGaussFiniteHeckeLFunction_eq_inverseEulerProduct χ⁻¹ hβ hz).symm
  exact ⟨hF.comp (show AnalyticAt ℂ g s by unfold g; fun_prop),
    (kpGaussFiniteHeckeLFunction_eq_inverseEulerProduct χ⁻¹ hβ hmem).symm ▸ inv_ne_zero hEuler⟩

/-- Substituting the norm-twisted character and Hecke extension into the normalized
Gauss sum series gives the expression on the norm line. -/
theorem kpGaussDirichletSeriesNormTwist_eq (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (s : ℂ) :
    kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ s =
      kpGaussDirichletSeries hζ ε ψ X (φ.normTwist s) T (φ.twistedHeckeExtension χ s) := by
  have hχinv : (φ.twistedHeckeExtension χ s).val⁻¹ =
      χ.val⁻¹ * HeckeCharacter.normPower K ((n : ℂ) * s) := by
    change (χ.val * HeckeCharacter.normPower K (-(n : ℂ) * s))⁻¹ = _
    apply inv_eq_of_mul_eq_one_right
    let t : ℂ := (n : ℂ) * s
    rw [neg_mul]
    have ht : HeckeCharacter.normPower K (-t) * HeckeCharacter.normPower K t = 1 := by
      rw [← HeckeCharacter.normPower_add, neg_add_cancel, HeckeCharacter.normPower_zero]
    apply ContinuousMonoidHom.ext
    intro a
    change (χ.val a * HeckeCharacter.normPower K (-t) a) *
      ((χ.val a)⁻¹ * HeckeCharacter.normPower K t a) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]
    exact DFunLike.congr_fun ht a
  simp only [kpGaussDirichletSeriesNormTwist, kpGaussDirichletSeries,
    kpGaussDirichletTerm_normTwist, hχinv, kpGaussFiniteHeckeLFunction_mul_normPower]

end Langlands.KazhdanPatterson
