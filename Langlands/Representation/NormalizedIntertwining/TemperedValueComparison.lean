import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-!
# Comparing presentations of intertwining families

Values of the standard intertwining integral are unique, the compact-chart numerators of a
rational presentation are entire in the parameter, and an identity between presentations on a
nonempty open set of parameters extends to all parameters. Consequently, let `P` be a
presentation related to an unnormalized presentation by
`(a(t) · den₀(t)) • P.num t = (den(t) · b(t)) • P₀.num t` for regular functions `a`, `b`. If `P`
is regular at `s` and `b(s) ≠ 0`, then `P.num s ≠ 0` whenever an unnormalized operator has a
nonzero value at `s`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Topology Filter

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

/-! ### Entire families of vectors -/

section Entire

variable {ι : Type} [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A family of vectors `t ↦ g t`, `t ∈ ℂ^ι`, is entire if each linear functional of it is an
entire function of `t`. -/
def IsEntireFamily (g : (ι → ℂ) → W) : Prop :=
  ∀ ℓ : Module.Dual ℂ W, AnalyticOnNhd ℂ (fun t => ℓ (g t)) Set.univ

theorem IsEntireFamily.sub {g h : (ι → ℂ) → W} (hg : IsEntireFamily g)
    (hh : IsEntireFamily h) : IsEntireFamily (fun t => g t - h t) := fun ℓ => by
  simp only [map_sub]
  exact (hg ℓ).sub (hh ℓ)

theorem IsEntireFamily.smul {a : (ι → ℂ) → ℂ} {g : (ι → ℂ) → W}
    (ha : AnalyticOnNhd ℂ a Set.univ) (hg : IsEntireFamily g) :
    IsEntireFamily (fun t => a t • g t) := fun ℓ => by
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hg ℓ)

theorem isEntireFamily_sum_smul {n : ℕ} {a : Fin n → (ι → ℂ) → ℂ}
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) Set.univ) (v : Fin n → W) :
    IsEntireFamily (fun t => ∑ i, a i t • v i) := fun ℓ => by
  simp only [map_sum, map_smul, smul_eq_mul]
  have h := Finset.analyticOnNhd_sum (𝕜 := ℂ) Finset.univ fun i _ =>
    (ha i).mul (analyticOnNhd_const (v := ℓ (v i)))
  convert h using 1
  funext t
  simp only [Finset.sum_apply]

/-- **Identity theorem.** An entire family vanishing on a nonempty open set vanishes. -/
theorem IsEntireFamily.eq_zero {g : (ι → ℂ) → W} (hg : IsEntireFamily g)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) (h0 : ∀ t ∈ U, g t = 0)
    (t : ι → ℂ) : g t = 0 := by
  obtain ⟨t₀, ht₀⟩ := hne
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (g t)).mp fun ℓ => ?_
  have hev : (fun u => ℓ (g u)) =ᶠ[𝓝 t₀] 0 := by
    filter_upwards [hU.mem_nhds ht₀] with u hu
    rw [h0 u hu, map_zero, Pi.zero_apply]
  exact (hg ℓ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ t₀) hev (Set.mem_univ t)

end Entire

/-! ### Compact-chart numerators -/

section Chart

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {ι : Type} [Fintype ι]
  {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The compact-chart numerator of a rational presentation, applied to a fixed chart vector, is
entire in the parameter. -/
theorem isEntireFamily_chartNumerator (P : RationalFamily π π' θ θ') (φ : CompactChart T B π) :
    IsEntireFamily (fun t => P.chartNumerator (parameterPoint T t) φ) := by
  obtain ⟨n, b, v, hb⟩ := P.chartNumerator_polynomial φ
  have h : (fun t => P.chartNumerator (parameterPoint T t) φ) =
      fun t => ∑ i, regularEval T (b i) t • v i := by
    funext t
    exact hb ⟨parameterPoint T t, Set.mem_univ _⟩
  rw [h]
  exact isEntireFamily_sum_smul (fun i => analyticOnNhd_regularEval T (b i)) v

variable (T B) in
/-- An element of `I(π, s)` is determined by its restriction to `K = GL_N(O_F)`. -/
theorem eq_zero_of_compactRestriction_eq_zero {s : Fin B.length → ℂ} (f : induced T B π s)
    (h : compactRestriction f = 0) : f = 0 := by
  have hev : ∀ g, inducedEval f g = 0 := by
    intro g
    obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T B g
    have hfk : inducedEval f k = 0 := congrFun h ⟨k, hk⟩
    have he := inducedEval_parabolic_mul f ⟨q, hq⟩ k
    rw [hfk, map_zero] at he
    exact he
  exact Subtype.ext (Subtype.ext (funext hev))

end Chart

/-! ### Uniqueness of the integral and the comparison -/

section Comparison

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance vcFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance vcFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance vcFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance vcFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance vcFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance vcGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance vcGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, uV} F.canonicalTopologicalData B}

/-- The standard intertwining integral at `s` has at most one value. -/
theorem IsIntertwiningIntegral.unique [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    {s : Fin B.length → ℂ}
    {A A' : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (hA' : IsIntertwiningIntegral μ σ π s A') :
    A = A' := by
  let _ : MeasurableSpace (StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  let reindex := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  have hev : ∀ x, inducedEval (A f) x = inducedEval (A' f) x := fun x => by
    have h1 := (hA f ((weylRepresentative B σ)⁻¹ * x)).unique
      (StandardIntertwining.compactCofinal (B.isClosed_leviSubgroup F.Carrier))
      (embeddedInducing F.canonicalTopologicalData B π s).property
      (hA' f ((weylRepresentative B σ)⁻¹ * x))
    have h := reindex.symm.injective h1
    rw [mul_inv_cancel_left] at h
    exact h
  exact Subtype.ext (Subtype.ext (funext hev))

/-- The points `t` with `Re(t_i - t_j) > c` on the inversions of `σ` form a nonempty open set. -/
theorem isOpen_nonempty_gapRegion (c : ℝ) :
    IsOpen {t : Fin B.length → ℂ | ∀ ij ∈ permutationInversions B.length σ,
      c < (t ij.1 - t ij.2).re} ∧
    {t : Fin B.length → ℂ | ∀ ij ∈ permutationInversions B.length σ,
      c < (t ij.1 - t ij.2).re}.Nonempty := by
  refine ⟨?_, ?_⟩
  · simp only [Set.ofPred_forall]
    refine isOpen_biInter_finset fun ij _ => ?_
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply _).sub (continuous_apply _)))
  · set K := |c| + 1
    refine ⟨fun i => ((-(K * ((i : ℕ) : ℝ)) : ℝ) : ℂ), fun ij hij => ?_⟩
    have hlt : (ij.1 : ℕ) + 1 ≤ (ij.2 : ℕ) := (Finset.mem_filter.mp hij).2.1
    have h1 : ((ij.1 : ℕ) : ℝ) + 1 ≤ ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
    simp only [Complex.sub_re, Complex.ofReal_re]
    have hK : c < K := lt_of_le_of_lt (le_abs_self c) (lt_add_one _)
    have hK0 : 0 ≤ K := by positivity
    nlinarith

/-- **Comparison.** Let `P₀`, `P₁` be unnormalized presentations and `P` a presentation with
`(a(t) · den₀(t)) • P.num t = (den(t) · b(t)) • P₀.num t` for all `t`, for regular functions
`a`, `b`.
If `P` is regular at `s`, `b(s) ≠ 0` and the value `den₁(s)⁻¹ • P₁.num(s)` is nonzero, then the
numerator of `P` at `s` is nonzero. -/
theorem num_ne_zero_of_relation [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    {P P₀ P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (a b : RegularFunction F.canonicalTopologicalData (Fin B.length))
    (hrel : ∀ t, (regularEval F.canonicalTopologicalData a t * P₀.denAt t) • P.num t =
      (P.denAt t * regularEval F.canonicalTopologicalData b t) • P₀.num t)
    (h₀ : IsUnnormalizedPresentation μ σ π P₀) (h₁ : IsUnnormalizedPresentation μ σ π P₁)
    {s : Fin B.length → ℂ} (hP : P.IsRegularAt s)
    (hb : regularEval F.canonicalTopologicalData b s ≠ 0)
    (hne : P₁.value s ≠ 0) : P.num s ≠ 0 := by
  obtain ⟨c₀, hc₀⟩ := h₀
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨hRopen, hRne⟩ := isOpen_nonempty_gapRegion (B := B) (σ := σ) (max c₀ c₁)
  let ev := fun (r : RegularFunction F.canonicalTopologicalData (Fin B.length)) t =>
    regularEval F.canonicalTopologicalData r t
  -- On the common convergence region, `P` and `P₁` are related by the same scalars.
  have hkey : ∀ t, (∀ ij ∈ permutationInversions B.length σ, max c₀ c₁ < (t ij.1 - t ij.2).re) →
      (ev a t * P₁.denAt t) • P.num t = (P.denAt t * ev b t) • P₁.num t := by
    intro t ht
    obtain ⟨hr₀, hi₀⟩ := hc₀ t fun ij hij => lt_of_le_of_lt (le_max_left _ _) (ht ij hij)
    obtain ⟨hr₁, hi₁⟩ := hc₁ t fun ij hij => lt_of_le_of_lt (le_max_right _ _) (ht ij hij)
    have hV := IsIntertwiningIntegral.unique F hi₀ hi₁
    have e₀ : P₀.num t = P₀.denAt t • P₀.value t := by
      rw [RationalFamily.value, smul_smul, mul_inv_cancel₀ hr₀, one_smul]
    have e₁ : P₁.num t = P₁.denAt t • P₁.value t := by
      rw [RationalFamily.value, smul_smul, mul_inv_cancel₀ hr₁, one_smul]
    have h := hrel t
    rw [e₀, hV, smul_smul] at h
    have h' : P₀.denAt t • (ev a t • P.num t) =
        P₀.denAt t • ((P.denAt t * ev b t) • P₁.value t) := by
      rw [smul_smul, smul_smul, mul_comm (P₀.denAt t) (ev a t), h]
      congr 1
      ring
    have h'' := congrArg (fun X => (P₀.denAt t)⁻¹ • X) h'
    simp only [inv_smul_smul₀ hr₀] at h''
    rw [e₁, smul_smul, mul_comm (ev a t) (P₁.denAt t), ← smul_smul, h'', smul_smul]
    congr 1
    ring
  intro hzero
  apply hne
  have hnum : P₁.num s = 0 := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply eq_zero_of_compactRestriction_eq_zero F.canonicalTopologicalData (permutedShape B σ)
    let φ := compactRestriction f
    let g : (Fin B.length → ℂ) →
        CompactChart F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) :=
      fun t => (ev a t * P₁.denAt t) • P.chartNumerator (parameterPoint _ t) φ -
        (P.denAt t * ev b t) • P₁.chartNumerator (parameterPoint _ t) φ
    have hg : IsEntireFamily g :=
      (IsEntireFamily.smul ((analyticOnNhd_regularEval _ a).mul
        (analyticOnNhd_regularEval _ P₁.den)) (isEntireFamily_chartNumerator P φ)).sub
      (IsEntireFamily.smul ((analyticOnNhd_regularEval _ P.den).mul
        (analyticOnNhd_regularEval _ b)) (isEntireFamily_chartNumerator P₁ φ))
    have hgR : ∀ t ∈ {t : Fin B.length → ℂ | ∀ ij ∈ permutationInversions B.length σ,
        max c₀ c₁ < (t ij.1 - t ij.2).re}, g t = 0 := by
      intro t ht
      let f' : induced F.canonicalTopologicalData B π t := extendParameter f t
      have hφ : compactRestriction f' = φ := compactRestriction_extendParameter f t
      have e1 : P.chartNumerator (parameterPoint _ t) φ = compactRestriction (P.num t f') := by
        rw [P.chart t f', hφ]
      have e2 : P₁.chartNumerator (parameterPoint _ t) φ =
          compactRestriction (P₁.num t f') := by
        rw [P₁.chart t f', hφ]
      have hk := congrArg (fun X : InducedMap _ B π t (permutedBlocks σ π)
        (permutedParameter σ t) => compactRestriction (X f')) (hkey t ht)
      simp only [Representation.IntertwiningMap.smul_apply, map_smul] at hk
      change (ev a t * P₁.denAt t) • P.chartNumerator (parameterPoint _ t) φ -
        (P.denAt t * ev b t) • P₁.chartNumerator (parameterPoint _ t) φ = 0
      rw [e1, e2, hk, sub_self]
    have hgs := hg.eq_zero hRopen hRne hgR s
    change (ev a s * P₁.denAt s) • P.chartNumerator (parameterPoint _ s) φ -
      (P.denAt s * ev b s) • P₁.chartNumerator (parameterPoint _ s) φ = 0 at hgs
    have hz : P.num s f = 0 := by
      rw [hzero]
      rfl
    rw [← P.chart s f, ← P₁.chart s f, hz, map_zero, smul_zero, zero_sub, neg_eq_zero] at hgs
    exact (smul_eq_zero.mp hgs).resolve_left (mul_ne_zero hP hb)
  rw [RationalFamily.value, hnum, smul_zero]

end Comparison

end Langlands.NormalizedIntertwining.TemperedStrict
