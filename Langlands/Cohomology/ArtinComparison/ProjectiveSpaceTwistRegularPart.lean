import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceChartPolynomialCoordinates
import Langlands.Cohomology.ArtinComparison.ComplexAffineOpenRegularPart

/-! # Regular parts of holomorphic sections of `𝒪(D)` on `ℙⁿ_Y` in one ratio -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Topology
open TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology Langlands.ComplexAnalysis.RegularPart

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n D : ℕ} {Y : Over (Spec (.of ℂ))}

/-- A point of the chart of `X i` lies in the chart of `X k` only if its `k`-th homogeneous
coordinate is nonzero. -/
theorem ne_zero_of_chartPoint_mem (i k : Fin (n + 1)) {y : complexPoints Y}
    {w : Fin (n + 1) → ℂ} (hw : w i ≠ 0) (hk : chartPoint Y i y w hw ∈ chartOpenAn n Y k) :
    w k ≠ 0 := by
  intro h0
  have htr := coordFun_transition i k (monomialOn n 1 Y (diagExponent n 1 i) ⊤)
    (P := chartPoint Y i y w hw) trivial (chartPoint_mem Y i y w hw) hk
  have h1 := coordFun_monomialOn_chartPoint (W := ⊤) (y := y) i (diagExponent n 1 i) hw trivial
  have h2 := coordFun_monomialOn_chartPoint (W := ⊤) (y := y) i (diagExponent n 1 k) hw trivial
  rw [Finset.prod_eq_single i (fun l _ hl ↦ by simp [diagExponent, hl]) (by simp)] at h1
  rw [Finset.prod_eq_single k (fun l _ hl ↦ by simp [diagExponent, hl]) (by simp)] at h2
  have hd : ∀ l, (diagExponent n 1 l).1 l = 1 := fun l => by simp [diagExponent]
  simp only [hd, pow_one] at h1 h2
  rw [h0] at h2
  have e2 : coordFun i (monomialOn n 1 Y (diagExponent n 1 k) ⊤) (chartPoint Y i y w hw) = 0 := by
    simpa [hw] using h2
  have e1 : coordFun i (monomialOn n 1 Y (diagExponent n 1 i) ⊤) (chartPoint Y i y w hw) = 1 := by
    simpa [hw] using h1
  rw [e1, e2, mul_zero] at htr
  exact one_ne_zero htr

variable (Y) in
/-- The ratios `X (i.succAbove j) / X i` at a complex point, the affine coordinates of the chart
of `X i`. They are values of sections over the chart of `X i` (`complexLocalValue`), so outside
that chart they are `0` by convention; the lemmas below assume the point in the chart where this
matters. -/
def chartRatio (i : Fin (n + 1)) (x : complexPoints (complexProjectiveSpace n Y)) : Fin n → ℂ :=
  fun j => complexLocalValue _ (chartOpenOver Y i) (ratioSection Y i (i.succAbove j)) x

variable (Y) in
/-- For `x` in the chart of `X i`: the point over the same point of `Y` as `x` whose ratios in
the chart of `X i` are those of `x`, except that the `j`-th one is replaced by `ζ`. (For `x`
outside the chart, the definition uses the zero-extended values of `chartRatio`.) -/
def ratioSubst (i : Fin (n + 1)) (j : Fin n) (x : complexPoints (complexProjectiveSpace n Y))
    (ζ : ℂ) : complexPoints (complexProjectiveSpace n Y) :=
  fibrePoint Y i (complexPointMap (complexProjectiveSpaceProjection n Y) x)
    (Function.update (chartRatio Y i x) j ζ)

theorem chartRatio_fibrePoint (i : Fin (n + 1)) (y : complexPoints Y) (z : Fin n → ℂ) :
    chartRatio Y i (fibrePoint Y i y z) = z :=
  funext fun j => complexLocalValue_ratioSection_fibrePoint Y i y z j

theorem proj_fibrePoint (i : Fin (n + 1)) (y : complexPoints Y) (z : Fin n → ℂ) :
    complexPointMap (complexProjectiveSpaceProjection n Y) (fibrePoint Y i y z) = y :=
  chartPoint_proj Y i y _ _

theorem eq_fibrePoint_chartRatio (i : Fin (n + 1)) {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ chartOpenAn n Y i) :
    x = fibrePoint Y i (complexPointMap (complexProjectiveSpaceProjection n Y) x)
      (chartRatio Y i x) :=
  eq_fibrePoint_chartCoords Y (M := 0) Fin.elim0 i hx

theorem chartRatio_ratioSubst (i : Fin (n + 1)) (j : Fin n)
    (x : complexPoints (complexProjectiveSpace n Y)) (ζ : ℂ) :
    chartRatio Y i (ratioSubst Y i j x ζ) = Function.update (chartRatio Y i x) j ζ :=
  chartRatio_fibrePoint i _ _

theorem proj_ratioSubst (i : Fin (n + 1)) (j : Fin n)
    (x : complexPoints (complexProjectiveSpace n Y)) (ζ : ℂ) :
    complexPointMap (complexProjectiveSpaceProjection n Y) (ratioSubst Y i j x ζ) =
      complexPointMap (complexProjectiveSpaceProjection n Y) x :=
  proj_fibrePoint i _ _

theorem ratioSubst_self (i : Fin (n + 1)) (j : Fin n)
    {x : complexPoints (complexProjectiveSpace n Y)} (hx : x ∈ chartOpenAn n Y i) :
    ratioSubst Y i j x (chartRatio Y i x j) = x := by
  rw [ratioSubst, Function.update_eq_self]
  exact (eq_fibrePoint_chartRatio i hx).symm

theorem ratioSubst_ratioSubst (i : Fin (n + 1)) (j : Fin n)
    (x : complexPoints (complexProjectiveSpace n Y)) (ζ ζ' : ℂ) :
    ratioSubst Y i j (ratioSubst Y i j x ζ) ζ' = ratioSubst Y i j x ζ' := by
  rw [ratioSubst, chartRatio_ratioSubst, proj_ratioSubst, Function.update_idem]
  rfl

theorem ratioSubst_mem_chartOpenAn (i : Fin (n + 1)) (j : Fin n)
    (x : complexPoints (complexProjectiveSpace n Y)) (ζ : ℂ) :
    ratioSubst Y i j x ζ ∈ chartOpenAn n Y i :=
  chartPoint_mem Y i _ _ (by simp)

theorem ratioSubst_mem_chartOpenAn_succAbove (i : Fin (n + 1)) (j : Fin n)
    (x : complexPoints (complexProjectiveSpace n Y)) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ratioSubst Y i j x ζ ∈ chartOpenAn n Y (i.succAbove j) := by
  have h : Fin.insertNth (α := fun _ => ℂ) i 1 (Function.update (chartRatio Y i x) j ζ) (i.succAbove j) ≠ 0 := by
    simpa using hζ
  rw [ratioSubst, fibrePoint, chartPoint_eq Y i (i.succAbove j) _ _ _ h]
  exact chartPoint_mem Y _ _ _ h

theorem ratioSubst_mem_chartOpenAn_of_ne (i : Fin (n + 1)) (j : Fin n)
    {x : complexPoints (complexProjectiveSpace n Y)} (hx : x ∈ chartOpenAn n Y i) {l : Fin (n + 1)}
    (hl : l ≠ i.succAbove j) (hxl : x ∈ chartOpenAn n Y l) (ζ : ℂ) :
    ratioSubst Y i j x ζ ∈ chartOpenAn n Y l := by
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j', rfl⟩
  · exact ratioSubst_mem_chartOpenAn _ j x ζ
  have hj' : j' ≠ j := fun h => hl (h ▸ rfl)
  rw [eq_fibrePoint_chartRatio i hx, fibrePoint] at hxl
  have h0 := ne_zero_of_chartPoint_mem i (i.succAbove j') _ hxl
  have h : Fin.insertNth (α := fun _ => ℂ) i 1 (Function.update (chartRatio Y i x) j ζ) (i.succAbove j') ≠ 0 := by
    simpa [Function.update_of_ne hj'] using h0
  rw [ratioSubst, fibrePoint, chartPoint_eq Y i (i.succAbove j') _ _ _ h]
  exact chartPoint_mem Y _ _ _ h

/-! ### The regular part in one ratio -/

/-- The regular part in the ratio `X (i.succAbove j) / X i` of the coordinate of a section in the
frame `X i ^ D`, as a function on complex points. -/
def regFun (i : Fin (n + 1)) (j : Fin n) {W₁ : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W₁)) (x : complexPoints (complexProjectiveSpace n Y)) : ℂ :=
  regPart (fun ζ => coordFun i s (ratioSubst Y i j x ζ)) (chartRatio Y i x j)

theorem isComplexAnalyticAt_coordFun (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} (s : (twistAn n D Y).val.obj (op W))
    {x : complexPoints (complexProjectiveSpace n Y)} (hx : x ∈ W) (hxi : x ∈ chartOpenAn n Y i) :
    IsComplexAnalyticAt (coordFun i s) x :=
  isComplexAnalyticAt_extendSection _ ⟨hx, hxi⟩

/-- For `x` in the chart of `X i` such that the substituted points with `ζ ≠ 0` lie in the
domain of the section, the coordinate of the section along the substitution of the `j`-th ratio is
holomorphic on `ℂ \ {0}`. -/
theorem differentiableOn_coordFun_ratioSubst [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    (i : Fin (n + 1)) (j : Fin n) {W₁ : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W₁)) {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ chartOpenAn n Y i) (hsub : ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁) :
    DifferentiableOn ℂ (fun ζ => coordFun i s (ratioSubst Y i j x ζ)) {0}ᶜ := by
  obtain ⟨M, b, hb⟩ := exists_generators Y
  intro ζ hζ
  exact (differentiableAt_comp_subst (c := chartCoords Y b i)
    (isAffineOpen_projectiveSpaceStandardOpen n Y.left i) (chartCoords_poly Y b hb i) (Sum.inr j)
    (subst := chartSubst Y b i j) (fun x _ ζ => chartSubst_mem Y b i j x ζ)
    (fun x _ ζ => chartCoords_chartSubst Y b i j x ζ) hx
    (isComplexAnalyticAt_coordFun i s (hsub ζ hζ) (ratioSubst_mem_chartOpenAn i j x ζ))
    ).differentiableWithinAt

/-- **Holomorphy of the regular part.** If `W` lies in the chart `D₊(X i)(ℂ)` and the points
`ratioSubst Y i j x ζ`, `x ∈ W`, `ζ ≠ 0`, lie in the domain `W₁` of `s`, then `regFun i j s` is
holomorphic at every point of `W`. -/
theorem isComplexAnalyticAt_regFun [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    (i : Fin (n + 1)) (j : Fin n) {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))}
    (hWi : W ≤ chartOpenAn n Y i) (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (s : (twistAn n D Y).val.obj (op W₁)) {x₀ : complexPoints (complexProjectiveSpace n Y)}
    (hx₀ : x₀ ∈ W) : IsComplexAnalyticAt (regFun i j s) x₀ := by
  obtain ⟨M, b, hb⟩ := exists_generators Y
  refine isComplexAnalyticAt_regPart_coords (c := chartCoords Y b i)
    (isAffineOpen_projectiveSpaceStandardOpen n Y.left i) (chartCoords_poly Y b hb i)
    (chartCoords_regular Y b i) (Sum.inr j) (subst := chartSubst Y b i j)
    (fun x _ ζ => chartSubst_mem Y b i j x ζ) (fun x _ ζ => chartCoords_chartSubst Y b i j x ζ)
    (f := coordFun i s) (hWi hx₀) ?_
  filter_upwards [W.isOpen.mem_nhds hx₀] with x hx ζ hζ
  exact isComplexAnalyticAt_coordFun i s (hsub x hx ζ hζ) (ratioSubst_mem_chartOpenAn i j x ζ)

/-! ### Coordinates in one frame determine sections -/

theorem coordFun_eq_repr_self (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (s : (twistAn n D Y).val.obj (op W)) (x : W) :
    coordFun i s x.1 =
      (show complexHolomorphicSections (complexProjectiveSpace n Y) W from
        (LocalFrame.frameBasis (anFrame n D Y i) hWi).repr s ()).1 x := by
  rw [coordFun_eq_repr i s (le_inf le_rfl hWi) x]
  rw [show (homOfLE ((le_inf le_rfl hWi).trans inf_le_left)).op = 𝟙 (op W) from rfl,
    PresheafOfModules.map_id]
  rfl

/-- On an open inside the chart of `X i`, a section is determined by its coordinate in the frame
`X i ^ D`. -/
theorem ext_of_coordFun (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    {s t : (twistAn n D Y).val.obj (op W)} (h : ∀ x ∈ W, coordFun i s x = coordFun i t x) :
    s = t := by
  apply (LocalFrame.frameBasis (anFrame n D Y i) hWi).repr.injective
  refine Finsupp.ext fun u => ?_
  cases u
  exact Subtype.ext (funext fun x => (coordFun_eq_repr_self i hWi s x).symm.trans
    ((h x.1 x.2).trans (coordFun_eq_repr_self i hWi t x)))

variable (n D Y) in
/-- Restriction of holomorphic sections of the twist. -/
abbrev twistRes {W W' : Opens (complexPoints (complexProjectiveSpace n Y))} (h : W' ≤ W)
    (s : (twistAn n D Y).val.obj (op W)) : (twistAn n D Y).val.obj (op W') :=
  (twistAn n D Y).val.map (homOfLE h).op s

/-- The coordinate of a restricted section is the restriction of the coordinate. -/
theorem coordFun_res (i : Fin (n + 1)) {W W' : Opens (complexPoints (complexProjectiveSpace n Y))}
    (h : W' ≤ W) (s : (twistAn n D Y).val.obj (op W))
    {P : complexPoints (complexProjectiveSpace n Y)} (hP : P ∈ W') :
    coordFun i (twistRes n D Y h s) P = coordFun i s P := by
  by_cases hPi : P ∈ chartOpenAn n Y i
  · rw [coordFun_eq_repr i _ (le_refl (W' ⊓ chartOpenAn n Y i)) ⟨P, hP, hPi⟩,
      coordFun_eq_repr i s (inf_le_inf_right _ h) ⟨P, hP, hPi⟩,
      ← PresheafOfModules.map_comp_apply]
    rfl
  · have h1 : P ∉ W' ⊓ chartOpenAn n Y i := fun hP' => hPi hP'.2
    have h2 : P ∉ W ⊓ chartOpenAn n Y i := fun hP' => hPi hP'.2
    simp only [coordFun, extendSection, h1, h2, dite_false]

/-- The section over an open inside the chart of `X i` with a given coordinate in the frame
`X i ^ D`. -/
def sectionOfCoord (i : Fin (n + 1)) {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (hWi : W ≤ chartOpenAn n Y i) (a : complexHolomorphicSections (complexProjectiveSpace n Y) W) :
    (twistAn n D Y).val.obj (op W) :=
  (LocalFrame.frameBasis (anFrame n D Y i) hWi).repr.symm
    (Finsupp.single () (show (complexHolomorphicRings (complexProjectiveSpace n Y)).obj.obj (op W)
      from a))

theorem coordFun_sectionOfCoord (i : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (a : complexHolomorphicSections (complexProjectiveSpace n Y) W) (x : W) :
    coordFun i (sectionOfCoord (D := D) i hWi a) x.1 = a.1 x := by
  rw [coordFun_eq_repr_self i hWi, sectionOfCoord, LinearEquiv.apply_symm_apply,
    Finsupp.single_eq_same]

/-! ### Homogeneous coordinates of substituted points -/

theorem proj_chartPoint (i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hw : w i ≠ 0) :
    complexPointMap (complexProjectiveSpaceProjection n Y) (chartPoint Y i y w hw) = y :=
  chartPoint_proj Y i y w hw

theorem chartRatio_chartPoint (l i : Fin (n + 1)) (y : complexPoints Y) (w : Fin (n + 1) → ℂ)
    (hl : w l ≠ 0) (hi : w i ≠ 0) :
    chartRatio Y i (chartPoint Y l y w hl) = fun m => w (i.succAbove m) / w i := by
  rw [chartPoint_eq Y l i y w hl hi, chartPoint_eq_fibrePoint, chartRatio_fibrePoint]

/-- At a chart point `chartPoint Y l y w` with `w l ≠ 0` and `w i ≠ 0`, substituting the ratio
`X k / X i` (`k = i.succAbove j`) by `ζ` replaces the homogeneous coordinate `w k` by `ζ * w i`. -/
theorem ratioSubst_chartPoint (l i : Fin (n + 1)) (j : Fin n) (y : complexPoints Y)
    (w : Fin (n + 1) → ℂ) (hl : w l ≠ 0) (hi : w i ≠ 0) (ζ : ℂ) :
    ratioSubst Y i j (chartPoint Y l y w hl) ζ =
      chartPoint Y i y (Function.update w (i.succAbove j) (ζ * w i))
        (by rwa [Function.update_of_ne (Fin.succAbove_ne i j).symm]) := by
  rw [ratioSubst, chartRatio_chartPoint l i y w hl hi, proj_chartPoint, chartPoint_eq_fibrePoint]
  congr 1
  funext m
  rw [Function.update_of_ne (Fin.succAbove_ne i j).symm]
  by_cases hm : m = j
  · subst hm
    simp [hi]
  · rw [Function.update_of_ne hm, Function.update_of_ne (Fin.succAbove_right_injective.ne hm)]

/-- Change of frame for a section `s` at a chart point `chartPoint Y i y w` in its domain, for
any two charts containing the point (`w i ≠ 0`, `w k ≠ 0`). -/
theorem coordFun_chartPoint_transition' (i k : Fin (n + 1))
    {W : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W)) {y : complexPoints Y} {w : Fin (n + 1) → ℂ}
    (hi : w i ≠ 0) (hk : w k ≠ 0) (hW : chartPoint Y i y w hi ∈ W) :
    coordFun i s (chartPoint Y i y w hi) =
      coordFun k s (chartPoint Y i y w hi) * (w k / w i) ^ D := by
  have hk' : chartPoint Y i y w hi ∈ chartOpenAn n Y k := by
    rw [chartPoint_eq Y i k y w hi hk]
    exact chartPoint_mem Y k y w hk
  rw [coordFun_transition i k s hW (chartPoint_mem Y i y w hi) hk']
  congr 1
  have h1 := coordFun_monomialOn_chartPoint i (diagExponent n D k) hi hW
  rw [div_pow, eq_div_iff (pow_ne_zero _ hi), h1,
    Finset.prod_eq_single k (fun l _ hl ↦ by simp [diagExponent, hl]) (by simp)]
  simp [diagExponent]

/-! ### The regular part operator -/

/-- For `x` in the chart of `X i` and `ζ` with `ratioSubst Y i j x ζ` in the domain of `s`, the
coordinate of `s` along the substitution of the `j`-th ratio is complex differentiable at `ζ`. -/
theorem differentiableAt_coordFun_ratioSubst [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    (i : Fin (n + 1)) (j : Fin n) {W₁ : Opens (complexPoints (complexProjectiveSpace n Y))}
    (s : (twistAn n D Y).val.obj (op W₁)) {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ chartOpenAn n Y i) {ζ : ℂ} (hζ : ratioSubst Y i j x ζ ∈ W₁) :
    DifferentiableAt ℂ (fun ζ => coordFun i s (ratioSubst Y i j x ζ)) ζ := by
  obtain ⟨M, b, hb⟩ := exists_generators Y
  exact differentiableAt_comp_subst (c := chartCoords Y b i)
    (isAffineOpen_projectiveSpaceStandardOpen n Y.left i) (chartCoords_poly Y b hb i) (Sum.inr j)
    (subst := chartSubst Y b i j) (fun x _ ζ => chartSubst_mem Y b i j x ζ)
    (fun x _ ζ => chartCoords_chartSubst Y b i j x ζ) hx
    (isComplexAnalyticAt_coordFun i s hζ (ratioSubst_mem_chartOpenAn i j x ζ))

variable [IsAffine Y.left] [LocallyOfFiniteType Y.hom]

/-- The regular part `regFun i j s`, as a scalar holomorphic function on `W` (not yet a section
of the twist), for `W` inside the chart of `X i` with the substituted points
`ratioSubst Y i j x ζ`, `x ∈ W`, `ζ ≠ 0`, in the domain `W₁` of `s`. -/
def regSection (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (s : (twistAn n D Y).val.obj (op W₁)) : complexHolomorphicSections (complexProjectiveSpace n Y) W :=
  ⟨fun x => regFun i j s x.1, fun x =>
    ⟨regFun i j s, isComplexAnalyticAt_regFun i j hWi hsub s x.2,
      Eventually.of_forall fun _ _ => rfl⟩⟩

/-- **The regular part operator.** For a section `s` over `W₁` and an open `W` inside the chart of
`X i` from which substituting a nonzero value for the ratio `X k / X i` (`k = i.succAbove j`)
leads into `W₁`, the section over `W` whose coordinate in the frame `X i ^ D` is the regular part
in that ratio of the coordinate of `s`. -/
def regOp (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (s : (twistAn n D Y).val.obj (op W₁)) : (twistAn n D Y).val.obj (op W) :=
  sectionOfCoord i hWi (regSection i j hWi hsub s)

theorem coordFun_regOp (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (s : (twistAn n D Y).val.obj (op W₁)) {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ W) : coordFun i (regOp i j hWi hsub s) x = regFun i j s x :=
  coordFun_sectionOfCoord i hWi _ ⟨x, hx⟩

/-- **Independence of the chart.** The regular part operator in the direction of `X k` does not
depend on the chart of `X i`, `i ≠ k`, used to compute it: on an open `W` inside the charts of
both `X i` and `X i'`, whenever the substitutions in both charts lead into the domain of `s`. -/
theorem regOp_congr {i i' : Fin (n + 1)} {j j' : Fin n} (hk : i.succAbove j = i'.succAbove j')
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hWi' : W ≤ chartOpenAn n Y i')
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (hsub' : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i' j' x ζ ∈ W₁)
    (s : (twistAn n D Y).val.obj (op W₁)) :
    regOp (D := D) i j hWi hsub s = regOp i' j' hWi' hsub' s := by
  refine ext_of_coordFun i hWi fun x hx => ?_
  obtain ⟨y, w, hw, rfl⟩ : ∃ y w hw, x = chartPoint Y i y w hw :=
    ⟨_, _, _, eq_fibrePoint_chartRatio i (hWi hx)⟩
  have hwi' : w i' ≠ 0 := ne_zero_of_chartPoint_mem i i' hw (hWi' hx)
  have hki' : i.succAbove j ≠ i' := hk ▸ Fin.succAbove_ne i' j'
  rw [coordFun_regOp i j hWi hsub s hx, coordFun_chartPoint_transition' i i' _ hw hwi' hx,
    coordFun_regOp i' j' hWi' hsub' s hx]
  set φ' : ℂ → ℂ := fun ζ => coordFun i' s (ratioSubst Y i' j' (chartPoint Y i y w hw) ζ)
    with hφ'
  have hd' : DifferentiableOn ℂ φ' {0}ᶜ :=
    differentiableOn_coordFun_ratioSubst i' j' s (hWi' hx) (hsub' _ hx)
  have hc : w i / w i' ≠ 0 := div_ne_zero hw hwi'
  have hd'' : DifferentiableOn ℂ (fun t => φ' (w i / w i' * t)) {0}ᶜ := by
    refine hd'.comp (differentiableOn_id.const_mul _) fun t ht => ?_
    simpa [hc] using ht
  have heq : Set.EqOn (fun ζ => coordFun i s (ratioSubst Y i j (chartPoint Y i y w hw) ζ))
      (fun ζ => (w i' / w i) ^ D * φ' (w i / w i' * ζ)) {0}ᶜ := by
    intro ζ hζ
    beta_reduce
    have hmem := hsub _ hx ζ hζ
    rw [ratioSubst_chartPoint i i j y w hw hw] at hmem ⊢
    have hv : Function.update w (i.succAbove j) (ζ * w i) i' ≠ 0 := by
      rwa [Function.update_of_ne hki'.symm]
    rw [coordFun_chartPoint_transition' i i' s _ hv hmem, hφ']
    simp only
    rw [ratioSubst_chartPoint i i' j' y w hw hwi']
    simp only [← hk, show w i / w i' * ζ * w i' = ζ * w i by field_simp]
    rw [chartPoint_eq Y i' i y _ _ (by rwa [Function.update_of_ne (Fin.succAbove_ne i j).symm])]
    simp only [Function.update_of_ne hki'.symm, Function.update_of_ne (Fin.succAbove_ne i j).symm]
    exact mul_comm _ _
  unfold regFun
  rw [regPart_congr heq, regPart_const_mul _ hd'', regPart_comp_mul hd' hc,
    mul_comm (regPart _ _) ((w i' / w i) ^ D), chartRatio_chartPoint i i y w hw hw,
    chartRatio_chartPoint i i' y w hw hwi']
  beta_reduce
  rw [← hk]
  congr 2
  field_simp

/-- Let `g` be a section over `W` (inside the chart of `X i`) such that every substitution
`ratioSubst Y i j x ζ`, `x ∈ W`, `ζ ∈ ℂ` (including `ζ = 0`), stays in `W`, and let `W₁ ⊆ W` be an
open into which every nonzero substitution `ratioSubst Y i j x ζ`, `x ∈ W`, `ζ ≠ 0`, lands. Then
the regular part operator applied to the restriction of `g` to `W₁` gives back `g` on `W`. -/
theorem regOp_res_self (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (h₁ : W₁ ≤ W) (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (hsubW : ∀ x ∈ W, ∀ ζ : ℂ, ratioSubst Y i j x ζ ∈ W) (g : (twistAn n D Y).val.obj (op W)) :
    regOp i j hWi hsub (twistRes n D Y h₁ g) = g := by
  refine ext_of_coordFun i hWi fun x hx => ?_
  rw [coordFun_regOp i j hWi hsub _ hx, regFun]
  have hψ : Differentiable ℂ (fun ζ => coordFun i g (ratioSubst Y i j x ζ)) := fun ζ =>
    differentiableAt_coordFun_ratioSubst i j g (hWi hx) (hsubW x hx ζ)
  rw [regPart_eq_of_eqOn hψ (fun ζ hζ => coordFun_res i h₁ g (hsub x hx ζ hζ))]
  beta_reduce
  rw [ratioSubst_self i j (hWi hx)]

/-- The regular part operator commutes with restrictions to `V ⊆ W` and `V₁ ⊆ W₁`, when the
substitutions from `V` lead into `V₁`. -/
theorem res_regOp (i : Fin (n + 1)) (j : Fin n)
    {W W₁ V V₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁) (hVW : V ≤ W) (hV₁ : V₁ ≤ W₁)
    (hsubV : ∀ x ∈ V, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ V₁)
    (s : (twistAn n D Y).val.obj (op W₁)) :
    twistRes n D Y hVW (regOp i j hWi hsub s) =
      regOp i j (hVW.trans hWi) hsubV (twistRes n D Y hV₁ s) := by
  refine ext_of_coordFun i (hVW.trans hWi) fun x hx => ?_
  rw [coordFun_res i hVW _ hx, coordFun_regOp i j hWi hsub s (hVW hx),
    coordFun_regOp i j _ hsubV _ hx, regFun, regFun,
    regPart_congr (fun ζ hζ => (coordFun_res i hV₁ s (hsubV x hx ζ hζ)).symm)]

theorem regOp_zero (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁) :
    regOp i j hWi hsub (0 : (twistAn n D Y).val.obj (op W₁)) = 0 := by
  refine ext_of_coordFun i hWi fun x hx => ?_
  rw [coordFun_regOp i j hWi hsub _ hx, regFun, coordFun_zero]
  simp only [coordFun_zero, regPart_zero]

theorem regOp_add (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁)
    (s t : (twistAn n D Y).val.obj (op W₁)) :
    regOp i j hWi hsub (s + t) = regOp i j hWi hsub s + regOp i j hWi hsub t := by
  refine ext_of_coordFun i hWi fun x hx => ?_
  rw [coordFun_add, coordFun_regOp i j hWi hsub _ hx, coordFun_regOp i j hWi hsub _ hx,
    coordFun_regOp i j hWi hsub _ hx, regFun, regFun, regFun]
  simp only [coordFun_add]
  rw [regPart_add (differentiableOn_coordFun_ratioSubst i j s (hWi hx) (hsub x hx))
    (differentiableOn_coordFun_ratioSubst i j t (hWi hx) (hsub x hx))]

/-- The regular part operator, as an additive map. -/
def regOpHom (i : Fin (n + 1)) (j : Fin n)
    {W W₁ : Opens (complexPoints (complexProjectiveSpace n Y))} (hWi : W ≤ chartOpenAn n Y i)
    (hsub : ∀ x ∈ W, ∀ ζ : ℂ, ζ ≠ 0 → ratioSubst Y i j x ζ ∈ W₁) :
    (twistAn n D Y).val.obj (op W₁) →+ (twistAn n D Y).val.obj (op W) where
  toFun := regOp i j hWi hsub
  map_zero' := regOp_zero i j hWi hsub
  map_add' := regOp_add i j hWi hsub

end Langlands.Cohomology.ArtinComparison.TwistFrames
