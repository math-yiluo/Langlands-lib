import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistRegularPart
import Langlands.Cohomology.ArtinComparison.CechRetractionHomotopy

/-! # Regular parts as retractions for the Čech complexes of `𝒪(D)ᵃⁿ` on `ℙⁿ_Y`

For an open `V` of the complex points of `Y`, let `U_τ` be the intersection of the complex points
of the standard charts `D₊(X t)`, `t ∈ τ`, over `V`. For an index `k ∉ τ`, taking the regular part
in the ratio `X k / X (τ 0)` maps sections of `𝒪(D)ᵃⁿ` over `U_τ ∩ D₊(X k)` to sections over
`U_τ`; it is a left inverse of restriction and commutes with restriction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Topology
open TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology Langlands.ComplexAnalysis.RegularPart

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n D : ℕ} {Y : Over (Spec (.of ℂ))}

theorem mem_cechOpen_chartOpenAn {V : Opens (complexPoints Y)} {q : ℕ}
    {τ : Fin (q + 1) ↪o Fin (n + 1)} {x : complexPoints (complexProjectiveSpace n Y)} :
    x ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ ↔
      (∀ i ∈ Set.range τ, x ∈ chartOpenAn n Y i) ∧
        complexPointMap (complexProjectiveSpaceProjection n Y) x ∈ V :=
  mem_cechOpen_iff_range

theorem cechOpen_le_chartOpenAn (V : Opens (complexPoints Y)) {q : ℕ}
    (τ : Fin (q + 1) ↪o Fin (n + 1)) {i : Fin (n + 1)} (hi : i ∈ Set.range τ) :
    cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ ≤ chartOpenAn n Y i := fun _ hx =>
  (mem_cechOpen_chartOpenAn.1 hx).1 i hi

/-- Substituting any value for the ratio `X k / X i`, `k = i.succAbove j`, keeps the points of
`U_τ` in `U_τ` when `U_τ` lies in the chart `D₊(X i)(ℂ)` and `k ∉ τ`. -/
theorem ratioSubst_mem_cechOpen {V : Opens (complexPoints Y)} {q : ℕ}
    {τ : Fin (q + 1) ↪o Fin (n + 1)} {i : Fin (n + 1)} {j : Fin n}
    (hk : i.succAbove j ∉ Set.range τ)
    (hW : cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ ≤ chartOpenAn n Y i)
    {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ) (ζ : ℂ) :
    ratioSubst Y i j x ζ ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ := by
  have hxi := hW hx
  rw [mem_cechOpen_chartOpenAn] at hx ⊢
  refine ⟨fun l hl => ratioSubst_mem_chartOpenAn_of_ne i j hxi (fun h => hk (h ▸ hl))
    (hx.1 l hl) ζ, ?_⟩
  rw [proj_ratioSubst]
  exact hx.2

/-- Substituting a nonzero value `ζ` for the ratio `X k / X i`, `k = i.succAbove j`, maps the
points of `U_τ` into `U_τ ∩ D₊(X k)(ℂ)` when `U_τ` lies in the chart `D₊(X i)(ℂ)` and `k ∉ τ`. -/
theorem ratioSubst_mem_cechOpen_cechInsert {V : Opens (complexPoints Y)} {q : ℕ}
    {τ : Fin (q + 1) ↪o Fin (n + 1)} {k i : Fin (n + 1)} {j : Fin n} (hj : i.succAbove j = k)
    (hk : k ∉ Set.range τ)
    (hW : cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ ≤ chartOpenAn n Y i)
    {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ratioSubst Y i j x ζ ∈
      cechOpen (chartOpenAn n Y) (preimageAn n Y V) (cechInsert k τ hk) := by
  subst hj
  exact mem_cechOpen_cechInsert.2 ⟨ratioSubst_mem_cechOpen hk hW hx ζ,
    ratioSubst_mem_chartOpenAn_succAbove i j x hζ⟩

/-- An index `j` with `(τ 0).succAbove j = k`, for `k ∉ τ`. -/
def cechChartIndex (k : Fin (n + 1)) {q : ℕ} (τ : Fin (q + 1) ↪o Fin (n + 1))
    (hk : k ∉ Set.range τ) : Fin n :=
  (Fin.exists_succAbove_eq (fun h : k = τ 0 => hk ⟨0, h.symm⟩)).choose

theorem succAbove_cechChartIndex (k : Fin (n + 1)) {q : ℕ} (τ : Fin (q + 1) ↪o Fin (n + 1))
    (hk : k ∉ Set.range τ) : (τ 0).succAbove (cechChartIndex k τ hk) = k :=
  (Fin.exists_succAbove_eq (fun h : k = τ 0 => hk ⟨0, h.symm⟩)).choose_spec

/-- Restriction in the abelian presheaf underlying `𝒪(D)ᵃⁿ`. -/
theorem presheafRes_twistAn {W W' : Opens (complexPoints (complexProjectiveSpace n Y))}
    (h : W' ≤ W) (s : (twistAn n D Y).val.obj (op W)) :
    presheafRes (twistAn n D Y).val.presheaf h s = twistRes n D Y h s :=
  rfl

variable [IsAffine Y.left] [LocallyOfFiniteType Y.hom]

variable (n D Y) in
/-- The regular part in the ratio `X k / X (τ 0)`, as a left inverse of the restriction from
`U_τ` to `U_τ ∩ D₊(X k)` commuting with restriction. -/
def twistCechRetraction (V : Opens (complexPoints Y)) (k : Fin (n + 1)) :
    CechRestrictionRetraction (twistAn n D Y).val.presheaf (chartOpenAn n Y) (preimageAn n Y V)
      k where
  retr τ hk := regOpHom (τ 0) (cechChartIndex k τ hk) (cechOpen_le_chartOpenAn V τ ⟨0, rfl⟩)
    (fun _ hx _ hζ => ratioSubst_mem_cechOpen_cechInsert (succAbove_cechChartIndex k τ hk) hk
      (cechOpen_le_chartOpenAn V τ ⟨0, rfl⟩) hx hζ)
  retr_res τ hk g := regOp_res_self (τ 0) (cechChartIndex k τ hk)
    (cechOpen_le_chartOpenAn V τ ⟨0, rfl⟩) (cechOpen_cechInsert_le _ _ k τ hk) _
    (fun _ hx ζ => ratioSubst_mem_cechOpen (by rw [succAbove_cechChartIndex]; exact hk)
      (cechOpen_le_chartOpenAn V τ ⟨0, rfl⟩) hx ζ) g
  res_retr τ hk τ' hk' h g := by
    refine (res_regOp (τ 0) (cechChartIndex k τ hk) _ _ h
      (cechOpen_cechInsert_mono _ _ k hk hk' h)
      (fun _ hx _ hζ => ratioSubst_mem_cechOpen_cechInsert (succAbove_cechChartIndex k τ hk) hk'
        (h.trans (cechOpen_le_chartOpenAn V τ ⟨0, rfl⟩)) hx hζ) g).trans ?_
    exact regOp_congr
      ((succAbove_cechChartIndex k τ hk).trans (succAbove_cechChartIndex k τ' hk').symm) _ _ _ _ _

/-- The coordinate of the retraction in the frame `X i ^ D`, for any `i ∈ τ` and `j` with
`i.succAbove j = k`, at the points `x ∈ U_τ`: the regular part in the ratio `X k / X i`. -/
theorem coordFun_twistCechRetraction_retr (V : Opens (complexPoints Y)) (k : Fin (n + 1))
    {q : ℕ} (τ : Fin (q + 1) ↪o Fin (n + 1)) (hk : k ∉ Set.range τ)
    (g : (twistAn n D Y).val.obj
      (op (cechOpen (chartOpenAn n Y) (preimageAn n Y V) (cechInsert k τ hk))))
    {i : Fin (n + 1)} (hi : i ∈ Set.range τ) {j : Fin n} (hj : i.succAbove j = k)
    {x : complexPoints (complexProjectiveSpace n Y)}
    (hx : x ∈ cechOpen (chartOpenAn n Y) (preimageAn n Y V) τ) :
    coordFun i ((twistCechRetraction n D Y V k).retr τ hk g) x =
      regPart (fun ζ => coordFun i g (ratioSubst Y i j x ζ)) (chartRatio Y i x j) := by
  change coordFun i (regOp (τ 0) (cechChartIndex k τ hk) _ _ g) x = _
  rw [regOp_congr ((succAbove_cechChartIndex k τ hk).trans hj.symm) _
    (cechOpen_le_chartOpenAn V τ hi) _
    (fun _ hx' _ hζ => ratioSubst_mem_cechOpen_cechInsert hj hk (cechOpen_le_chartOpenAn V τ hi)
      hx' hζ) g, coordFun_regOp i j _ _ g hx]
  rfl

end Langlands.Cohomology.ArtinComparison.TwistFrames
