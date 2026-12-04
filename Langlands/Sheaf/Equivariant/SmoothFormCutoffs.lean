import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Langlands.Sheaf.Equivariant.SmoothFormExactness
import Langlands.Sheaf.Equivariant.SmoothFormSoftness

/-! # Invariant cutoffs from free slices -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Sheaf.Equivariant.SmoothFormCutoffs

open LocalSectionDescent SmoothFormDescent SmoothFormComplex SmoothFormExactness
  SmoothFormSoftness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
  {T : Type} [TopologicalSpace T]

section SmoothFun

/-- `IsSmoothFun` is local: it suffices that near every point the function agrees, on an open
set of `s × T`, with a `C^∞` function of the first coordinate. -/
theorem isSmoothFun_of_locally (hs : IsOpen s) {χ : s × T → ℝ}
    (h : ∀ x : s × T, ∃ (O : Set (s × T)) (V : Set E) (α : E → ℝ), IsOpen O ∧ x ∈ O ∧
      IsOpen V ∧ x.1.1 ∈ V ∧ ContDiffOn ℝ ∞ α V ∧ ∀ y ∈ O, y.1.1 ∈ V → χ y = α y.1.1) :
    IsSmoothFun χ := fun x => by
  obtain ⟨O, V, α, hO, hxO, hV, hxV, hα, he⟩ := h x
  obtain ⟨V', W', hb, hxV', hxW'⟩ := exists_box hs (⟨O, hO⟩ : Opens (Space s T)) x hxO
  refine ⟨V ∩ V', W', α, hV.inter hb.1, hb.2.1, ⟨hxV, hxV'⟩, hxW', hα.mono inter_subset_left,
    fun y hy1 hy2 => he y ?_ hy1.1⟩
  obtain ⟨hz, hzO⟩ := hb.2.2 _ hy1.2
  exact hzO _ hy2

theorem isSmoothFun_const (c : ℝ) : IsSmoothFun (fun _ : s × T => c) := fun _ =>
  ⟨univ, univ, fun _ => c, isOpen_univ, isOpen_univ, trivial, trivial, contDiffOn_const,
    fun _ _ _ => rfl⟩

theorem IsSmoothFun.add {χ χ' : s × T → ℝ} (hχ : IsSmoothFun χ) (hχ' : IsSmoothFun χ') :
    IsSmoothFun (fun x => χ x + χ' x) := fun x => by
  obtain ⟨V, W, α, hV, hW, hxV, hxW, hα, he⟩ := hχ x
  obtain ⟨V', W', α', hV', hW', hxV', hxW', hα', he'⟩ := hχ' x
  exact ⟨V ∩ V', W ∩ W', fun z => α z + α' z, hV.inter hV', hW.inter hW', ⟨hxV, hxV'⟩,
    ⟨hxW, hxW'⟩, (hα.mono inter_subset_left).add (hα'.mono inter_subset_right),
    fun y h1 h2 => by
      show χ y + χ' y = α y.1.1 + α' y.1.1
      rw [he y h1.1 h2.1, he' y h1.2 h2.2]⟩

theorem isSmoothFun_sum {ι : Type} (t : Finset ι) {χ : ι → s × T → ℝ}
    (hχ : ∀ i ∈ t, IsSmoothFun (χ i)) : IsSmoothFun (fun x => ∑ i ∈ t, χ i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSmoothFun_const (s := s) (T := T) 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact IsSmoothFun.add (hχ i (Finset.mem_insert_self i t))
      (ih fun j hj => hχ j (Finset.mem_insert_of_mem hj))

theorem IsSmoothFun.comp {χ : s × T → ℝ} (hχ : IsSmoothFun χ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) : IsSmoothFun (fun x => h (χ x)) := fun x => by
  obtain ⟨V, W, α, hV, hW, hxV, hxW, hα, he⟩ := hχ x
  exact ⟨V, W, fun z => h (α z), hV, hW, hxV, hxW, hh.comp_contDiffOn hα,
    fun y h1 h2 => by
      show h (χ y) = h (α y.1.1)
      rw [he y h1 h2]⟩

end SmoothFun

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Γ : Type} [Group Γ] [MulAction Γ T] [ContinuousConstSMul Γ T]
  {act : Γ → E → E} (hact : IsSmoothAction s act) (ρ : Γ →* (F →L[ℂ] F))
  (hs : IsOpen s) {Y : TopCat.{0}} (p : Space s T ⟶ Y)
  (hr : ∀ (γ : Γ) (x y : Space s T), actRel act γ x y → p x = p y)
  (horb : ∀ x y : Space s T, p x = p y → ∃ γ : Γ, actRel act γ x y)

section Bump

variable {O : Opens (Space s T)} {B : Set E} {S : Set T}

open Classical in
/-- The function on `Y` obtained from a function `α` on a free slice `B × S`: its value at
`p x` with `x ∈ B × S` is `α` of the first coordinate of `x`, and it is `0` at points that are
not of this form. -/
def sliceFun (B : Set E) (S : Set T) (α : E → ℝ) (y : Y) : ℝ :=
  if h : ∃ x : Space s T, x.1.1 ∈ B ∧ x.2 ∈ S ∧ p x = y then α h.choose.1.1 else 0

omit [ContinuousConstSMul Γ T] in
include hact horb in
theorem sliceFun_apply (hsl : IsFreeSlice act ρ O B S) (α : E → ℝ) {x : Space s T}
    (hxB : x.1.1 ∈ B) (hxS : x.2 ∈ S) : sliceFun p B S α (p x) = α x.1.1 := by
  have h : ∃ x' : Space s T, x'.1.1 ∈ B ∧ x'.2 ∈ S ∧ p x' = p x := ⟨x, hxB, hxS, rfl⟩
  unfold sliceFun
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hB', hS', hp⟩ := h.choose_spec
  obtain ⟨γ, hγ⟩ := horb _ _ hp
  have hfix := (hsl.free γ _ x hB' hS' hxB hxS hγ).2
  have h1 : h.choose.1.1 = act γ⁻¹ x.1.1 := hγ.1
  rw [h1, act_inv_eq_self hact hsl.subset_left hfix x.1.1 hxB]

omit [NormedSpace ℝ E] in
theorem sliceFun_eq_zero (α : E → ℝ) {y : Y}
    (hy : ∀ x : Space s T, x.1.1 ∈ B → x.2 ∈ S → p x = y → α x.1.1 = 0) :
    sliceFun p B S α y = 0 := by
  unfold sliceFun
  split_ifs with h
  · exact hy _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2
  · rfl

omit [NormedSpace ℝ E] in
theorem sliceFun_nonneg {α : E → ℝ} (hα : ∀ z, 0 ≤ α z) (y : Y) : 0 ≤ sliceFun p B S α y := by
  unfold sliceFun
  split_ifs
  · exact hα _
  · exact le_rfl

omit [ContinuousConstSMul Γ T] in
include hr in
/-- The function `sliceFun` vanishes off the image of `D × {t}` for a set `D` containing the
support of `α` and a point `t ∈ S`. -/
theorem sliceFun_eq_zero_of_notMem (hsl : IsFreeSlice act ρ O B S) {α : E → ℝ} {D : Set E}
    (hD : Function.support α ⊆ D) {t : T} (ht : t ∈ S) {y : Y}
    (hy : y ∉ p '' {x : Space s T | x.1.1 ∈ D ∧ x.2 = t}) : sliceFun p B S α y = 0 := by
  refine sliceFun_eq_zero p α fun x hxB hxS hxy => ?_
  by_contra hne
  obtain ⟨γ, hγ⟩ := hsl.vertical x (x.1, t) rfl hxB hxS ht
  exact hy ⟨(x.1, t), ⟨hD hne, rfl⟩, (hr γ _ _ hγ).symm.trans hxy⟩

include hact hs hr horb in
/-- `sliceFun` of a smooth function `α` is a smooth function on the cover when the support of
`α` lies in a set `D ⊆ B` and, for some `t ∈ S`, the image of `D × {t}` in `Y` is compact. -/
theorem isSmoothFun_sliceFun [T2Space Y] (hsl : IsFreeSlice act ρ O B S) {α : E → ℝ}
    (hα : ContDiff ℝ ∞ α) {D : Set E} (hDB : D ⊆ B) (hD : Function.support α ⊆ D) {t : T}
    (ht : t ∈ S)
    (hC : IsCompact (p '' {x : Space s T | x.1.1 ∈ D ∧ x.2 = t})) :
    IsSmoothFun (fun x => sliceFun p B S α (p x)) := by
  set C := p '' {x : Space s T | x.1.1 ∈ D ∧ x.2 = t}
  refine isSmoothFun_of_locally hs fun x => ?_
  by_cases hxC : p x ∈ C
  · obtain ⟨x₀, ⟨hx₀D, hx₀t⟩, hx₀⟩ := hxC
    have hx₀O : x₀ ∈ O := hsl.mem 1 x₀ x₀ (hDB hx₀D) (hx₀t ▸ ht) (actRel_one hact x₀)
    have hxO : x ∈ O := by
      obtain ⟨γ, hγ⟩ := horb _ _ hx₀
      exact hsl.mem γ x₀ x (hDB hx₀D) (hx₀t ▸ ht) hγ
    obtain ⟨γ, σ, hσB, hσS, hσ⟩ := hsl.cover x hxO
    have hcont : Continuous fun z : s => act γ⁻¹ z :=
      (hact.smooth γ⁻¹).continuousOn.comp_continuous continuous_subtype_val fun z => z.2
    refine ⟨{x' | act γ⁻¹ x'.1.1 ∈ B ∧ γ⁻¹ • x'.2 ∈ S}, s, fun z => α (act γ⁻¹ z),
      ((hsl.isOpen_left.preimage (hcont.comp continuous_fst)).inter
        (hsl.isOpen_right.preimage ((continuous_const_smul γ⁻¹).comp continuous_snd))),
      ⟨?_, ?_⟩, hs, x.1.2, hα.comp_contDiffOn (hact.smooth γ⁻¹), fun x' hx' _ => ?_⟩
    · have h1 : σ.1.1 = act γ⁻¹ x.1.1 := hσ.1
      rw [← h1]
      exact hσB
    · rw [hσ.2, inv_smul_smul]
      exact hσS
    · let σ' : Space s T := (⟨act γ⁻¹ x'.1.1, hact.mapsTo _ x'.1.2⟩, γ⁻¹ • x'.2)
      have hσ' : actRel act γ σ' x' := ⟨rfl, (smul_inv_smul γ x'.2).symm⟩
      change sliceFun p B S α (p x') = α (act γ⁻¹ x'.1.1)
      rw [← hr γ σ' x' hσ', sliceFun_apply hact ρ p horb hsl α hx'.1 hx'.2]
  · refine ⟨p ⁻¹' Cᶜ, univ, fun _ => 0, hC.isClosed.isOpen_compl.preimage p.hom.continuous,
      hxC, isOpen_univ, trivial, contDiffOn_const, fun x' hx' _ => ?_⟩
    exact sliceFun_eq_zero_of_notMem ρ p hr hsl hD ht hx'

include hact hs hr horb in
/-- A smooth bump on `Y` near a point with a free slice: a nonnegative function, smooth on the
cover, equal to `1` on an open neighbourhood of the point and vanishing off a compact subset of
the given open set. -/
theorem exists_bump [FiniteDimensional ℝ E] [T2Space Y] (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (hsl : HasFreeSlices act ρ p) (V : Opens Y) (y : Y)
    (hy : y ∈ V) :
    ∃ (β : Y → ℝ) (N : Opens Y) (C : Set Y), y ∈ N ∧ IsCompact C ∧ C ⊆ V ∧
      IsSmoothFun (fun x => β (p x)) ∧ (∀ z, 0 ≤ β z) ∧ (∀ z ∈ N, β z = 1) ∧
      (∀ z, z ∉ C → β z = 0) := by
  obtain ⟨W, hWV, hyW, B, S, hB⟩ := hsl V y hy
  obtain ⟨x₀, rfl⟩ := hsurj y
  obtain ⟨γ₀, σ, hσB, hσS, hσ⟩ := hB.cover x₀ hyW
  obtain ⟨r, hr0, hrB⟩ := Metric.isOpen_iff.mp hB.isOpen_left _ hσB
  let f : ContDiffBump σ.1.1 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hfB : Metric.closedBall σ.1.1 (r / 2) ⊆ B :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrB
  let D : Set E := Metric.closedBall σ.1.1 (r / 2)
  have hDs : D ⊆ s := hfB.trans hB.subset_left
  have hDc : IsCompact {x : Space s T | x.1.1 ∈ D ∧ x.2 = σ.2} := by
    have hD' : IsCompact (Subtype.val ⁻¹' D : Set s) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff,
        image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
      exact isCompact_closedBall _ _
    convert hD'.prod (isCompact_singleton (x := σ.2)) using 1
    ext x
    rfl
  have hfD : Function.support f ⊆ D := by
    rw [f.support_eq]
    exact Metric.ball_subset_closedBall
  refine ⟨sliceFun p B S f, ⟨p '' {x | x.1.1 ∈ Metric.ball σ.1.1 (r / 4) ∧ x.2 ∈ S}, hopen _
      ((Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (hB.isOpen_right.preimage continuous_snd))⟩,
    p '' {x | x.1.1 ∈ D ∧ x.2 = σ.2}, ⟨σ, ⟨Metric.mem_ball_self (by positivity), hσS⟩,
      hr γ₀ _ _ hσ⟩, hDc.image p.hom.continuous, ?_,
    isSmoothFun_sliceFun hact ρ hs p hr horb hB f.contDiff hfB hfD hσS
      (hDc.image p.hom.continuous),
    sliceFun_nonneg p fun _ => f.nonneg, ?_, fun z hz =>
      sliceFun_eq_zero_of_notMem ρ p hr hB hfD hσS hz⟩
  · rintro _ ⟨x, ⟨hxD, hxt⟩, rfl⟩
    apply hWV
    exact hB.mem 1 x x (hfB hxD) (hxt ▸ hσS) (actRel_one hact x)
  · rintro _ ⟨x, ⟨hxb, hxS⟩, rfl⟩
    rw [sliceFun_apply hact ρ p horb hB f (hrB (Metric.ball_subset_ball (by linarith) hxb)) hxS]
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)

end Bump

include hact hs hr horb in
/-- A group action with free slices around every point, an open surjective quotient map onto
a Hausdorff space and a finite-dimensional model space admits invariant smooth cutoffs. -/
theorem hasInvariantCutoffs [FiniteDimensional ℝ E] [T2Space Y] (hopen : IsOpenMap p)
    (hsurj : Function.Surjective p) (hsl : HasFreeSlices act ρ p) :
    HasInvariantCutoffs p (actInv act) (actRT Γ T) := by
  classical
  intro K U hK hKU
  choose β N C hyN hC hCU hβs hβ0 hβ1 hβC using
    fun y : K => exists_bump hact ρ hs p hr horb hopen hsurj hsl U y.1 (hKU y.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => (N y : Set Y))
    (fun y => (N y).isOpen) fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyN _⟩
  let Φ : Y → ℝ := fun z => ∑ i ∈ t, β i z
  refine ⟨fun x => Real.smoothTransition (Φ (p x)), ⨆ i ∈ t, N i, ⋃ i ∈ t, C i, ?_,
    t.isCompact_biUnion fun i _ => hC i, iUnion₂_subset fun i _ => hCU i,
    IsSmoothFun.comp (isSmoothFun_sum t fun i _ => hβs i) Real.smoothTransition.contDiff,
    fun γ x y h => congrArg (fun z => Real.smoothTransition (Φ z)) (hr γ x y h).symm,
    fun x hx => ?_, fun x hx => ?_⟩
  · intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (ht hz)
    simp only [Opens.coe_iSup, mem_iUnion]
    exact ⟨i, hi, hzi⟩
  · obtain ⟨i, hi, hxi⟩ : ∃ i ∈ t, p x ∈ N i := by
      simpa only [Opens.mem_iSup, exists_prop] using hx
    apply Real.smoothTransition.one_of_one_le
    calc (1 : ℝ) = β i (p x) := (hβ1 i _ hxi).symm
      _ ≤ Φ (p x) := Finset.single_le_sum (fun j _ => hβ0 j (p x)) hi
  · apply Real.smoothTransition.zero_of_nonpos
    refine (Finset.sum_eq_zero fun i hi => hβC i _ fun h => hx ?_).le
    exact mem_iUnion₂.mpr ⟨i, hi, h⟩

section Softness

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

include hact horb in
/-- Under the hypotheses of `hasInvariantCutoffs`, every sheaf of descended smooth forms of the
action is `c`-soft. -/
theorem isCSoft_formSheaf_of_hasFreeSlices [FiniteDimensional ℝ E] [T2Space Y]
    (hopen : IsOpenMap p) (hsurj : Function.Surjective p) (hsl : HasFreeSlices act ρ p) (q : ℕ) :
    CompactSoft.IsCSoft (formSheaf hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr q) :=
  isCSoft_formSheaf hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr
    (hasInvariantCutoffs hact ρ hs p hr horb hopen hsurj hsl) q

end Softness

end Langlands.Sheaf.Equivariant.SmoothFormCutoffs
