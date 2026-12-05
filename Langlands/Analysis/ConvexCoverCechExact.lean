import Langlands.Analysis.SmoothCechComplex
import Langlands.Analysis.ConvexPoincare
import Langlands.Analysis.ConvexCoverCechStatement

/-! # Exactness of the Čech complex of a convex open cover

This file proves `ConvexCoverCechExactStatement`: for a family `U : S → Set E` of open convex
subsets of a finite-dimensional real normed space whose union `X` is convex, the augmented
ordered Čech complex of `U` with coefficients in a finite-dimensional real vector space is exact.

The proof is the classical comparison of Čech and de Rham cohomology through the Čech–de Rham
double complex of the cover. Its entries in bidegree `(n, k)` are the cochains assigning
to every tuple `τ` of `n + 1` indices a differential `k`-form `a τ` that is smooth on the common
part `cechInter U τ`; two such cochains are identified when they agree on every common part.
The horizontal differential is the Čech differential `cechTupleDifferential`, the vertical one
the exterior derivative `extDeriv`, and the two commute (`extDeriv_cechTupleDifferential`).

* The rows are exact: a smooth partition of unity subordinate to the cover
  (`nonempty_smoothCoverPartition`) gives the homotopy of `SmoothCechComplex`.
* The columns are exact in positive form degree: every common part is open and convex, so a
  closed smooth form of positive degree on it has a smooth primitive
  (`exists_primitive_of_convex_open`, from the Poincaré homotopy of `ConvexPoincare`); a smooth
  function with vanishing derivative on it is constant (`eq_of_extDeriv_eq_zero_of_convex`).
* The union is convex, so a closed form of positive degree on it is exact as well.

The zig-zag argument then shows: a Čech cocycle of closed `(k + 1)`-forms is the exterior
derivative of a Čech cocycle of `k`-forms (`exists_cechPrimitive`, by induction on the Čech
degree), and a Čech cocycle of closed functions of positive Čech degree is the Čech differential
of a cochain of locally constant functions (`exists_cechRowPrimitive` in form degree `0`); a
`0`-cocycle of closed functions is the restriction of one constant (`exists_const_of_cechZero`).
Applied to the cochain of constant functions attached to a Čech cochain with constant
coefficients (`cechExtendByZero`), this gives `convexCoverCechExact`. See
`ConvexCoverCechExact.md`. -/

noncomputable section

open Set Filter Function ContinuousAlternatingMap
open scoped Topology ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

universe u v w

/-! ## Exterior derivatives on open sets -/

section ExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Forms that agree on an open set have the same exterior derivative there. -/
theorem extDeriv_eq_of_eqOn {k : ℕ} {β₁ β₂ : E → E [⋀^Fin k]→L[ℝ] F} {V : Set E}
    (hV : IsOpen V) (h : EqOn β₁ β₂ V) {x : E} (hx : x ∈ V) :
    extDeriv β₁ x = extDeriv β₂ x :=
  (h.eventuallyEq_of_mem (hV.mem_nhds hx)).extDeriv_eq

/-- The exterior derivative of a form smooth on an open set is smooth there. -/
theorem contDiffOn_extDeriv {k : ℕ} {β : E → E [⋀^Fin k]→L[ℝ] F} {V : Set E} (hV : IsOpen V)
    (h : ContDiffOn ℝ ∞ β V) : ContDiffOn ℝ ∞ (extDeriv β) V :=
  ((alternatizeUncurryFinCLM ℝ E F).contDiff.comp_contDiffOn
    (h.fderiv_of_isOpen hV (m := ∞) (by simp))).congr fun _ _ => rfl

/-- The second exterior derivative of a form smooth on an open set vanishes there. -/
theorem extDeriv_extDeriv_eqOn {k : ℕ} {β : E → E [⋀^Fin k]→L[ℝ] F} {V : Set E}
    (hV : IsOpen V) (h : ContDiffOn ℝ ∞ β V) : EqOn (extDeriv (extDeriv β)) 0 V :=
  fun _ hx => extDeriv_extDeriv_apply (h.contDiffAt (hV.mem_nhds hx)) (by simp)

theorem extDeriv_sub {k : ℕ} {β₁ β₂ : E → E [⋀^Fin k]→L[ℝ] F} {x : E}
    (h₁ : DifferentiableAt ℝ β₁ x) (h₂ : DifferentiableAt ℝ β₂ x) :
    extDeriv (β₁ - β₂) x = extDeriv β₁ x - extDeriv β₂ x := by
  simp only [extDeriv, fderiv_sub h₁ h₂, ← alternatizeUncurryFinCLM_apply, map_sub]

theorem extDeriv_const {k : ℕ} (β : E [⋀^Fin k]→L[ℝ] F) (x : E) :
    extDeriv (fun _ : E => β) x = 0 := by
  rw [extDeriv, fderiv_const_apply, ← alternatizeUncurryFinCLM_apply, _root_.map_zero]

/-- The exterior derivative of an integer combination of forms differentiable at a point. -/
theorem extDeriv_sum_zsmul {k : ℕ} {J : Type*} [Fintype J] (c : J → ℤ)
    {g : J → E → E [⋀^Fin k]→L[ℝ] F} {x : E} (hg : ∀ j, DifferentiableAt ℝ (g j) x) :
    extDeriv (fun y => ∑ j, c j • g j y) x = ∑ j, c j • extDeriv (g j) x := by
  have hd : HasFDerivAt (fun y => ∑ j, c j • g j y) (∑ j, c j • fderiv ℝ (g j) x) x :=
    HasFDerivAt.fun_sum fun j _ => (hg j).hasFDerivAt.fun_const_smul (c j)
  simp only [extDeriv, hd.fderiv, ← alternatizeUncurryFinCLM_apply, _root_.map_sum, map_zsmul]

/-- The exterior derivative commutes with translations. -/
theorem extDeriv_comp_add_right {k : ℕ} (β : E → E [⋀^Fin k]→L[ℝ] F) (v x : E) :
    extDeriv (fun y => β (y + v)) x = extDeriv β (x + v) := by
  rw [extDeriv, extDeriv, fderiv_comp_add_right]

/-- The Poincaré lemma on an open convex set: a closed smooth form of positive degree has a
smooth primitive. This is `exists_primitive_of_convex` after a translation moving a point of
the set to the origin. -/
theorem exists_primitive_of_convex_open [CompleteSpace F] {k : ℕ} {V : Set E} (hV : IsOpen V)
    (hc : Convex ℝ V) {φ : E → E [⋀^Fin (k + 1)]→L[ℝ] F} (hφ : ContDiffOn ℝ ∞ φ V)
    (hclosed : EqOn (extDeriv φ) 0 V) :
    ∃ η : E → E [⋀^Fin k]→L[ℝ] F, ContDiffOn ℝ ∞ η V ∧ EqOn (extDeriv η) φ V := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨0, contDiffOn_empty, fun _ h => h.elim⟩
  let s : Set E := (fun x => x + v) ⁻¹' V
  have hs : IsOpen s := hV.preimage (continuous_id.add continuous_const)
  have hcs : Convex ℝ s := hc.translate_preimage_left v
  have h0 : (0 : E) ∈ s := by simpa [s] using hv
  have hφs : ContDiffOn ℝ ∞ (fun x => φ (x + v)) s :=
    hφ.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hx => hx
  have hcl : EqOn (extDeriv fun x => φ (x + v)) 0 s := fun x hx => by
    rw [extDeriv_comp_add_right]
    exact hclosed hx
  obtain ⟨η, hη, hdη⟩ := exists_primitive_of_convex hs hcs h0 hφs hcl
  have hmem : ∀ x ∈ V, x + -v ∈ s := fun x hx => by simpa [s] using hx
  refine ⟨fun x => η (x + -v), hη.comp (contDiff_id.add contDiff_const).contDiffOn hmem,
    fun x hx => ?_⟩
  rw [extDeriv_comp_add_right, hdη (hmem x hx)]
  simp

/-- A smooth function (a `0`-form) whose exterior derivative vanishes on an open convex set is
constant there. -/
theorem eq_of_extDeriv_eq_zero_of_convex {V : Set E} (hV : IsOpen V) (hc : Convex ℝ V)
    {α : E → E [⋀^Fin 0]→L[ℝ] F} (hα : ContDiffOn ℝ ∞ α V) (hd : EqOn (extDeriv α) 0 V)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) : α x = α y := by
  let f : E → F := fun z => α z Fin.elim0
  have hαf : α = fun z => constOfIsEmpty ℝ E (Fin 0) (f z) := by
    funext z
    ext u
    rw [Subsingleton.elim u Fin.elim0]
    rfl
  have hf : ContDiffOn ℝ ∞ f V :=
    (ContinuousAlternatingMap.apply ℝ E F Fin.elim0).contDiff.comp_contDiffOn hα
  have hzero : V.EqOn (fderiv ℝ f) 0 := by
    intro z hz
    have h := hd hz
    rw [hαf, extDeriv_constOfIsEmpty] at h
    ext w
    have h' := congrArg (fun T : E [⋀^Fin 1]→L[ℝ] F => T (fun _ => w)) h
    simpa using h'
  have hc' : f x = f y :=
    hV.is_const_of_fderiv_eq_zero hc.isPreconnected (hf.differentiableOn (by simp)) hzero hx hy
  rw [hαf]
  simp only [hc']

end ExtDeriv

/-! ## The Čech–de Rham double complex of an open cover -/

section DoubleComplex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type v} {U : S → Set E}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Čech differential of a cochain of functions smooth on the common parts is smooth on the
common parts. -/
theorem contDiffOn_cechTupleDifferential {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {a : (Fin (n + 1) → S) → E → G} (ha : ∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ))
    (τ : Fin (n + 2) → S) :
    ContDiffOn ℝ ∞ (cechTupleDifferential (E → G) a τ) (cechInter U τ) := by
  have he : cechTupleDifferential (E → G) a τ =
      fun x => ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • a (fun i => τ (j.succAbove i)) x :=
    funext (cechTupleDifferential_apply_apply a τ)
  rw [he]
  exact ContDiffOn.sum fun j _ => ((ha _).mono (cechInter_subset_face U τ j)).const_smul _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The Čech differential respects agreement on the common parts. -/
theorem cechTupleDifferential_eqOn {G : Type*} [AddCommGroup G] {n : ℕ}
    {a b : (Fin (n + 1) → S) → E → G} (h : ∀ τ, EqOn (a τ) (b τ) (cechInter U τ))
    (τ : Fin (n + 2) → S) :
    EqOn (cechTupleDifferential (E → G) a τ) (cechTupleDifferential (E → G) b τ)
      (cechInter U τ) := by
  intro x hx
  rw [cechTupleDifferential_apply_apply, cechTupleDifferential_apply_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h _ (cechInter_subset_face U τ j hx)]

/-- The exterior derivative commutes with the Čech differential on the common parts. -/
theorem extDeriv_cechTupleDifferential (hU : ∀ s, IsOpen (U s)) {k n : ℕ}
    {a : (Fin (n + 1) → S) → E → E [⋀^Fin k]→L[ℝ] F}
    (ha : ∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ)) (τ : Fin (n + 2) → S) :
    EqOn (extDeriv (cechTupleDifferential (E → E [⋀^Fin k]→L[ℝ] F) a τ))
      (cechTupleDifferential (E → E [⋀^Fin (k + 1)]→L[ℝ] F) (fun σ => extDeriv (a σ)) τ)
      (cechInter U τ) := by
  intro x hx
  have he : cechTupleDifferential (E → E [⋀^Fin k]→L[ℝ] F) a τ =
      fun y => ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • a (fun i => τ (j.succAbove i)) y :=
    funext (cechTupleDifferential_apply_apply a τ)
  rw [he, cechTupleDifferential_apply_apply]
  refine extDeriv_sum_zsmul _ fun j => ?_
  exact ((ha _).differentiableOn (by simp)).differentiableAt
    ((isOpen_cechInter hU _).mem_nhds (cechInter_subset_face U τ j hx))

/-- A Čech `0`-cocycle of closed forms glues to a closed form on the union. -/
theorem SmoothCoverPartition.extDeriv_glue (P : SmoothCoverPartition U)
    (hU : ∀ s, IsOpen (U s)) {k : ℕ} {a : (Fin 1 → S) → E → E [⋀^Fin k]→L[ℝ] F}
    (hδ : ∀ τ, EqOn (cechTupleDifferential _ a τ) 0 (cechInter U τ))
    (hd : ∀ τ, EqOn (extDeriv (a τ)) 0 (cechInter U τ)) :
    EqOn (extDeriv (P.glue a)) 0 (⋃ s, U s) := by
  intro x hx
  obtain ⟨s, hs⟩ := mem_iUnion.1 hx
  have hxs : x ∈ cechInter U (fun _ : Fin 1 => s) := by
    rw [cechInter_const_one]
    exact hs
  rw [extDeriv_eq_of_eqOn (isOpen_cechInter hU _) (P.glue_eqOn hδ _) hxs]
  exact hd _ hxs

/-- The row step of the zig-zag. Assume that in Čech degree `n` every Čech cocycle of closed
`(k + 1)`-forms is the exterior derivative of a Čech cocycle of `k`-forms. Then a Čech cocycle
`a` of closed `k`-forms in Čech degree `n + 1` is the Čech differential of a cochain `b` of
closed `k`-forms. -/
theorem exists_cechRowPrimitive (hU : ∀ s, IsOpen (U s)) (P : SmoothCoverPartition U) {n : ℕ}
    {k : ℕ}
    (hA : ∀ a : (Fin (n + 1) → S) → E → E [⋀^Fin (k + 1)]→L[ℝ] F,
      (∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ)) →
      (∀ τ, EqOn (cechTupleDifferential _ a τ) 0 (cechInter U τ)) →
      (∀ τ, EqOn (extDeriv (a τ)) 0 (cechInter U τ)) →
      ∃ e : (Fin (n + 1) → S) → E → E [⋀^Fin k]→L[ℝ] F,
        (∀ τ, ContDiffOn ℝ ∞ (e τ) (cechInter U τ)) ∧
        (∀ τ, EqOn (cechTupleDifferential _ e τ) 0 (cechInter U τ)) ∧
        ∀ τ, EqOn (extDeriv (e τ)) (a τ) (cechInter U τ))
    (a : (Fin (n + 2) → S) → E → E [⋀^Fin k]→L[ℝ] F)
    (ha : ∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ))
    (hδ : ∀ τ, EqOn (cechTupleDifferential _ a τ) 0 (cechInter U τ))
    (hd : ∀ τ, EqOn (extDeriv (a τ)) 0 (cechInter U τ)) :
    ∃ b : (Fin (n + 1) → S) → E → E [⋀^Fin k]→L[ℝ] F,
      (∀ τ, ContDiffOn ℝ ∞ (b τ) (cechInter U τ)) ∧
      (∀ τ, EqOn (extDeriv (b τ)) 0 (cechInter U τ)) ∧
      ∀ τ, EqOn (cechTupleDifferential _ b τ) (a τ) (cechInter U τ) := by
  have ha' : ∀ τ, ContDiffOn ℝ ∞ (P.homotopy a τ) (cechInter U τ) :=
    P.contDiffOn_homotopy hU ha
  have hδa' := P.cechTupleDifferential_homotopy hδ
  generalize P.homotopy a = a' at ha' hδa'
  have hd' : ∀ τ, ContDiffOn ℝ ∞ (extDeriv (a' τ)) (cechInter U τ) :=
    fun τ => contDiffOn_extDeriv (isOpen_cechInter hU τ) (ha' τ)
  have hδd' : ∀ τ, EqOn (cechTupleDifferential _ (fun σ => extDeriv (a' σ)) τ) 0
      (cechInter U τ) := by
    intro τ x hx
    rw [← extDeriv_cechTupleDifferential hU ha' τ hx,
      extDeriv_eq_of_eqOn (isOpen_cechInter hU τ) (hδa' τ) hx]
    exact hd τ hx
  have hdd' : ∀ τ, EqOn (extDeriv (extDeriv (a' τ))) 0 (cechInter U τ) :=
    fun τ => extDeriv_extDeriv_eqOn (isOpen_cechInter hU τ) (ha' τ)
  obtain ⟨e', he', hδe', hde'⟩ := hA (fun σ => extDeriv (a' σ)) hd' hδd' hdd'
  refine ⟨a' - e', fun τ => (ha' τ).sub (he' τ), fun τ x hx => ?_, fun τ x hx => ?_⟩
  · have hV := (isOpen_cechInter hU τ).mem_nhds hx
    show extDeriv (a' τ - e' τ) x = 0
    rw [extDeriv_sub (((ha' τ).differentiableOn (by simp)).differentiableAt hV)
      (((he' τ).differentiableOn (by simp)).differentiableAt hV), hde' τ hx]
    exact sub_self _
  · rw [cechTupleDifferential_sub, Pi.sub_apply, Pi.sub_apply, hδa' τ hx, hδe' τ hx,
      Pi.zero_apply, sub_zero]

/-- A Čech `0`-cocycle of smooth functions with vanishing exterior derivative, for an open cover
of a convex set, is the restriction of a single constant. -/
theorem exists_const_of_cechZero (hU : ∀ s, IsOpen (U s)) (hX : Convex ℝ (⋃ s, U s))
    (P : SmoothCoverPartition U) (a : (Fin 1 → S) → E → E [⋀^Fin 0]→L[ℝ] F)
    (ha : ∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ))
    (hδ : ∀ τ, EqOn (cechTupleDifferential _ a τ) 0 (cechInter U τ))
    (hd : ∀ τ, EqOn (extDeriv (a τ)) 0 (cechInter U τ)) :
    ∃ w : E [⋀^Fin 0]→L[ℝ] F, ∀ τ, EqOn (a τ) (fun _ => w) (cechInter U τ) := by
  rcases (⋃ s, U s).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · refine ⟨0, fun τ x hx => ?_⟩
    have h := cechInter_subset_iUnion U τ hx
    rw [he] at h
    exact h.elim
  · refine ⟨P.glue a x₀, fun τ x hx => ?_⟩
    rw [← P.glue_eqOn hδ τ hx]
    exact eq_of_extDeriv_eq_zero_of_convex (isOpen_iUnion hU) hX (P.contDiffOn_glue hU ha)
      (P.extDeriv_glue hU hδ hd) (cechInter_subset_iUnion U τ hx) hx₀

variable [CompleteSpace F]

/-- A Čech cocycle of closed smooth `(k + 1)`-forms of a convex open cover of a convex set is
the exterior derivative of a Čech cocycle of smooth `k`-forms. -/
theorem exists_cechPrimitive (hU : ∀ s, IsOpen (U s)) (hc : ∀ s, Convex ℝ (U s))
    (hX : Convex ℝ (⋃ s, U s)) (P : SmoothCoverPartition U) (n : ℕ) :
    ∀ (k : ℕ) (a : (Fin (n + 1) → S) → E → E [⋀^Fin (k + 1)]→L[ℝ] F),
      (∀ τ, ContDiffOn ℝ ∞ (a τ) (cechInter U τ)) →
      (∀ τ, EqOn (cechTupleDifferential _ a τ) 0 (cechInter U τ)) →
      (∀ τ, EqOn (extDeriv (a τ)) 0 (cechInter U τ)) →
      ∃ e : (Fin (n + 1) → S) → E → E [⋀^Fin k]→L[ℝ] F,
        (∀ τ, ContDiffOn ℝ ∞ (e τ) (cechInter U τ)) ∧
        (∀ τ, EqOn (cechTupleDifferential _ e τ) 0 (cechInter U τ)) ∧
        ∀ τ, EqOn (extDeriv (e τ)) (a τ) (cechInter U τ) := by
  induction n with
  | zero =>
    intro k a ha hδ hd
    obtain ⟨θ, hθ, hdθ⟩ := exists_primitive_of_convex_open (isOpen_iUnion hU) hX
      (P.contDiffOn_glue hU ha) (P.extDeriv_glue hU hδ hd)
    refine ⟨fun _ => θ, fun τ => hθ.mono (cechInter_subset_iUnion U τ), fun τ x _ => ?_,
      fun τ x hx => ?_⟩
    · simp [cechTupleDifferential, Fin.sum_univ_two]
    · rw [hdθ (cechInter_subset_iUnion U τ hx), P.glue_eqOn hδ τ hx]
  | succ n ih =>
    intro k a ha hδ hd
    obtain ⟨g, hg, hdg, hδg⟩ := exists_cechRowPrimitive hU P (ih (k + 1)) a ha hδ hd
    have hf : ∀ τ, ∃ f : E → E [⋀^Fin k]→L[ℝ] F,
        ContDiffOn ℝ ∞ f (cechInter U τ) ∧ EqOn (extDeriv f) (g τ) (cechInter U τ) :=
      fun τ => exists_primitive_of_convex_open (isOpen_cechInter hU τ) (convex_cechInter hc τ)
        (hg τ) (hdg τ)
    choose f hf hdf using hf
    refine ⟨cechTupleDifferential _ f, contDiffOn_cechTupleDifferential hf, fun τ x _ => ?_,
      fun τ x hx => ?_⟩
    · rw [cechTupleDifferential_cechTupleDifferential]
      rfl
    · rw [extDeriv_cechTupleDifferential hU hf τ hx, cechTupleDifferential_eqOn hdf τ hx,
        hδg τ hx]

end DoubleComplex

/-! ## Constant coefficients -/

section Constant

variable {X : Type u} {S : Type v} {U : S → Set X}

open scoped Classical in
/-- A cochain on the ordered nerve, extended by zero to all tuples of indices. -/
def cechExtendByZero (U : S → Set X) {G : Type w} [Zero G] {p : ℕ}
    (c : CechSimplex U p → G) : (Fin (p + 1) → S) → G :=
  fun τ => if h : (⋂ i, U (τ i)).Nonempty then c ⟨τ, h⟩ else 0

theorem cechExtendByZero_of_nonempty {G : Type w} [Zero G] {p : ℕ}
    (c : CechSimplex U p → G) (τ : Fin (p + 1) → S) (h : (⋂ i, U (τ i)).Nonempty) :
    cechExtendByZero U c τ = c ⟨τ, h⟩ := by
  classical
  rw [cechExtendByZero]
  convert dite_eq_left h

/-- On the tuples of the nerve, the extension by zero intertwines the two Čech differentials. -/
theorem cechTupleDifferential_cechExtendByZero {G : Type w} [AddCommGroup G] {p : ℕ}
    (c : CechSimplex U p → G) (σ : CechSimplex U (p + 1)) :
    cechTupleDifferential G (cechExtendByZero U c) σ.1 = cechDifferential U G p c σ := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cechExtendByZero_of_nonempty c (fun i => σ.1 (j.succAbove i)) (σ.face j).2]
  rfl

end Constant

/-- **Exactness of the Čech complex of a convex open cover.** For a family of open convex subsets
of a finite-dimensional real normed space with convex union, the augmented ordered Čech complex
with coefficients in a finite-dimensional real vector space is exact. -/
theorem convexCoverCechExact : ConvexCoverCechExactStatement.{u, v, w} := by
  intro E _ _ _ S U hU hc hX W _ _ _
  obtain ⟨P⟩ := nonempty_smoothCoverPartition (S := S) hU
  let F := Fin (Module.finrank ℝ W) → ℝ
  -- `W` as the constant `0`-forms with values in `F`
  let Φ : W ≃ₗ[ℝ] (E [⋀^Fin 0]→L[ℝ] F) :=
    (Module.finBasis ℝ W).equivFun.trans (constOfIsEmptyLIE ℝ E F (Fin 0)).toLinearEquiv
  have hsmooth : ∀ {p : ℕ} (c : CechSimplex U p → W) (τ : Fin (p + 1) → S),
      ContDiffOn ℝ ∞ (fun _ : E => Φ (cechExtendByZero U c τ)) (cechInter U τ) :=
    fun _ _ => contDiffOn_const
  have hD : ∀ {p : ℕ} (c : CechSimplex U p → W) (τ : Fin (p + 1) → S),
      EqOn (extDeriv fun _ : E => Φ (cechExtendByZero U c τ)) 0 (cechInter U τ) :=
    fun _ _ x _ => extDeriv_const _ x
  have hδ : ∀ {p : ℕ} (c : CechSimplex U p → W), cechDifferential U W p c = 0 →
      ∀ τ : Fin (p + 2) → S, EqOn (cechTupleDifferential _
        (fun σ (_ : E) => Φ (cechExtendByZero U c σ)) τ) 0 (cechInter U τ) := by
    intro p c hc0 τ x hx
    have hne : (⋂ i, U (τ i)).Nonempty := ⟨x, mem_iInter.2 (mem_cechInter.1 hx)⟩
    have key : Φ (cechTupleDifferential W (cechExtendByZero U c) τ) = 0 := by
      have h := cechTupleDifferential_cechExtendByZero c (⟨τ, hne⟩ : CechSimplex U (p + 1))
      rw [hc0] at h
      rw [show cechTupleDifferential W (cechExtendByZero U c) τ = 0 from h, _root_.map_zero]
    rw [cechTupleDifferential, _root_.map_sum] at key
    simp_rw [map_zsmul] at key
    rw [cechTupleDifferential_apply_apply, Pi.zero_apply]
    exact key
  refine ⟨fun c hc0 => ?_, fun p c hcp => ?_⟩
  · obtain ⟨w, hw⟩ := exists_const_of_cechZero hU hX P _ (hsmooth c) (hδ c hc0) (hD c)
    refine ⟨Φ.symm w, fun σ => ?_⟩
    obtain ⟨x, hx⟩ := σ.2
    have h1 : Φ (cechExtendByZero U c σ.1) = w := hw σ.1 hx
    rw [cechExtendByZero_of_nonempty c σ.1 ⟨x, hx⟩] at h1
    rw [← h1, LinearEquiv.symm_apply_apply]
    rfl
  · obtain ⟨b, hb, hdb, hδb⟩ := exists_cechRowPrimitive hU P
      (exists_cechPrimitive hU hc hX P p 0) _ (hsmooth c) (hδ c hcp) (hD c)
    refine ⟨fun σ => Φ.symm (b σ.1 σ.2.some), ?_⟩
    funext σ
    have hx : σ.2.some ∈ cechInter U σ.1 := σ.2.some_mem
    have key := hδb σ.1 hx
    rw [cechTupleDifferential_apply_apply, cechExtendByZero_of_nonempty c σ.1 σ.2] at key
    have hface : ∀ j : Fin (p + 2),
        b (σ.face j).1 (σ.face j).2.some = b (fun i => σ.1 (j.succAbove i)) σ.2.some :=
      fun j => eq_of_extDeriv_eq_zero_of_convex (isOpen_cechInter hU _) (convex_cechInter hc _)
        (hb _) (hdb _) (σ.face j).2.some_mem (cechInter_subset_face U σ.1 j hx)
    calc ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • Φ.symm (b (σ.face j).1 (σ.face j).2.some)
        = Φ.symm (∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
            b (fun i => σ.1 (j.succAbove i)) σ.2.some) := by
          rw [_root_.map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, hface j]
      _ = c σ := by
          rw [key]
          exact LinearEquiv.symm_apply_apply Φ (c σ)

end Langlands.Analysis
