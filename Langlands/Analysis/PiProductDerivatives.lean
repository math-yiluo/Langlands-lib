import Langlands.Analysis.SmoothIteratedFDerivSymm
import Mathlib.Data.List.NodupEquivFin

/-! # Derivatives in the separate factors of a finite product -/

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

section Directions

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Evaluate an iterated Fréchet derivative on the directions in a list. -/
def iteratedFDerivAlongList (l : List A) (f : A → ℂ) (x : A) : ℂ :=
  iteratedFDeriv ℝ l.length f x l.get

@[simp] theorem iteratedFDerivAlongList_nil (f : A → ℂ) (x : A) :
    iteratedFDerivAlongList [] f x = f x :=
  iteratedFDeriv_zero_apply _

private theorem iteratedFDerivAlongList_cons {f : A → ℂ} {x : A}
    (hf : ContDiffAt ℝ ∞ f x) (v : A) (l : List A) :
    iteratedFDerivAlongList (v :: l) f x =
      fderiv ℝ (iteratedFDerivAlongList l f) x v := by
  have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  exact DifferentiableAt.iteratedFDeriv_succ_apply_left' (m := (v :: l).get) hD

private theorem contDiffOn_iteratedFDerivAlongList {s : Set A} (hs : IsOpen s)
    {f : A → ℂ} (hf : ContDiffOn ℝ ∞ f s) (l : List A) :
    ContDiffOn ℝ ∞ (iteratedFDerivAlongList l f) s :=
  contDiffOn_infty_iteratedLineDeriv hf hs l.get

private theorem iteratedFDerivAlongList_of_enumeration {D : Type*} {n : ℕ}
    (e : Fin n ≃ D) (l : List D) (hn : l.Nodup) (hl : ∀ i, i ∈ l)
    (v : D → A) {f : A → ℂ} {x : A} (hf : ContDiffAt ℝ ∞ f x) :
    iteratedFDerivAlongList (l.map v) f x = iteratedFDeriv ℝ n f x (v ∘ e) := by
  classical
  let d := List.Nodup.getEquivOfForallMemList l hn hl
  let a := ((finCongr (List.length_map (f := v) (as := l))).trans d).trans e.symm
  have hv : (l.map v).get = (v ∘ e) ∘ a := by
    funext j
    simp [a, d, Function.comp_def, List.get_eq_getElem]
  unfold iteratedFDerivAlongList
  rw [hv]
  exact iteratedFDeriv_comp_equiv_of_contDiffAt hf (by simp) a (v ∘ e)

end Directions

section Product

variable {B : Type*} [Fintype B] [DecidableEq B] {E : B → Type*}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  {I : B → Type*}

private def fiberEntry (b : B) (r : Sigma I) : Option (I b) :=
  if h : r.1 = b then some (h ▸ r.2) else none

omit [Fintype B] in
private theorem fiberEntry_eq_some {b : B} {r : Sigma I} {i : I b} :
    fiberEntry b r = some i ↔ r = ⟨b, i⟩ := by
  obtain ⟨c, j⟩ := r
  by_cases h : c = b
  · subst c
    simp [fiberEntry]
  · simp [fiberEntry, h]

private theorem fderiv_pi_product_single (g : ∀ b, E b → ℂ) (x : ∀ b, E b)
    (hg : ∀ b, DifferentiableAt ℝ (g b) (x b)) (b : B) (v : E b) :
    fderiv ℝ (fun y ↦ ∏ c, g c (y c)) x (Pi.single b v) =
      (∏ c ∈ Finset.univ.erase b, g c (x c)) * fderiv ℝ (g b) (x b) v := by
  have hD (c : B) : HasFDerivAt (fun y : ∀ b, E b ↦ g c (y c))
      ((fderiv ℝ (g c) (x c)).comp (ContinuousLinearMap.proj c)) x :=
    (hg c).hasFDerivAt.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := E) c).hasFDerivAt
  rw [fderiv_finsetProd (fun c _ ↦ (hD c).differentiableAt)]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  simp_rw [(hD _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [Pi.single_eq_of_ne hcb]
  · simp

private theorem iteratedFDerivAlongList_pi_product
    {s : ∀ b, Set (E b)} (hs : ∀ b, IsOpen (s b))
    (f : ∀ b, E b → ℂ) (hf : ∀ b, ContDiffOn ℝ ∞ (f b) (s b))
    (v : ∀ b, I b → E b) (l : List (Sigma I)) :
    EqOn
      (iteratedFDerivAlongList (l.map fun r ↦ Pi.single r.1 (v r.1 r.2))
        (fun y ↦ ∏ b, f b (y b)))
      (fun x ↦ ∏ b, iteratedFDerivAlongList ((l.filterMap (fiberEntry b)).map (v b))
        (f b) (x b)) (univ.pi s) := by
  have hS : IsOpen (univ.pi s) := isOpen_set_pi finite_univ (fun b _ ↦ hs b)
  have hF : ContDiffOn ℝ ∞ (fun y ↦ ∏ b, f b (y b)) (univ.pi s) :=
    contDiffOn_prod fun b _ ↦ (hf b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) b).contDiff.contDiffOn
      (fun _ hx ↦ hx b (mem_univ b))
  induction l with
  | nil => intro x _; simp
  | cons r l ih =>
    obtain ⟨b, i⟩ := r
    intro x hx
    let g (c : B) := iteratedFDerivAlongList ((l.filterMap (fiberEntry c)).map (v c)) (f c)
    have hg (c : B) : ContDiffAt ℝ ∞ (g c) (x c) :=
      (contDiffOn_iteratedFDerivAlongList (hs c) (hf c) _).contDiffAt
        ((hs c).mem_nhds (hx c (mem_univ c)))
    have he : iteratedFDerivAlongList (l.map fun r ↦ Pi.single r.1 (v r.1 r.2))
        (fun y ↦ ∏ b, f b (y b)) =ᶠ[𝓝 x] fun y ↦ ∏ c, g c (y c) :=
      Filter.Eventually.mono (hS.mem_nhds hx) (fun _ hy ↦ ih hy)
    simp only [List.map_cons]
    rw [iteratedFDerivAlongList_cons (hF.contDiffAt (hS.mem_nhds hx)),
      he.fderiv_eq, fderiv_pi_product_single g x (fun c ↦ (hg c).differentiableAt (by simp))]
    nth_rw 1 [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    congr 1
    · apply Finset.prod_congr rfl
      intro c hc
      have hbc : b ≠ c := Ne.symm (Finset.mem_erase.mp hc).1
      simp [g, fiberEntry, hbc]
    · simp [g, fiberEntry, iteratedFDerivAlongList_cons
        ((hf b).contDiffAt ((hs b).mem_nhds (hx b (mem_univ b))))]

/-- If each direction is supported in one factor, an iterated derivative of a
product of separate functions is the product of the corresponding derivatives
in the factors. The two sides can use independent enumerations of the directions. -/
theorem iteratedFDeriv_pi_product_of_sigma
    {s : ∀ b, Set (E b)} (hs : ∀ b, IsOpen (s b))
    (f : ∀ b, E b → ℂ) (hf : ∀ b, ContDiffOn ℝ ∞ (f b) (s b))
    (v : ∀ b, I b → E b) {n : ℕ} (e : Fin n ≃ Sigma I)
    {k : B → ℕ} (d : ∀ b, Fin (k b) ≃ I b) {x : ∀ b, E b} (hx : ∀ b, x b ∈ s b) :
    iteratedFDeriv ℝ n (fun y ↦ ∏ b, f b (y b)) x
        (fun j ↦ Pi.single (e j).1 (v (e j).1 (e j).2)) =
      ∏ b, iteratedFDeriv ℝ (k b) (f b) (x b) (v b ∘ d b) := by
  let l := List.ofFn e
  have hn : l.Nodup := List.nodup_ofFn_ofInjective e.injective
  have hl (r : Sigma I) : r ∈ l := (List.mem_ofFn' e r).2 (e.surjective r)
  have hxS : x ∈ univ.pi s := fun b _ ↦ hx b
  have hS : IsOpen (univ.pi s) := isOpen_set_pi finite_univ (fun b _ ↦ hs b)
  have hF : ContDiffAt ℝ ∞ (fun y ↦ ∏ b, f b (y b)) x :=
    (contDiffOn_prod (s := univ.pi s) fun b _ ↦ (hf b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) b).contDiff.contDiffOn
      (fun _ hy ↦ hy b (mem_univ b))).contDiffAt (hS.mem_nhds hxS)
  refine (iteratedFDerivAlongList_of_enumeration e l hn hl
    (fun r ↦ Pi.single r.1 (v r.1 r.2)) hF).symm.trans ?_
  refine (iteratedFDerivAlongList_pi_product hs f hf v l hxS).trans ?_
  apply Finset.prod_congr rfl
  intro b _
  apply iteratedFDerivAlongList_of_enumeration (d b) _ _ _ (v b)
    ((hf b).contDiffAt ((hs b).mem_nhds (hx b)))
  · apply hn.filterMap
    intro r r' i hr hr'
    exact (fiberEntry_eq_some.mp (Option.mem_def.mp hr)).trans
      (fiberEntry_eq_some.mp (Option.mem_def.mp hr')).symm
  · intro i
    exact List.mem_filterMap.2 ⟨⟨b, i⟩, hl _, fiberEntry_eq_some.mpr rfl⟩

end Product

end Langlands.Analysis
