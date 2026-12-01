import Langlands.AlgebraicGeometry.AffineCechDeRhamCupOne
import Langlands.AlgebraicGeometry.AffineCechDeRhamH2

/-! # Closure of the cup of two degree-one cocycles -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms LocalPullbacks

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X)

private abbrev edge {n : ℕ} (i j : Fin n) : Fin 2 → Fin n := ![i, j]

private lemma face₀_eq : (0 : Fin 3).succAbove = edge 1 2 := by
  funext i
  fin_cases i <;> rfl

private lemma face₁_eq : (1 : Fin 3).succAbove = edge 0 2 := by
  funext i
  fin_cases i <;> rfl

private lemma face₂_eq : (2 : Fin 3).succAbove = edge 0 1 := by
  funext i
  fin_cases i <;> rfl

private abbrev edgeFunction (a : Cochains U (functions f) 1) {q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (i j : Fin (q + 1)) : tupleSections f U τ :=
  restrictCochain (functions f) a τ (edge i j)

private abbrev vertexForm (a : Cochains U (oneForms f) 0) {q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (i : Fin (q + 1)) : Ω[(tupleSections f U τ)⁄R] :=
  restrictCochain (oneForms f) a τ (vertex i)

private lemma edgeFunction_restrict (a : Cochains U (functions f) 1) {q r : ℕ}
    (τ : Fin (r + 1) → U.I₀) (θ : Fin (q + 1) → Fin (r + 1)) (i j : Fin (q + 1)) :
    restrictSections f U τ θ (edgeFunction f U a (τ ∘ θ) i j) =
      edgeFunction f U a τ (θ i) (θ j) := by
  have h : θ ∘ edge i j = edge (θ i) (θ j) := by
    funext k
    fin_cases k <;> rfl
  have hh := restrictCochain_restrict (functions f) a τ θ (edge i j)
  rwa [h] at hh

private lemma edgeFunction_cocycle (a : cocycles f U) {q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (i j k : Fin (q + 1)) :
    edgeFunction f U a.val.1 τ i k = edgeFunction f U a.val.1 τ i j + edgeFunction f U a.val.1 τ j k := by
  let θ : Fin 3 → Fin (q + 1) := ![i, j, k]
  have h := congrFun (LocalPullbacks.cocycle_conditions a).1 (τ ∘ θ)
  rw [cechD_one_apply, face₀_eq, face₁_eq, face₂_eq] at h
  have hr := congrArg (restrictSections f U τ θ) h
  change restrictSections f U τ θ (edgeFunction f U a.val.1 (τ ∘ θ) 1 2 -
      edgeFunction f U a.val.1 (τ ∘ θ) 0 2 + edgeFunction f U a.val.1 (τ ∘ θ) 0 1) =
    restrictSections f U τ θ 0 at hr
  simp only [map_add, map_sub, map_zero, edgeFunction_restrict] at hr
  change edgeFunction f U a.val.1 τ j k - edgeFunction f U a.val.1 τ i k + edgeFunction f U a.val.1 τ i j = 0 at hr
  linear_combination -hr

private lemma dZero_edgeFunction (a : cocycles f U) {q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (i j : Fin (q + 1)) :
    dZero R _ (edgeFunction f U a.val.1 τ i j) = vertexForm f U a.val.2 τ j - vertexForm f U a.val.2 τ i := by
  let θ := edge i j
  have h := congrFun (LocalPullbacks.cocycle_conditions a).2.1 (τ ∘ θ)
  rw [cechD_zero_apply] at h
  let r := restrictSections f U τ θ
  have hr := congrArg (mapOne r) h
  change mapOne r (vertexForm f U a.val.2 (τ ∘ θ) 1 - vertexForm f U a.val.2 (τ ∘ θ) 0) =
    mapOne r (dZero R _ (a.val.1 (τ ∘ θ))) at hr
  have hd : mapOne r (dZero R _ (a.val.1 (τ ∘ θ))) = dZero R _ (edgeFunction f U a.val.1 τ i j) :=
    mapOne_d r _
  rw [map_sub, hd, restrictOne_vertex, restrictOne_vertex] at hr
  exact hr.symm

private lemma dOne_vertexForm (a : cocycles f U) {q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (i : Fin (q + 1)) : dOne R _ (vertexForm f U a.val.2 τ i) = 0 := by
  change dOne R _ (mapOne (restrictSections f U τ (vertex i)) (a.val.2 (τ ∘ vertex i))) = 0
  rw [dOne_natural, show dOne R _ (a.val.2 (τ ∘ vertex i)) = 0 from
    congrFun (LocalPullbacks.cocycle_conditions a).2.2 _, map_zero]

private lemma cup_functions_apply (a b : C1 f U) (τ : Fin 3 → U.I₀) :
    ((cupOneCochain f U a b).1 τ : tupleSections f U τ) =
      edgeFunction f U a.1 τ 0 1 * edgeFunction f U b.1 τ 1 2 := by
  let x : tupleSections f U τ := restrictCochain (functions f) a.1 τ (2 : Fin 3).succAbove
  let y : tupleSections f U τ := restrictCochain (functions f) b.1 τ (0 : Fin 3).succAbove
  change x * y = _
  dsimp only [x, y]
  rw [face₂_eq, face₀_eq]

private lemma restrict_cup_functions (a b : C1 f U) {q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin 3 → Fin (q + 1)) :
    (restrictCochain (functions f) (cupOneCochain f U a b).1 τ θ : tupleSections f U τ) =
      edgeFunction f U a.1 τ (θ 0) (θ 1) * edgeFunction f U b.1 τ (θ 1) (θ 2) := by
  change restrictSections f U τ θ ((cupOneCochain f U a b).1 (τ ∘ θ)) = _
  rw [cup_functions_apply, map_mul, edgeFunction_restrict, edgeFunction_restrict]

private lemma restrict_cup_oneForms (a b : C1 f U) {q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin 2 → Fin (q + 1)) :
    (restrictCochain (oneForms f) (cupOneCochain f U a b).2.1 τ θ : Ω[(tupleSections f U τ)⁄R]) =
      edgeFunction f U a.1 τ (θ 0) (θ 1) • vertexForm f U b.2 τ (θ 1) -
      edgeFunction f U b.1 τ (θ 0) (θ 1) • vertexForm f U a.2 τ (θ 0) := by
  let r := restrictSections f U τ θ
  let x : tupleSections f U (τ ∘ θ) := a.1 (τ ∘ θ)
  let y : tupleSections f U (τ ∘ θ) := b.1 (τ ∘ θ)
  change mapOne r (x • vertexForm f U b.2 (τ ∘ θ) 1 - y • vertexForm f U a.2 (τ ∘ θ) 0) = _
  rw [map_sub, (mapOne r).map_smulₛₗ, (mapOne r).map_smulₛₗ, restrictOne_vertex, restrictOne_vertex]
  have hθ : θ = edge (θ 0) (θ 1) := by
    funext i
    fin_cases i <;> rfl
  have hx : r.toRingHom x = edgeFunction f U a.1 τ (θ 0) (θ 1) :=
    congrArg (fun ψ : Fin 2 → Fin (q + 1) => (show tupleSections f U τ from restrictCochain (functions f) a.1 τ ψ)) hθ
  have hy : r.toRingHom y = edgeFunction f U b.1 τ (θ 0) (θ 1) :=
    congrArg (fun ψ : Fin 2 → Fin (q + 1) => (show tupleSections f U τ from restrictCochain (functions f) b.1 τ ψ)) hθ
  rw [hx, hy]

private lemma cup_closed_functions (a b : cocycles f U) :
    cechD U (functions f) 2 (cupOneCochain f U a.val b.val).1 = 0 := by
  funext τ
  rw [cechD_apply, Fin.sum_univ_four]
  let c := (cupOneCochain f U a.val b.val).1
  change (1 : ℤ) • restrictCochain (functions f) c τ (0 : Fin 4).succAbove +
    (-1 : ℤ) • restrictCochain (functions f) c τ (1 : Fin 4).succAbove +
    (1 : ℤ) • restrictCochain (functions f) c τ (2 : Fin 4).succAbove +
    (-1 : ℤ) • restrictCochain (functions f) c τ (3 : Fin 4).succAbove = 0
  simp only [one_smul, neg_one_smul, c, restrict_cup_functions]
  let x := edgeFunction f U a.val.1 τ
  let y := edgeFunction f U b.val.1 τ
  change x 1 2 * y 2 3 + -(x 0 2 * y 2 3) + x 0 1 * y 1 3 + -(x 0 1 * y 1 2) = 0
  rw [show x 0 2 = x 0 1 + x 1 2 from edgeFunction_cocycle f U a τ 0 1 2,
    show y 1 3 = y 1 2 + y 2 3 from edgeFunction_cocycle f U b τ 1 2 3]
  ring

private lemma cup_closed_oneForms (a b : cocycles f U) :
    cechD U (oneForms f) 1 (cupOneCochain f U a.val b.val).2.1 +
      cochainMap U (exteriorD0 f) 2 (cupOneCochain f U a.val b.val).1 = 0 := by
  funext τ
  change cechD U (oneForms f) 1 (cupOneCochain f U a.val b.val).2.1 τ +
    cochainMap U (exteriorD0 f) 2 (cupOneCochain f U a.val b.val).1 τ = 0
  rw [cechD_one_apply, restrict_cup_oneForms, restrict_cup_oneForms, restrict_cup_oneForms]
  let x := edgeFunction f U a.val.1 τ
  let y := edgeFunction f U b.val.1 τ
  let α := vertexForm f U a.val.2 τ
  let β := vertexForm f U b.val.2 τ
  change (x 1 2 • β 2 - y 1 2 • α 1) - (x 0 2 • β 2 - y 0 2 • α 0) +
    (x 0 1 • β 1 - y 0 1 • α 0) + dZero R (tupleSections f U τ) ((cupOneCochain f U a.val b.val).1 τ) = 0
  rw [cup_functions_apply, show x 0 2 = x 0 1 + x 1 2 from edgeFunction_cocycle f U a τ 0 1 2,
    show y 0 2 = y 0 1 + y 1 2 from edgeFunction_cocycle f U b τ 0 1 2]
  change _ + KaehlerDifferential.D R _ (x 0 1 * y 1 2) = 0
  rw [Derivation.leibniz]
  change _ + (x 0 1 • dZero R _ (y 1 2) + y 1 2 • dZero R _ (x 0 1)) = 0
  rw [show dZero R _ (y 1 2) = β 2 - β 1 from dZero_edgeFunction f U b τ 1 2,
    show dZero R _ (x 0 1) = α 1 - α 0 from dZero_edgeFunction f U a τ 0 1]
  simp only [add_smul, smul_sub]
  abel

private lemma cup_closed_twoForms (a b : cocycles f U) :
    cechD U (twoForms f) 0 (cupOneCochain f U a.val b.val).2.2 =
      cochainMap U (exteriorD1 f) 1 (cupOneCochain f U a.val b.val).2.1 := by
  funext τ
  rw [cechD_zero_apply]
  let x : tupleSections f U τ := a.val.1 τ
  let y : tupleSections f U τ := b.val.1 τ
  let α := vertexForm f U a.val.2 τ
  let β := vertexForm f U b.val.2 τ
  let r₀ := restrictSections f U τ (vertex 0)
  let r₁ := restrictSections f U τ (vertex 1)
  change mapTwo r₁ (wedge (a.val.2 (τ ∘ vertex 1)) (b.val.2 (τ ∘ vertex 1))) -
    mapTwo r₀ (wedge (a.val.2 (τ ∘ vertex 0)) (b.val.2 (τ ∘ vertex 0))) =
    dOne R _ (x • β 1 - y • α 0)
  rw [mapTwo_wedge, mapTwo_wedge, map_sub, dOne_smul, dOne_smul,
    show dOne R _ (β 1) = 0 from dOne_vertexForm f U b τ 1,
    show dOne R _ (α 0) = 0 from dOne_vertexForm f U a τ 0, smul_zero, smul_zero, add_zero, add_zero]
  have hx : dZero R _ x = α 1 - α 0 := by
    have h := congrFun (LocalPullbacks.cocycle_conditions a).2.1 τ
    rw [cechD_zero_apply] at h
    exact h.symm
  have hy : dZero R _ y = β 1 - β 0 := by
    have h := congrFun (LocalPullbacks.cocycle_conditions b).2.1 τ
    rw [cechD_zero_apply] at h
    exact h.symm
  have hw₁ : wedge (α 1 - α 0) (β 1) = wedge (α 1) (β 1) - wedge (α 0) (β 1) := by
    apply eq_sub_of_add_eq
    rw [← wedge_add_left, sub_add_cancel]
  have hw₂ : wedge (β 1 - β 0) (α 0) = wedge (β 1) (α 0) - wedge (β 0) (α 0) := by
    apply eq_sub_of_add_eq
    rw [← wedge_add_left, sub_add_cancel]
  change wedge (α 1) (β 1) - wedge (α 0) (β 0) = wedge (dZero R _ x) (β 1) - wedge (dZero R _ y) (α 0)
  rw [hx, hy, hw₁, hw₂, wedge_swap (α 0) (β 1), wedge_swap (α 0) (β 0)]
  abel

/-- The total cup of two degree-one cocycles is a degree-two cocycle. -/
theorem cupOneCochain_mem_cocyclesTwo (a b : cocycles f U) :
    cupOneCochain f U a.val b.val ∈ cocyclesTwo f U := by
  refine (mem_cocyclesTwo_iff f U _).mpr
    ⟨cup_closed_functions f U a b, cup_closed_oneForms f U a b, cup_closed_twoForms f U a b, ?_⟩
  funext τ
  change dTwo R _ (wedge (a.val.2 τ) (b.val.2 τ)) = 0
  rw [dTwo_wedge,
    show dOne R _ (a.val.2 τ) = 0 from congrFun (LocalPullbacks.cocycle_conditions a).2.2 τ,
    show dOne R _ (b.val.2 τ) = 0 from congrFun (LocalPullbacks.cocycle_conditions b).2.2 τ,
    map_zero, map_zero, sub_zero]

private abbrev pairFunction (a : Cochains U (functions f) 1) (τ : Fin 2 → U.I₀) : tupleSections f U τ := a τ

private lemma restrict_pairFunction (a : Cochains U (functions f) 1) {q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (θ : Fin 2 → Fin (q + 1)) :
    restrictSections f U τ θ (pairFunction f U a (τ ∘ θ)) = edgeFunction f U a τ (θ 0) (θ 1) := by
  have hθ : θ = edge (θ 0) (θ 1) := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun ψ : Fin 2 → Fin (q + 1) =>
    (show tupleSections f U τ from restrictCochain (functions f) a τ ψ)) hθ

private def swapPrimitive (a b : C1 f U) : C1 f U :=
  (fun τ => -(pairFunction f U a.1 τ * pairFunction f U b.1 τ), 0)

private lemma restrict_swapPrimitive (a b : C1 f U) {q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin 2 → Fin (q + 1)) :
    (restrictCochain (functions f) (swapPrimitive f U a b).1 τ θ : tupleSections f U τ) =
      -(edgeFunction f U a.1 τ (θ 0) (θ 1) * edgeFunction f U b.1 τ (θ 0) (θ 1)) := by
  change restrictSections f U τ θ (-(pairFunction f U a.1 (τ ∘ θ) * pairFunction f U b.1 (τ ∘ θ))) = _
  rw [map_neg, map_mul, restrict_pairFunction, restrict_pairFunction]

/-- The cup cochains for two cocycles in opposite order sum to a total boundary. -/
theorem cupOneCochain_add_swap (a b : cocycles f U) :
    cupOneCochain f U a.val b.val + cupOneCochain f U b.val a.val =
      D1 f U (swapPrimitive f U a.val b.val) := by
  refine Prod.ext (funext fun τ => ?_) (Prod.ext (funext fun τ => ?_) (funext fun τ => ?_))
  · change (_ : tupleSections f U τ) = cechD U (functions f) 1 (swapPrimitive f U a.val b.val).1 τ
    have hc : ((cupOneCochain f U a.val b.val + cupOneCochain f U b.val a.val).1 τ : tupleSections f U τ) =
        edgeFunction f U a.val.1 τ 0 1 * edgeFunction f U b.val.1 τ 1 2 +
        edgeFunction f U b.val.1 τ 0 1 * edgeFunction f U a.val.1 τ 1 2 := by
      change ((cupOneCochain f U a.val b.val).1 τ + (cupOneCochain f U b.val a.val).1 τ) = _
      rw [cup_functions_apply, cup_functions_apply]
    rw [hc, cechD_one_apply, restrict_swapPrimitive, restrict_swapPrimitive, restrict_swapPrimitive]
    let x := edgeFunction f U a.val.1 τ
    let y := edgeFunction f U b.val.1 τ
    change x 0 1 * y 1 2 + y 0 1 * x 1 2 = -(x 1 2 * y 1 2) - -(x 0 2 * y 0 2) + -(x 0 1 * y 0 1)
    rw [show x 0 2 = x 0 1 + x 1 2 from edgeFunction_cocycle f U a τ 0 1 2,
      show y 0 2 = y 0 1 + y 1 2 from edgeFunction_cocycle f U b τ 0 1 2]
    ring
  · let x := pairFunction f U a.val.1 τ
    let y := pairFunction f U b.val.1 τ
    let α := vertexForm f U a.val.2 τ
    let β := vertexForm f U b.val.2 τ
    change (x • β 1 - y • α 0) + (y • α 1 - x • β 0) =
      (cechD U (oneForms f) 0 0 - cochainMap U (exteriorD0 f) 1 (swapPrimitive f U a.val b.val).1) τ
    rw [map_zero]
    change _ = 0 - dZero R (tupleSections f U τ) (-(x * y))
    rw [zero_sub, map_neg, neg_neg]
    have hx : dZero R _ x = α 1 - α 0 := by
      have h := congrFun (cocycle_conditions a).2.1 τ
      rw [cechD_zero_apply] at h
      exact h.symm
    have hy : dZero R _ y = β 1 - β 0 := by
      have h := congrFun (cocycle_conditions b).2.1 τ
      rw [cechD_zero_apply] at h
      exact h.symm
    have hxy : dZero R _ (x * y) = x • dZero R _ y + y • dZero R _ x :=
      (KaehlerDifferential.D R _).leibniz x y
    rw [hxy, hx, hy, smul_sub, smul_sub]
    abel
  · change wedge (a.val.2 τ) (b.val.2 τ) + wedge (b.val.2 τ) (a.val.2 τ) = dOne R (tupleSections f U τ) 0
    rw [wedge_swap (a.val.2 τ) (b.val.2 τ), add_neg_cancel, map_zero]

end Langlands.AlgebraicGeometry.AffineCechDeRham
