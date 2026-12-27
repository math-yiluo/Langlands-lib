import Langlands.Endoscopy.SimultaneousTransfer.LeviRows
import Langlands.Endoscopy.SimultaneousTransfer.CompositeRows

/-! # Transport of matching restrictions under changes of coordinates -/
noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Matching

universe u v
set_option autoImplicit false

variable {A B C E A' B' C' E' : Tests.{u,v}}

/-- Row comparisons in both directions for a change of coordinates. The
forward substitution stays inside the new support. The reverse substitution
also acts on forms away from the support of the row. -/
def Identification (m : Matching A B) (n : Matching C E)
    (c : A.Q ≃ₗ[ℂ] C.Q) (r : B.Q ≃ₗ[ℂ] E.Q) : Prop :=
  ∀ k : n.regular, ∃ (j : m.regular) (b : ℂˣ)
    (U : A.Index → C.Index →₀ ℂ) (V : C.Index → A.Index →₀ ℂ),
    (∀ y, E.eval k.val (r y) = (b : ℂ) * B.eval j.val y) ∧
    (∀ i ∈ (m.coeff j).support, ∀ x,
      A.eval i x = Finsupp.linearCombination ℂ C.eval (U i) (c x)) ∧
    (∀ i ∈ (m.coeff j).support, (U i).support ⊆ (n.coeff k).support) ∧
    (∀ i x, C.eval i x = Finsupp.linearCombination ℂ A.eval (V i) (c.symm x)) ∧
    n.coeff k = (b : ℂ) • substitute U (m.coeff j) ∧
    m.coeff j = ((b⁻¹ : ℂˣ) : ℂ) • substitute V (n.coeff k)

variable {m : Matching A B} {n : Matching C E} {c : A.Q ≃ₗ[ℂ] C.Q} {r : B.Q ≃ₗ[ℂ] E.Q}
  {m' : Matching A' B'} {n' : Matching C' E'} {c' : A'.Q ≃ₗ[ℂ] C'.Q} {r' : B'.Q ≃ₗ[ℂ] E'.Q}

/-- Each regular row on the new side is tested. -/
theorem Identification.full (h : m.Identification n c r) : m.FullRestriction n c r := by
  intro k
  obtain ⟨j, b, U, _, hr, hu, _, _, hc, _⟩ := h k
  exact ⟨j, b, U, hr, hu, hc⟩

private theorem subst_eval (x : A.Q) (y : C.Q) (a : A.Index →₀ ℂ) (U : A.Index → C.Index →₀ ℂ)
    (h : ∀ i ∈ a.support, A.eval i x = Finsupp.linearCombination ℂ C.eval (U i) y) :
    Finsupp.linearCombination ℂ A.eval a x =
      Finsupp.linearCombination ℂ C.eval (substitute U a) y := by
  rw [substitute, Finsupp.linearCombination_linearCombination,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [LinearMap.smul_apply, LinearMap.smul_apply, h i hi]

/-- Transport a restriction between two new matchings back to the original
coordinates. The separating set need not contain all regular rows. -/
theorem Identification.transport (h : m.Identification n c r) (h' : m'.Identification n' c' r')
    {u : C.Q ≃ₗ[ℂ] C'.Q} {v : E.Q ≃ₗ[ℂ] E'.Q}
    (ha : n.Restricts n' u.toLinearMap v.toLinearMap) :
    m.Restricts m' (((c.trans u).trans c'.symm).toLinearMap)
      (((r.trans v).trans r'.symm).toLinearMap) := by
  obtain ⟨s, sep, rows⟩ := ha
  choose p b' U' V' ht using h'
  refine ⟨p '' s, ?_, ?_⟩
  · intro x y he
    apply r'.injective
    apply sep
    intro k hk
    rw [(ht k).1, (ht k).1, he _ ⟨k, hk, rfl⟩]
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j, a, w, hv, hw, hn⟩ := rows k hk
    obtain ⟨i, b, U, _, hr, hu, hs, _, hc, _⟩ := h j
    obtain ⟨hr', _, _, hv', _, hc'⟩ := ht k
    let z (t : A.Index) := substitute (V' k) (substitute w (U t))
    refine ⟨i, (((b' k)⁻¹ : ℂˣ) : ℂ) * (a * (b : ℂ)), z, ?_, ?_, ?_⟩
    · intro y
      change B'.eval (p k).val (r'.symm (v (r y))) = _
      have hy := hr' (r'.symm (v (r y)))
      rw [r'.apply_symm_apply] at hy
      rw [mul_assoc, mul_assoc, ← hr, ← hv, LinearEquiv.coe_coe, hy, ← mul_assoc,
        Units.inv_mul, one_mul]
    · intro t ht x
      rw [hu t ht]
      exact (subst_eval (c x) (u (c x)) (U t) w (fun l hl => hw l (hs t ht hl) (c x))).trans
        (subst_eval (u (c x)) _ (substitute w (U t)) (V' k) (fun l _ => hv' l _))
    · rw [hc', hn, hc, map_smul, map_smul, map_smul, smul_smul, smul_smul, mul_assoc]
      simp only [z, substitute, Finsupp.linearCombination_linearCombination]

private theorem permute {I J : Type v} (p : I →₀ ℂ) (q : J →₀ ℂ) (b : ℂ)
    (e : ↥p.support ≃ ↥q.support) (d : ↥p.support → ℂ) (w : I → J →₀ ℂ)
    (hw : ∀ i, w i.val = Finsupp.single (e i).val (d i))
    (hq : ∀ i, q (e i).val = b * (p i.val * d i)) :
    q = b • substitute w p := by
  calc
    q = ∑ j ∈ q.support, Finsupp.single j (q j) := q.sum_single.symm
    _ = b • substitute w p := by
      rw [substitute, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum,
        ← Finset.sum_attach, ← Finset.sum_attach p.support]
      symm
      apply Finset.sum_equiv e (by simp)
      intro i _
      rw [hw, hq, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]

/-- A weighted bijection between the two finite supports for each new row.
The weights can depend on the representatives in that row. -/
structure RowPermutation (m : Matching A B) (n : Matching C E)
    (c : A.Q ≃ₗ[ℂ] C.Q) (r : B.Q ≃ₗ[ℂ] E.Q) where
  row : n.regular → m.regular
  weight : n.regular → ℂˣ
  stable : ∀ k y, E.eval k.val (r y) = (weight k : ℂ) * B.eval (row k).val y
  pair : ∀ k, ↥(m.coeff (row k)).support ≃ ↥(n.coeff k).support
  scale : ∀ k, ↥(m.coeff (row k)).support → ℂˣ
  orbital : ∀ k i x, A.eval i.val x = (scale k i : ℂ) * C.eval (pair k i).val (c x)
  coeff : ∀ k i, n.coeff k (pair k i).val =
    (weight k : ℂ) * (m.coeff (row k) i.val * (scale k i : ℂ))
  outside : ∀ k i, i ∉ (n.coeff k).support → ∃ v : A.Index →₀ ℂ, ∀ x,
    C.eval i x = Finsupp.linearCombination ℂ A.eval v (c.symm x)

/-- Extend the inverse permutation away from each support by the supplied
orbital expansions. -/
theorem RowPermutation.identification (P : m.RowPermutation n c r) : m.Identification n c r := by
  classical
  intro k
  let p := m.coeff (P.row k)
  let q := n.coeff k
  let e := P.pair k
  let d := P.scale k
  let b := P.weight k
  let U (i : A.Index) : C.Index →₀ ℂ :=
    if h : i ∈ p.support then Finsupp.single (e ⟨i, h⟩).val (d ⟨i, h⟩ : ℂ) else 0
  let V (j : C.Index) : A.Index →₀ ℂ :=
    if h : j ∈ q.support then
      Finsupp.single (e.symm ⟨j, h⟩).val (((d (e.symm ⟨j, h⟩))⁻¹ : ℂˣ) : ℂ)
    else (P.outside k j h).choose
  have u (i : ↥p.support) : U i.val = Finsupp.single (e i).val (d i : ℂ) :=
    dite_eq_left i.property
  have v (j : ↥q.support) : V j.val =
      Finsupp.single (e.symm j).val (((d (e.symm j))⁻¹ : ℂˣ) : ℂ) :=
    dite_eq_left j.property
  refine ⟨P.row k, b, U, V, P.stable k, ?_, ?_, ?_,
    permute p q b e (fun i => d i) U u (P.coeff k), ?_⟩
  · intro i hi x
    rw [u ⟨i, hi⟩, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
    exact P.orbital k ⟨i, hi⟩ x
  · intro i hi j hj
    rw [u ⟨i, hi⟩, Finsupp.mem_support_single] at hj
    exact hj.1.symm ▸ (e ⟨i, hi⟩).property
  · intro j x
    by_cases h : j ∈ q.support
    · rw [v ⟨j, h⟩, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
      have a : A.eval (e.symm ⟨j, h⟩).val (c.symm x) =
          (d (e.symm ⟨j, h⟩) : ℂ) * C.eval (e (e.symm ⟨j, h⟩)).val (c (c.symm x)) :=
        P.orbital k _ _
      rw [a, e.apply_symm_apply, c.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul]
    · dsimp only [V]
      rw [dite_eq_right h]
      exact (P.outside k j h).choose_spec x
  · apply permute q p ((b⁻¹ : ℂˣ) : ℂ) e.symm
      (fun j => (((d (e.symm j))⁻¹ : ℂˣ) : ℂ)) V v
    intro j
    have eq : q (e (e.symm j)).val = (b : ℂ) * (p (e.symm j).val * (d (e.symm j) : ℂ)) :=
      P.coeff k _
    rw [e.apply_symm_apply] at eq
    rw [eq, mul_assoc (b : ℂ), mul_assoc, Units.mul_inv, mul_one, ← mul_assoc, Units.inv_mul, one_mul]

/-- Identity comparison, including rows with empty coefficient support. -/
def RowPermutation.refl (m : Matching A B) :
    m.RowPermutation m (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) where
  row := id
  weight _ := 1
  stable := by simp
  pair _ := Equiv.refl _
  scale _ _ := 1
  orbital := by simp
  coeff := by simp
  outside _ i _ := ⟨Finsupp.single i 1, fun x => by simp⟩

end Langlands.Endoscopy.SimultaneousTransfer.Matching
