import Langlands.BaseChange.CyclicPrincipalSeriesWeylHeckeAction

/-!
# Weyl image from the finite simple operators

In the evaluation model, the identity section is cyclic under the finite
simple operators. The image of a normalized Weyl intertwiner is therefore
determined by the simple transitions out of its corresponding eigenvector.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesWeylImage

open CyclicFiniteHeckeCommutation CyclicPrincipalSeriesTorusCoordinates
open CyclicPrincipalSeriesWeylEigenvectors CyclicPrincipalSeriesWeylIntertwiner
open CyclicPrincipalSeriesWeylHeckeAction CyclicSteinbergSimpleGenerator
open Langlands.GeneralLinear

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "EndW" => Module.End ℂ (W → ℂ)
local notation "Z" => Fin (m + 1) → ℂˣ

/-- In the compact evaluation coordinates a simple left ascent sends the
delta vector to the delta vector of the next Weyl element. -/
theorem leftSimple_coordinateVector (q : ℂ) {i j : Fin (m + 1)} (hne : i ≠ j) (v : W)
    (hv : v⁻¹ i < v⁻¹ j) :
    leftSimple q i j (coordinateVector v) = coordinateVector (Equiv.swap i j * v) := by
  let s := Equiv.swap i j
  have hs : s * s = 1 := Equiv.swap_mul_self _ _
  have hsv : s * v ≠ v := by
    intro he
    have h1 : s = 1 := mul_right_cancel (he.trans (one_mul v).symm)
    have h := congrArg (fun w : W => w i) h1
    exact hne (by simpa [s] using h.symm)
  funext w
  rw [leftSimple_apply]
  change (if w⁻¹ i < w⁻¹ j then q * coordinateVector v (s * w)
    else coordinateVector v (s * w) + (q - 1) * coordinateVector v w) = coordinateVector (s * v) w
  by_cases hw : w = s * v
  · subst w
    have hn : ¬ (s * v)⁻¹ i < (s * v)⁻¹ j := by
      simpa only [s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] using hv.not_gt
    rw [ite_eq_right hn, ← mul_assoc, hs, one_mul]
    simp [coordinateVector, hsv]
  · have hn : s * w ≠ v := by
      intro he
      apply hw
      rw [← he, ← mul_assoc, hs, one_mul]
    by_cases hwv : w = v
    · subst w
      rw [ite_eq_left hv]
      simp [coordinateVector, hn, hw]
    · simp [coordinateVector, hw, hwv, hn]

/-- To contain the range of a map commuting with the finite simple
operators, a stable submodule need only contain the image of the identity
section. -/
theorem range_le_of_identity (q : ℂ) (R : EndW) (P : Submodule ℂ (W → ℂ))
    (hR : ∀ i j : Fin (m + 1), j.val = i.val + 1 → Commute (leftSimple q i j) R)
    (hP : ∀ i j : Fin (m + 1), j.val = i.val + 1 → ∀ y ∈ P, leftSimple q i j y ∈ P)
    (h₁ : R (coordinateVector 1) ∈ P) :
    LinearMap.range R ≤ P := by
  have hδ (w : W) : R (coordinateVector w) ∈ P := by
    induction w using (measure (permutationInversionCount (m + 1))).wf.induction with
    | h w ih =>
      by_cases hw : w = 1
      · simpa only [hw] using h₁
      obtain ⟨k, hk, hdes⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one
        (show w⁻¹ ≠ 1 by simpa using hw)
      let i : Fin (m + 1) := ⟨k, by omega⟩
      let j : Fin (m + 1) := ⟨k + 1, hk⟩
      let s := Equiv.swap i j
      let u := s * w
      have hij : j.val = i.val + 1 := rfl
      have hlt : i < j := by omega
      have hdes' : w⁻¹ j < w⁻¹ i := hdes
      have hu : u⁻¹ i < u⁻¹ j := by
        simpa only [u, s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right] using hdes'
      have hlen : permutationInversionCount (m + 1) u + 1 = permutationInversionCount (m + 1) w := by
        rw [← permutationInversionCount_inv u, ← permutationInversionCount_inv w]
        simp only [u, s, mul_inv_rev, Equiv.swap_inv]
        exact permutationInversionCount_mul_simpleReflection hij.symm hdes'
      have hu₀ : permutationInversionCount (m + 1) u < permutationInversionCount (m + 1) w := by omega
      have hsw : Equiv.swap i j * u = w := by simp [u, s, ← mul_assoc]
      rw [← hsw, ← leftSimple_coordinateVector q hlt.ne u hu, ← Module.End.mul_apply,
        (hR i j hij).eq.symm, Module.End.mul_apply]
      exact hP i j hij _ (ih u hu₀)
  rintro _ ⟨x, rfl⟩
  have hx : (∑ w, x w • coordinateVector w) = x := by
    funext w
    simp [coordinateVector, Pi.smul_apply, mul_ite]
  have hsum : R x = ∑ w, x w • R (coordinateVector w) := by
    simp_rw [← map_smul]
    rw [← map_sum, hx]
  rw [hsum]
  exact Submodule.sum_mem _ fun w _ => P.smul_mem _ (hδ w)

/-- A set of Weyl indices containing the starting index and closed under
nonzero simple transitions spans the entire image if each other index has
a shorter predecessor in the set. -/
theorem range_eq_span_of_predecessors (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (hq : (b : ℂ) ^ 2 ≠ 1) (hq' : (b : ℂ) ^ 2 + 1 ≠ 0)
    (v : W) (S : Set W) (hv : v ∈ S)
    (hstep : ∀ i j : Fin (m + 1), j.val = i.val + 1 → ∀ w ∈ S,
      simpleCoefficient ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j w ≠ 0 → Equiv.swap i j * w ∈ S)
    (hprev : ∀ w ∈ S, w ≠ v → ∃ (i j : Fin (m + 1)) (u : W),
      j.val = i.val + 1 ∧ u ∈ S ∧ Equiv.swap i j * u = w ∧
      permutationInversionCount (m + 1) u < permutationInversionCount (m + 1) w ∧
      simpleCoefficient ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j u ≠ 0)
    {R : EndW}
    (hR : IsCoordinateIntertwiner b (z ∘ (v⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) v) R) :
    LinearMap.range R = Submodule.span ℂ (weylEigenbasis b z hz hreg '' S) := by
  let e := weylEigenbasis b z hz hreg
  let P := Submodule.span ℂ (e '' S)
  let q := (b : ℂ) ^ 2
  let d := simpleCoefficient q (fun k => (z k : ℂ))
  have hform {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (w : W) :
      leftSimple q i j (e w) = d i j w • e (Equiv.swap i j * w) + (d i j w - 1) • e w :=
    leftSimple_weylEigenbasis b z hz hreg hq hq' hij w
  have he (w : W) (hw : w ∈ S) : e w ∈ P := Submodule.subset_span ⟨w, hw, rfl⟩
  have hbase : R (coordinateVector 1) = e v :=
    eq_weylEigenbasis_of_isWeylEigenvector b z hz hreg hR.isWeylEigenvector
  apply le_antisymm
  · apply range_le_of_identity q R P hR.finite_commutes
    · intro i j hij x hx
      refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ hx
      · obtain ⟨w, hw, rfl⟩ := hy
        rw [hform hij]
        apply P.add_mem _ (P.smul_mem _ (he w hw))
        by_cases hd : d i j w = 0
        · rw [hd, zero_smul]
          exact P.zero_mem
        · exact P.smul_mem _ (he _ (hstep i j hij w hw hd))
      · rw [map_zero]
        exact P.zero_mem
      · intro x y _ _ hx hy
        rw [map_add]
        exact P.add_mem hx hy
      · intro c x _ hx
        rw [map_smul]
        exact P.smul_mem c hx
    · rw [hbase]
      exact he v hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    induction w using (measure (permutationInversionCount (m + 1))).wf.induction with
    | h w ih =>
      by_cases hwv : w = v
      · rw [hwv, ← hbase]
        exact LinearMap.mem_range_self _ _
      obtain ⟨i, j, u, hij, hu, hsu, hlen, hd⟩ := hprev w hw hwv
      have hu' := ih u hlen hu
      have hTu : leftSimple q i j (e u) ∈ LinearMap.range R := by
        obtain ⟨y, hy⟩ := hu'
        refine ⟨leftSimple q i j y, ?_⟩
        rw [← Module.End.mul_apply, (hR.finite_commutes i j hij).eq.symm, Module.End.mul_apply, hy]
      have hsu' : d i j u • e w ∈ LinearMap.range R := by
        have hsub := (LinearMap.range R).sub_mem hTu ((LinearMap.range R).smul_mem (d i j u - 1) hu')
        rwa [hform hij, hsu, add_sub_cancel_right] at hsub
      have hz := (LinearMap.range R).smul_mem (d i j u)⁻¹ hsu'
      rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at hz

end Langlands.BaseChange.CyclicPrincipalSeriesWeylImage

namespace Langlands.BaseChange

open CyclicPrincipalSeriesWeylEigenvectors CyclicPrincipalSeriesWeylIntertwiner
open CyclicSteinbergSimpleGenerator Langlands.GeneralLinear

/-- Nonzero simple transitions determine a Weyl intertwiner's image when
each index in the proposed support has a chain from the starting index. -/
def CyclicPrincipalSeriesWeylImageStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)),
    (b : ℂ) ^ 2 ≠ 1 → (b : ℂ) ^ 2 + 1 ≠ 0 →
    ∀ (v : Equiv.Perm (Fin (m + 1))) (S : Set (Equiv.Perm (Fin (m + 1)))),
    v ∈ S →
    (∀ i j : Fin (m + 1), j.val = i.val + 1 → ∀ w ∈ S,
      simpleCoefficient ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j w ≠ 0 → Equiv.swap i j * w ∈ S) →
    (∀ w ∈ S, w ≠ v → ∃ (i j : Fin (m + 1)) (u : Equiv.Perm (Fin (m + 1))),
      j.val = i.val + 1 ∧ u ∈ S ∧ Equiv.swap i j * u = w ∧
      permutationInversionCount (m + 1) u < permutationInversionCount (m + 1) w ∧
      simpleCoefficient ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j u ≠ 0) →
    ∀ R : Module.End ℂ (Equiv.Perm (Fin (m + 1)) → ℂ),
    IsCoordinateIntertwiner b (z ∘ (v⁻¹ : Equiv.Perm (Fin (m + 1)))) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) v) R →
    LinearMap.range R = Submodule.span ℂ (weylEigenbasis b z hz hreg '' S)

theorem cyclicPrincipalSeriesWeylImage : CyclicPrincipalSeriesWeylImageStatement := by
  intro m b z hz hreg hq hq' v S hv hstep hprev R hR
  exact CyclicPrincipalSeriesWeylImage.range_eq_span_of_predecessors b z hz hreg hq hq'
    v S hv hstep hprev hR

end Langlands.BaseChange
