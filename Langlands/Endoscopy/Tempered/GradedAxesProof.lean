import Langlands.Endoscopy.Tempered.GradedAxesStatement
import Langlands.Endoscopy.Tempered.IsotropicChainProof

/-! # Straightening a self-dual filtration by its isotropic half

The steps `gradeAtLeast W a` with `a > 0` form a chain of totally isotropic
subspaces, which `isotropicChain` straightens by one group element `k`. The
weight of a coordinate is read off from the largest grades whose vectors are
moved by `k` onto it and onto the paired coordinate. An orthogonality
criterion then recovers every step, for all integers `a`, from these weights.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

universe u v

namespace GradedAxes

variable {G : Type u} [Group G] {F : Type v} [Field F] {N r : ℕ} {τ : _root_.RingInvo F}
    {ε : ℤˣ} (C : IsotropicFlagCoordinates G F N r τ ε) {K : Subgroup G}
    (W : ℤ → Submodule F (Fin N → F))
    (ht : (⨆ i, W i) = ⊤) (hi : iSupIndep W)
    (ho : ∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, C.B x y = 0)

private theorem le_grade {i a : ℤ} (ha : a ≤ i) : W i ≤ gradeAtLeast W a :=
  le_iSup (fun j : {j : ℤ // a ≤ j} => W j.val) ⟨i, ha⟩

private theorem anti : Antitone (gradeAtLeast W) := by
  intro a b hab
  exact iSup_le fun i => le_grade W (hab.trans i.property)

include ho in
/-- The step of weight at least `a` is orthogonal to `W i` whenever `i + a > 0`. -/
private theorem perp {i a : ℤ} (ha : 0 < i + a)
    {x y : Fin N → F} (hx : x ∈ W i) (hy : y ∈ gradeAtLeast W a) :
    C.B x y = 0 := by
  refine Submodule.iSup_induction _ (motive := fun v => C.B x v = 0) hy ?_
    (C.B.map_zero_right _) ?_
  · intro j v hv
    exact ho i j.val (by have := j.property; omega) x hx v hv
  · intro v w hv hw
    rw [C.B.map_add_right, hv, hw, zero_add]

include ho ht in
/-- A vector orthogonal to every `W i` with `i + a > 0` has weight at least `a`. -/
private theorem mem_grade (hb : C.B.Nondegenerate) (a : ℤ) (x : Fin N → F)
    (hx : ∀ i : ℤ, 0 < i + a → ∀ y ∈ W i, C.B y x = 0) :
    x ∈ gradeAtLeast W a := by
  let U := ⨆ i : {i : ℤ // i < a}, W i.val
  have he : gradeAtLeast W a ⊔ U = ⊤ := by
    apply top_unique
    rw [← ht]
    apply iSup_le
    intro i
    rcases le_or_gt a i with h | h
    · exact le_sup_of_le_left (le_grade W h)
    · exact le_sup_of_le_right (le_iSup (fun j : {j : ℤ // j < a} => W j.val) ⟨i, h⟩)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ gradeAtLeast W a ⊔ U by rw [he]; trivial)
  have hz : v = 0 := by
    apply hb.eq_zero_of_right
    intro y
    refine Submodule.iSup_induction W (motive := fun w => C.B w v = 0)
      (show y ∈ ⨆ i, W i by rw [ht]; trivial) ?_ (C.B.map_zero_left _) ?_
    · intro i w hw
      by_cases h : 0 < i + a
      · have h' := hx i h w hw
        rwa [C.B.map_add_right, perp C W ho h hw hu, zero_add] at h'
      · refine Submodule.iSup_induction _ (motive := fun t => C.B w t = 0) hv ?_
          (C.B.map_zero_right _) ?_
        · intro j t ht'
          exact ho i j.val (by have := j.property; omega) w hw t ht'
        · intro p q hp hq
          rw [C.B.map_add_right, hp, hq, zero_add]
    · intro p q hp hq
      rw [C.B.map_add_left, hp, hq, zero_add]
  rwa [hz, add_zero]

include ho in
/-- One element of `K` straightens all steps of positive weight at once. -/
private theorem positive (hK : C.ReducesLines K)
    (hm : ∀ z : Fin N → F, C.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) :
    ∃ k : K, ∀ i : ℤ, 0 < i → ∃ m ≤ r, ∀ x, x ∈ gradeAtLeast W i ↔
        ∀ j : Fin N, m ≤ j.val → ((C.ρ k.val).val *ᵥ x) j = 0 := by
  let S := fun i : {i : ℤ // 0 < i} => gradeAtLeast W i.val
  have hs (i j) : S i ≤ S j ∨ S j ≤ S i :=
    (le_total j.val i.val).imp (fun h => anti W h) (fun h => anti W h)
  have ht' (i) : ∀ x ∈ S i, ∀ y ∈ S i, C.B x y = 0 := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun v => C.B v y = 0) hx ?_
      (C.B.map_zero_left _) ?_
    · intro j v hv
      exact perp C W ho (by have := j.property; have := i.property; omega) hv hy
    · intro v w hv hw
      rw [C.B.map_add_left, hv, hw, zero_add]
  obtain ⟨k, hk⟩ := isotropicChain C K hK hm S hs ht'
  exact ⟨k, fun i h => hk ⟨i, h⟩⟩

include hi in
/-- The largest grade, or zero, whose vectors are moved by `k` onto a nonzero
`j`-th coordinate. -/
private theorem maximum (k : G) (j : Fin N) :
    ∃ m : ℤ, 0 ≤ m ∧
      (∀ i, ∀ v ∈ W i, ((C.ρ k).val *ᵥ v) j ≠ 0 → i ≤ m) ∧
      (0 < m → ∃ v ∈ W m, ((C.ρ k).val *ᵥ v) j ≠ 0) := by
  classical
  let D := {i : ℤ | ∃ v ∈ W i, ((C.ρ k).val *ᵥ v) j ≠ 0}
  let _ := hi.fintypeNeBotOfFiniteDimensional
  have hD : D.Finite := by
    apply (Set.finite_coe_iff.mp (inferInstance : Finite {i : ℤ // W i ≠ ⊥})).subset
    rintro i ⟨v, hv, hn⟩ he
    rw [he, Submodule.mem_bot] at hv
    exact hn (by rw [hv, mulVec_zero]; rfl)
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id (hD.insert 0) ⟨0, Set.mem_insert _ _⟩
  refine ⟨m, hmax 0 (Set.mem_insert _ _), fun i v hv hn =>
    hmax i (Set.mem_insert_of_mem _ ⟨v, hv, hn⟩), fun hp => ?_⟩
  exact hm.resolve_left hp.ne'

/-- A vector supported on the first `r` coordinates with vanishing coordinate
at `j.rev` is orthogonal to the `j`-th standard vector. -/
private theorem orthogonal (x : Fin N → F) (j : Fin N) (hj : x j.rev = 0)
    (hx : ∀ i : Fin N, r ≤ i.val → x i = 0) : C.B x (Pi.single j 1) = 0 := by
  have e : ∑ i, x i • Pi.single i (1 : F) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e, C.B.map_sum_left]
  apply Finset.sum_eq_zero
  intro i _
  rw [C.B.map_smul_left]
  by_cases h : i.rev = j
  · have hi : i = j.rev := by rw [← h, Fin.rev_rev]
    rw [hi, hj, zero_mul]
  rcases lt_or_ge i.val r with h' | h'
  · rw [(C.axis i h' _).mpr (Pi.single_eq_of_ne h _), mul_zero]
  · rw [hx i h', zero_mul]

include hi ho in
/-- Integer weights, opposite on paired coordinates and nonpositive outside the
first `r`, such that `k` moves `W i` off every coordinate of weight below `i`. -/
private theorem weights (k : G)
    (hk : ∀ i : ℤ, 0 < i → ∃ m ≤ r, ∀ x, x ∈ gradeAtLeast W i ↔
      ∀ j : Fin N, m ≤ j.val → ((C.ρ k).val *ᵥ x) j = 0) :
    ∃ d : Fin N → ℤ, (∀ j, d j.rev = -d j) ∧
      (∀ j, r ≤ j.val → d j ≤ 0) ∧
      (∀ i, ∀ v ∈ W i, ∀ j, d j < i → ((C.ρ k).val *ᵥ v) j = 0) := by
  choose m hm hupper hm' using maximum C W hi k
  have hmem (j) (hj : 0 < m j) : j.val < r ∧
      (C.ρ k⁻¹).val *ᵥ Pi.single j 1 ∈ gradeAtLeast W (m j) := by
    obtain ⟨l, hl, he⟩ := hk _ hj
    obtain ⟨v, hv, hn⟩ := hm' _ hj
    have hjl : j.val < l := lt_of_not_ge fun h =>
      hn ((he v).mp (le_grade W le_rfl hv) j h)
    refine ⟨hjl.trans_le hl, (he _).mpr ?_⟩
    intro i hil
    rw [map_inv, mulVec_mulVec, Units.mul_inv, one_mulVec]
    exact Pi.single_eq_of_ne (show i ≠ j by intro e; subst i; omega) _
  let d := fun j : Fin N => m j - m j.rev
  refine ⟨d, fun j => by simp [d], ?_, ?_⟩
  · intro j hj
    have h : m j ≤ 0 := le_of_not_gt fun h => (hmem j h).1.not_ge hj
    exact sub_nonpos.mpr (h.trans (hm _))
  · intro i v hv j hj
    by_contra hn
    have hu := hupper j i v hv hn
    have hp : 0 < m j.rev := by unfold d at hj; omega
    obtain ⟨hr, hw⟩ := hmem _ hp
    have he := perp C W ho (by unfold d at hj; have := hm j; omega : 0 < i + m j.rev) hv hw
    have h' := (C.invariant k _ _).trans (C.B.apply_eq_zero_comm.mp he)
    rw [map_inv, mulVec_mulVec, Units.mul_inv, one_mulVec, C.axis j.rev hr, Fin.rev_rev] at h'
    exact hn h'

end GradedAxes

open GradedAxes in
/-- One element of `K` carries every step `gradeAtLeast W a`, for all integers
`a`, onto the coordinate subspace cut out by integer weights that are opposite
on paired coordinates and zero on the middle coordinates. -/
theorem gradedAxes : GradedAxesStatement.{u,v} := by
  intro G _ F _ N r τ ε C K hK hb hm W ht hi ho
  obtain ⟨k, hk⟩ := positive C W ho hK hm
  obtain ⟨d, hd, hr, hv⟩ := weights C W hi ho k.val hk
  refine ⟨k, d, hd, ?_, ?_⟩
  · intro j hj hj'
    have := hr j.rev hj'
    rw [hd] at this
    have := hr j hj
    omega
  have ha (j : Fin N) : (C.ρ k.val⁻¹).val *ᵥ Pi.single j 1 ∈ gradeAtLeast W (d j) := by
    apply mem_grade C W ht ho hb
    intro i hij y hy
    rw [← C.invariant k.val, map_inv, mulVec_mulVec, Units.mul_inv, one_mulVec]
    have hy' := hv i y hy j.rev (by rw [hd]; omega)
    rcases lt_or_ge j.val r with hj | hj
    · exact C.B.apply_eq_zero_comm.mpr ((C.axis j hj _).mpr hy')
    · apply orthogonal C _ j hy'
      intro l hl
      exact hv i y hy l (by have := hr l hl; have := hr j hj; omega)
  intro a x
  constructor
  · intro hx j hj
    refine Submodule.iSup_induction _ (motive := fun v => ((C.ρ k.val).val *ᵥ v) j = 0)
      hx ?_ (by simp) ?_
    · intro i v hvi
      exact hv i.val v hvi j (hj.trans_le i.property)
    · intro v w h1 h2
      rw [mulVec_add, Pi.add_apply, h1, h2, zero_add]
  · intro hx
    let y := (C.ρ k.val).val *ᵥ x
    have e : ∑ j, y j • ((C.ρ k.val⁻¹).val *ᵥ Pi.single j 1) = x := by
      have e' : ∑ j, y j • Pi.single j (1 : F) = y := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      simp only [← mulVec_smul, ← mulVec_sum, e']
      unfold y
      rw [map_inv, mulVec_mulVec, Units.inv_mul, one_mulVec]
    rw [← e]
    apply Submodule.sum_mem
    intro j _
    rcases lt_or_ge (d j) a with hj | hj
    · rw [show y j = 0 from hx j hj, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (anti W hj (ha j))

end Langlands.Endoscopy.Tempered
