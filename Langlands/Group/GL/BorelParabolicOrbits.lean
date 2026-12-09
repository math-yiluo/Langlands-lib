import Langlands.Group.GL.UpperBruhatProof
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Representation.Geometric.BruhatDescent
import Langlands.Representation.Geometric.StandardIntersectionsProof
import Langlands.Representation.CuspidalSupport.BlockPermutation
import Langlands.Covering.BorelWeylFactorization
import Langlands.Group.GL.BlockUnipotentPattern
import Langlands.Representation.Aubert.CutTransitionMaps

/-! # Orbits of a standard parabolic subgroup on the Borel cosets of `GL_r`

For a group `G` with subgroups `B` and `P`, the right action of `P` on the cosets `B \ G` has the
double cosets `B g P` as orbits; choosing a representative `g_O` of each double coset `O`, the
cosets `B g_O δ`, for `O` a double coset and `δ` in `(P ∩ g_O⁻¹ B g_O) \ P`, enumerate `B \ G`
without repetition (`bijective_cosetOrbitMap`).

For `GL_r` over a field, `B` the upper triangular subgroup and `P` the standard block parabolic
subgroup of shape `P`, every double coset contains a permutation matrix of a permutation `w` that
increases on each block of `P` (`exists_blockIncreasing_bruhat`), and for such `w` the
stabilizer `P ∩ w⁻¹ B w` lies in `B` (`cosetStabilizer_le_borel`).

For a cut `a` and a permutation `w`, the matrices with entries only at the positions `(i, j)`
with `i < a ≤ j` and `w i < w j` form a pattern subgroup of the upper unitriangular
group, normalized by every matrix of `B ∩ w⁻¹ B w` (`conj_mem_cutPattern`).

See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear.BorelParabolicOrbits

open Langlands.Geometric BlockShape Function

universe u v

section DoubleCosets

variable {G : Type v} [Group G] (B P : Subgroup G)

/-- The relation `y ∈ B x P` on `G`, whose classes are the double cosets `B x P`. -/
def doubleCosetSetoid : Setoid G where
  r x y := ∃ b ∈ B, ∃ q ∈ P, y = b * x * q
  iseqv := by
    refine ⟨fun x => ⟨1, B.one_mem, 1, P.one_mem, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨b, hb, q, hq, rfl⟩
      exact ⟨b⁻¹, B.inv_mem hb, q⁻¹, P.inv_mem hq, by group⟩
    · rintro x y z ⟨b, hb, q, hq, rfl⟩ ⟨b', hb', q', hq', rfl⟩
      exact ⟨b' * b, B.mul_mem hb' hb, q * q', P.mul_mem hq hq', by group⟩

/-- The stabilizer `P ∩ g⁻¹ B g` in `P` of the coset `B g`. -/
def cosetStabilizer (g : G) : Subgroup G :=
  P ⊓ B.comap (MulAut.conj g).toMonoidHom

theorem mem_cosetStabilizer {g x : G} :
    x ∈ cosetStabilizer B P g ↔ x ∈ P ∧ g * x * g⁻¹ ∈ B := by
  simp [cosetStabilizer, Subgroup.mem_inf, Subgroup.mem_comap, MulAut.conj_apply]

theorem cosetStabilizer_le (g : G) : cosetStabilizer B P g ≤ P := inf_le_left

variable (rep : Quotient (doubleCosetSetoid B P) → G)

/-- The coset `B g_O δ` of a double coset `O` with representative `g_O = rep O` and a coset `δ`
of the stabilizer `P ∩ g_O⁻¹ B g_O` in `P`. -/
def cosetOrbitMap (x : Σ O : Quotient (doubleCosetSetoid B P),
    Quotient (QuotientGroup.rightRel ((cosetStabilizer B P (rep O)).subgroupOf P))) :
    Quotient (QuotientGroup.rightRel B) :=
  Quotient.mk _ (rep x.1 * ((Quotient.out x.2 : P) : G))

/-- The cosets `B g_O δ` enumerate `B \ G` without repetition. -/
theorem bijective_cosetOrbitMap
    (hrep : ∀ O, Quotient.mk (doubleCosetSetoid B P) (rep O) = O) :
    Bijective (cosetOrbitMap B P rep) := by
  have hcls : ∀ (O : Quotient (doubleCosetSetoid B P)) (q : P),
      Quotient.mk (doubleCosetSetoid B P) (rep O * (q : G)) = O := by
    intro O q
    conv_rhs => rw [← hrep O]
    exact Quotient.sound ⟨1, B.one_mem, (q : G)⁻¹, P.inv_mem q.2, by group⟩
  constructor
  · rintro ⟨O, δ⟩ ⟨O', δ'⟩ h
    have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
    simp only at h'
    obtain rfl : O = O' := by
      rw [← hcls O (Quotient.out δ), ← hcls O' (Quotient.out δ')]
      exact Quotient.sound ⟨_, h', 1, P.one_mem, by group⟩
    congr 1
    rw [← Quotient.out_eq δ, ← Quotient.out_eq δ']
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    rw [Subgroup.mem_subgroupOf, mem_cosetStabilizer]
    refine ⟨P.mul_mem (Quotient.out δ').2 (P.inv_mem (Quotient.out δ).2), ?_⟩
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using h'
  · intro c
    induction c using Quotient.inductionOn with
    | h γ =>
      set O := Quotient.mk (doubleCosetSetoid B P) γ
      obtain ⟨b, hb, q, hq, hγ⟩ := Quotient.exact ((hrep O).trans rfl :
        Quotient.mk (doubleCosetSetoid B P) (rep O) = Quotient.mk _ γ)
      let δ : Quotient (QuotientGroup.rightRel ((cosetStabilizer B P (rep O)).subgroupOf P)) :=
        Quotient.mk _ ⟨q, hq⟩
      refine ⟨⟨O, δ⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      have hδ : (⟨q, hq⟩ : P) * (Quotient.out δ)⁻¹ ∈
          (cosetStabilizer B P (rep O)).subgroupOf P :=
        QuotientGroup.rightRel_apply.mp (Quotient.mk_out
          (s := QuotientGroup.rightRel ((cosetStabilizer B P (rep O)).subgroupOf P)) (⟨q, hq⟩ : P))
      rw [Subgroup.mem_subgroupOf, mem_cosetStabilizer] at hδ
      have hconj := B.mul_mem hb hδ.2
      rw [hγ]
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using hconj

/-- Every element of `G` is `h · δ̄` for a unique `h ∈ H` and a unique coset `δ ∈ H \ G` with its
chosen representative `δ̄`. -/
theorem bijective_mul_out (H : Subgroup G) :
    Bijective (fun q : H × Quotient (QuotientGroup.rightRel H) =>
      (q.1 : G) * Quotient.out q.2) := by
  constructor
  · rintro ⟨h, δ⟩ ⟨h', δ'⟩ heq
    simp only at heq
    have hδ : δ = δ' := by
      rw [← Quotient.out_eq δ, ← Quotient.out_eq δ']
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      have : Quotient.out δ' * (Quotient.out δ)⁻¹ = (h' : G)⁻¹ * h := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← heq, mul_inv_cancel_right]
      rw [this]
      exact H.mul_mem (H.inv_mem h'.2) h.2
    subst hδ
    simp only [Prod.mk.injEq, and_true]
    exact Subtype.ext (mul_right_cancel heq)
  · intro g
    have hg := QuotientGroup.rightRel_apply.mp
      (Quotient.mk_out (s := QuotientGroup.rightRel H) g)
    exact ⟨(⟨g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹, hg⟩,
      Quotient.mk _ g), inv_mul_cancel_right _ _⟩

end DoubleCosets

variable {r : ℕ}

/-- A permutation increases on a block shape when it is increasing on every block. -/
def IsBlockIncreasing (P : BlockShape r) (w : Equiv.Perm (Fin r)) : Prop :=
  ∀ a b, blockIndex P a = blockIndex P b → a < b → w a < w b

section Ring

variable (R : Type u) [CommRing R]

/-- The upper triangular group lies in every standard block parabolic subgroup. -/
theorem borel_le_parabolic (P : BlockShape r) :
    (singletons r).parabolic R ≤ P.parabolic R := by
  intro g hg
  rw [singletons_mem_parabolic_iff] at hg
  rw [mem_parabolic_iff_blockIndex]
  intro a b hab
  exact hg (lt_of_not_ge fun h => (not_le.mpr hab) (blockIndex_monotone P h))

/-- For `w` increasing on the blocks of `P`, the stabilizer `P ∩ w⁻¹ B w` lies in `B`. -/
theorem cosetStabilizer_le_borel {P : BlockShape r} {w : Equiv.Perm (Fin r)}
    (hw : IsBlockIncreasing P w) :
    cosetStabilizer ((singletons r).parabolic R) (P.parabolic R) (permutation r R w) ≤
      (singletons r).parabolic R := by
  intro x hx
  obtain ⟨hP, hB⟩ := (mem_cosetStabilizer _ _).mp hx
  rw [singletons_mem_parabolic_iff] at hB ⊢
  rw [mem_parabolic_iff_blockIndex] at hP
  intro i j hji
  rcases lt_or_eq_of_le (blockIndex_monotone P hji.le) with h | h
  · exact hP i j h
  · have hlt : w j < w i := hw j i h hji
    have h0 := hB hlt
    change (permutation r R w * x * (permutation r R w)⁻¹) (w i) (w j) = 0 at h0
    rwa [permutation_conjugate_entry, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0

/-- The nonzero entries of a matrix of `B ∩ w⁻¹ B w`. -/
theorem entry_ne_zero_of_mem_cosetStabilizer {P : BlockShape r} {w : Equiv.Perm (Fin r)}
    (hw : IsBlockIncreasing P w) {s : GeneralLinear r R}
    (hs : s ∈ cosetStabilizer ((singletons r).parabolic R) (P.parabolic R) (permutation r R w))
    (i k : Fin r) (hik : s i k ≠ 0) : i ≤ k ∧ w i ≤ w k := by
  have hB := cosetStabilizer_le_borel R hw hs
  have hwB := ((mem_cosetStabilizer _ _).mp hs).2
  rw [singletons_mem_parabolic_iff] at hB hwB
  refine ⟨le_of_not_gt fun h => hik (hB h), le_of_not_gt fun h => hik ?_⟩
  have h0 := hwB h
  change (permutation r R w * s * (permutation r R w)⁻¹) (w i) (w k) = 0 at h0
  rwa [permutation_conjugate_entry, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0

end Ring

section Bruhat

variable {K : Type u} [Field K]

/-- Every double coset `B γ P` of `GL_r(K)` contains the permutation matrix of a permutation
increasing on the blocks of `P`. -/
theorem exists_blockIncreasing_bruhat (P : BlockShape r) (γ : GeneralLinear r K) :
    ∃ w : Equiv.Perm (Fin r), IsBlockIncreasing P w ∧ ∃ b ∈ (singletons r).parabolic K,
      ∃ q ∈ P.parabolic K, γ = b * permutation r K w * q := by
  obtain ⟨a, b, u, ha, hb, rfl⟩ := fieldUpperBruhatFactorizationTheorem K r γ
  obtain ⟨c, hc, hmono⟩ := exists_blockWeyl_strictMono P u
  refine ⟨u * c, (CuspidalSupport.strictMono_index_iff P ⇑(u * c : Equiv.Perm (Fin r))).mp
    fun j _ _ hxy => hmono j hxy, a,
    (singletons_mem_parabolic_iff K a).mpr fun i j h => ha i j h,
    permutation r K c⁻¹ * b, P.parabolic K |>.mul_mem
      (permutation_mem_parabolic_of_mem_blockWeyl K P (inv_mem hc))
      (borel_le_parabolic K P ((singletons_mem_parabolic_iff K b).mpr fun i j h => hb i j h)), ?_⟩
  rw [map_mul, map_inv]
  group

/-- A choice, for every double coset `B γ P` of `GL_r(K)`, of a permutation increasing on the
blocks of `P` whose permutation matrix lies in it. -/
def orbitPermutation (P : BlockShape r)
    (O : Quotient (doubleCosetSetoid ((singletons r).parabolic K) (P.parabolic K))) :
    Equiv.Perm (Fin r) :=
  Classical.choose (exists_blockIncreasing_bruhat P (Quotient.out O))

theorem orbitPermutation_isBlockIncreasing (P : BlockShape r)
    (O : Quotient (doubleCosetSetoid ((singletons r).parabolic K) (P.parabolic K))) :
    IsBlockIncreasing P (orbitPermutation P O) :=
  (Classical.choose_spec (exists_blockIncreasing_bruhat P (Quotient.out O))).1

theorem mk_permutation_orbitPermutation (P : BlockShape r)
    (O : Quotient (doubleCosetSetoid ((singletons r).parabolic K) (P.parabolic K))) :
    Quotient.mk _ (permutation r K (orbitPermutation P O)) = O := by
  obtain ⟨b, hb, q, hq, h⟩ :=
    (Classical.choose_spec (exists_blockIncreasing_bruhat P (Quotient.out O))).2
  conv_rhs => rw [← Quotient.out_eq O]
  exact Quotient.sound ⟨b, hb, q, hq, h⟩

end Bruhat

section Pattern

/-- The positions `(i, j)` with `i < a ≤ j` whose order `w` preserves. -/
def cutPattern (a : ℕ) (w : Equiv.Perm (Fin r)) (i j : Fin r) : Prop :=
  i.val < a ∧ a ≤ j.val ∧ w i < w j

instance (a : ℕ) (w : Equiv.Perm (Fin r)) : DecidableRel (cutPattern a w) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The cut pattern is transitive, vacuously: no position is both left and right of the cut. -/
theorem cutPattern_trans (a : ℕ) (w : Equiv.Perm (Fin r)) :
    ∀ ⦃i k j⦄, cutPattern a w i k → cutPattern a w k j → cutPattern a w i j :=
  fun _ _ _ h₁ h₂ => absurd h₂.1 (not_lt.mpr h₁.2.1)

theorem cutPattern_weylPlus {a : ℕ} {w : Equiv.Perm (Fin r)} {i j : Fin r}
    (h : cutPattern a w i j) : Covering.GenuineAutomorphic.weylPlusPattern w i j :=
  ⟨Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2.1), h.2.2⟩

variable (R : Type u) [CommRing R]

/-- The cut pattern group over `R`. -/
abbrev CutPattern (a : ℕ) (w : Equiv.Perm (Fin r)) :=
  unitriangularPattern (R := R) (cutPattern a w) (cutPattern_trans a w)

/-- The cut pattern group lies in the group `N ∩ w⁻¹ N w`. -/
theorem cutPattern_le_weylPlus (a : ℕ) (w : Equiv.Perm (Fin r)) :
    CutPattern R a w ≤ Covering.GenuineAutomorphic.WeylPlus R w :=
  fun _ hg ij hij => hg ij fun h => hij (cutPattern_weylPlus h)

variable {R}

private theorem entry_sub_one_ne_zero {a : ℕ} {w : Equiv.Perm (Fin r)} (v : CutPattern R a w)
    {k l : Fin r} (h : ((v.val.val : Matrix (Fin r) (Fin r) R) - 1) k l ≠ 0) :
    cutPattern a w k l := by
  rw [Matrix.sub_apply] at h
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [Matrix.one_apply_ne hkl.ne, sub_zero] at h
    by_contra hp
    exact h (v.property ⟨(k, l), hkl⟩ hp)
  · rw [Matrix.one_apply_eq] at h
    exact absurd (sub_eq_zero.mpr (v.val.property.2 k)) h
  · rw [Matrix.one_apply_ne hlk.ne', sub_zero] at h
    exact absurd (v.val.property.1 hlk) h

/-- The entries of a conjugate `s v s⁻¹` with `v - 1` supported on the cut pattern. -/
private theorem conj_entry_eq {a : ℕ} {w : Equiv.Perm (Fin r)} (s : GeneralLinear r R)
    (hs : ∀ i k, s i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (hs' : ∀ i k, (s⁻¹ : GeneralLinear r R) i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (v : CutPattern R a w) (i j : Fin r) (hij : ¬ cutPattern a w i j) :
    (s * v.val.val * s⁻¹) i j = (1 : Matrix (Fin r) (Fin r) R) i j := by
  have hss : (s : Matrix (Fin r) (Fin r) R) * ((s⁻¹ : GeneralLinear r R) : Matrix _ _ R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hM : ((s * v.val.val * s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) =
      1 + (s : Matrix (Fin r) (Fin r) R) * ((v.val.val : Matrix (Fin r) (Fin r) R) - 1) *
        ((s⁻¹ : GeneralLinear r R) : Matrix _ _ R) := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hss]
    abel
  change ((s * v.val.val * s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) i j = _
  rw [hM, Matrix.add_apply, add_eq_left, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_contra hne
  have h₁ : s i k ≠ 0 := fun h => hne (by
    change (s : Matrix (Fin r) (Fin r) R) i k * _ * _ = 0
    rw [show (s : Matrix (Fin r) (Fin r) R) i k = 0 from h, zero_mul, zero_mul])
  have h₂ : ((v.val.val : Matrix (Fin r) (Fin r) R) - 1) k l ≠ 0 := fun h => hne (by
    rw [h, mul_zero, zero_mul])
  have h₃ : (s⁻¹ : GeneralLinear r R) l j ≠ 0 := fun h => hne (by
    change _ * ((s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) l j = 0
    rw [show ((s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) l j = 0 from h, mul_zero])
  obtain ⟨hik, hwik⟩ := hs i k h₁
  obtain ⟨hk, hl, hwkl⟩ := entry_sub_one_ne_zero v h₂
  obtain ⟨hlj, hwlj⟩ := hs' l j h₃
  exact hij ⟨lt_of_le_of_lt (Fin.le_def.mp hik) hk, hl.trans (Fin.le_def.mp hlj),
    lt_of_le_of_lt hwik (lt_of_lt_of_le hwkl hwlj)⟩

/-- Conjugation by a matrix whose nonzero entries, and those of its inverse, lie at positions
`(i, k)` with `i ≤ k` and `w i ≤ w k` keeps the upper unitriangular group. -/
theorem conj_mem_upperUnipotent {a : ℕ} {w : Equiv.Perm (Fin r)} (s : GeneralLinear r R)
    (hs : ∀ i k, s i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (hs' : ∀ i k, (s⁻¹ : GeneralLinear r R) i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (v : CutPattern R a w) : s * v.val.val * s⁻¹ ∈ upperUnipotent r R := by
  have hent := conj_entry_eq s hs hs' v
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · have hn : ¬ cutPattern a w i j := fun h =>
      (lt_asymm hji) (Fin.lt_def.mpr (lt_of_lt_of_le h.1 h.2.1))
    have := hent i j hn
    change ((s * v.val.val * s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) i j = 0
    rw [show ((s * v.val.val * s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) i j =
      (1 : Matrix (Fin r) (Fin r) R) i j from this, Matrix.one_apply_ne (show i ≠ j from hji.ne')]
  · have hn : ¬ cutPattern a w i i := fun h => absurd h.1 (not_lt.mpr h.2.1)
    rw [hent i i hn, Matrix.one_apply_eq]

/-- Such a conjugation also keeps the cut pattern group. -/
theorem conj_mem_cutPattern {a : ℕ} {w : Equiv.Perm (Fin r)} (s : GeneralLinear r R)
    (hs : ∀ i k, s i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (hs' : ∀ i k, (s⁻¹ : GeneralLinear r R) i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (v : CutPattern R a w) :
    (⟨s * v.val.val * s⁻¹, conj_mem_upperUnipotent s hs hs' v⟩ : upperUnipotent r R) ∈
      CutPattern R a w := by
  intro ij hij
  change ((s * v.val.val * s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R)
    ij.val.1 ij.val.2 = 0
  rw [show ((s * v.val.val * s⁻¹ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R)
    ij.val.1 ij.val.2 = (1 : Matrix (Fin r) (Fin r) R) ij.val.1 ij.val.2 from
      conj_entry_eq s hs hs' v _ _ hij, Matrix.one_apply_ne ij.2.ne]

/-- Conjugation by such a matrix, as an endomorphism of the cut pattern group. -/
def cutPatternConj {a : ℕ} {w : Equiv.Perm (Fin r)} (s : GeneralLinear r R)
    (hs : ∀ i k, s i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (hs' : ∀ i k, (s⁻¹ : GeneralLinear r R) i k ≠ 0 → i ≤ k ∧ w i ≤ w k) :
    CutPattern R a w →* CutPattern R a w where
  toFun v := ⟨_, conj_mem_cutPattern s hs hs' v⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    change s * 1 * s⁻¹ = 1
    group
  map_mul' v v' := by
    apply Subtype.ext; apply Subtype.ext
    change s * (v.val.val * v'.val.val) * s⁻¹ = s * v.val.val * s⁻¹ * (s * v'.val.val * s⁻¹)
    group

@[simp] theorem cutPatternConj_val {a : ℕ} {w : Equiv.Perm (Fin r)} (s : GeneralLinear r R)
    (hs : ∀ i k, s i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (hs' : ∀ i k, (s⁻¹ : GeneralLinear r R) i k ≠ 0 → i ≤ k ∧ w i ≤ w k)
    (v : CutPattern R a w) :
    (cutPatternConj s hs hs' v).val.val = s * v.val.val * s⁻¹ := rfl

end Pattern

section NonSingleton

/-- A block shape other than the singleton shape has two coordinates `i < j` in one block. -/
theorem exists_lt_blockIndex_eq_of_ne_singletons {P : BlockShape r} (hP : P ≠ singletons r) :
    ∃ i j : Fin r, i < j ∧ blockIndex P i = blockIndex P j := by
  by_contra hne
  push Not at hne
  have hinj : Injective (blockIndex P) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hne i j h)
    · exact h
    · exact absurd hij.symm (hne j i h)
  have hlen : P.length = r :=
    le_antisymm P.length_le (by simpa using Fintype.card_le_of_injective _ hinj)
  have hsize : ∀ i, P.size i = 1 := by
    by_contra hs
    push Not at hs
    obtain ⟨i₀, hi₀⟩ := hs
    have hlt : ∑ _i : Fin P.length, 1 < ∑ i, P.size i :=
      Finset.sum_lt_sum (fun i _ => P.positive i)
        ⟨i₀, Finset.mem_univ _, by have := P.positive i₀; omega⟩
    rw [P.sum_eq] at hlt
    simp [hlen] at hlt
  apply hP
  obtain ⟨len, size, pos, sum⟩ := P
  simp only at hlen hsize
  subst hlen
  obtain rfl : size = fun _ => 1 := funext hsize
  rfl

/-- For a block shape other than the singleton shape there is a block shape `(a, b)`, with
`0 < a` and `0 < b`, whose unipotent radical is not contained in the unipotent radical of the
standard parabolic subgroup of shape `P`. -/
theorem exists_blockUnipotent_not_mem_unipotentSubgroup (R : Type u) [CommRing R] [Nontrivial R]
    {P : BlockShape r} (hP : P ≠ singletons r) :
    ∃ (a b : ℕ) (h : a + b = r), 0 < a ∧ 0 < b ∧
      ∃ X : Matrix (Fin a) (Fin b) R, blockUnipotent h X ∉ P.unipotentSubgroup R := by
  obtain ⟨i, j, hij, hblk⟩ := exists_lt_blockIndex_eq_of_ne_singletons hP
  have hjr := j.isLt
  have hij' : i.val < j.val := hij
  have h : i.val + 1 + (r - (i.val + 1)) = r := by omega
  let x₀ : Fin (i.val + 1) := ⟨i.val, by omega⟩
  let y₀ : Fin (r - (i.val + 1)) := ⟨j.val - (i.val + 1), by omega⟩
  let X : Matrix (Fin (i.val + 1)) (Fin (r - (i.val + 1))) R := Matrix.single x₀ y₀ 1
  refine ⟨i.val + 1, r - (i.val + 1), h, by omega, by omega, X, fun hmem => ?_⟩
  have hentry := (Aubert.mem_unipotentSubgroup_iff_blockIndex P _).mp hmem i j hblk.symm.le
  have hi : i = blockCut h (Sum.inl x₀) := Fin.ext (by simp [x₀])
  have hj : j = blockCut h (Sum.inr y₀) := Fin.ext (by simp [y₀]; omega)
  have h1 : (blockUnipotent h X : Matrix (Fin r) (Fin r) R) i j = 1 := by
    rw [congrArg₂ (fun u v => (blockUnipotent h X : Matrix (Fin r) (Fin r) R) u v) hi hj,
      blockUnipotent_apply_blockCut]
    simp [X]
  rw [h1] at hentry
  simp [hij.ne] at hentry

end NonSingleton

end Langlands.GeneralLinear.BorelParabolicOrbits
