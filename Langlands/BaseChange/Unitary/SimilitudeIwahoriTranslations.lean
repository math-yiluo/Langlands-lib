import Langlands.BaseChange.Unitary.SimilitudeFiniteIwahoriThreeCells
import Langlands.BaseChange.Unitary.SimilitudeAffineIwahoriCells
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ParabolicModulus

/-! # The contracting diagonal in the reflection subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear
open scoped BigOperators Classical WithZero

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

private def reflectionMatrices (π : Sˣ) : Subgroup (∀ w, GeneralLinear n (C.unitary.B w)) :=
  (Subgroup.closure (C.iwahoriReflections π)).map C.toPi

private def permPiHom : (C.unitary.W → Equiv.Perm (Fin n)) →*
    (∀ w, GeneralLinear n (C.unitary.B w)) where
  toFun := C.permPi
  map_one' := funext fun _ => map_one (permutation n _)
  map_mul' σ τ := funext fun w => map_mul (permutation n _) (σ w) (τ w)

private def reflectionPermutations (π : Sˣ) : Subgroup (C.unitary.W → Equiv.Perm (Fin n)) :=
  (C.reflectionMatrices π).comap C.permPiHom

private theorem mem_reflectionPermutations (π : Sˣ) {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (h : C.permElement hσ ∈ C.iwahoriReflections π) :
    σ ∈ C.reflectionPermutations π :=
  ⟨C.permElement hσ, Subgroup.subset_closure h, C.toPi_permElement hσ⟩

private def orbitPerm (w : C.unitary.W) (σ : Equiv.Perm (Fin n))
    (v : C.unitary.W) : Equiv.Perm (Fin n) :=
  if v = w ∨ v = C.unitary.bar w then σ else 1

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem isMirrorFamily_orbitPerm (w : C.unitary.W) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, σ i = (σ i.rev).rev) : C.IsMirrorFamily (C.orbitPerm w σ) := by
  intro v i
  have h₁ : C.unitary.bar v = w ↔ v = C.unitary.bar w := by
    constructor <;> intro h
    · rw [← h, C.unitary.bar_involutive]
    · rw [h, C.unitary.bar_involutive]
  have h₂ : C.unitary.bar v = C.unitary.bar w ↔ v = w :=
    C.unitary.bar_involutive.injective.eq_iff
  simp only [orbitPerm, h₁, h₂, or_comm (a := v = C.unitary.bar w)]
  split_ifs with h
  · exact hσ i
  · simp

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem eq_of_mirrorFamily (w : C.unitary.W) {σ τ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (hτ : C.IsMirrorFamily τ) (hw : σ w = τ w)
    (hoff : ∀ v, v ≠ w → v ≠ C.unitary.bar w → σ v = τ v) : σ = τ := by
  funext v
  by_cases hv : v = w
  · rwa [hv]
  by_cases hb : v = C.unitary.bar w
  · rw [hb]
    apply Equiv.ext
    intro i
    rw [hσ, hτ, hw]
  exact hoff v hv hb

variable [LinearOrder C.unitary.W] (π : Sˣ)
  (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) = WithZero.exp (-1 : ℤ))

include hπ

private theorem splitPerm_mem_reflectionPermutations (w : C.unitary.PairedIndex)
    {p q : Fin n} (hpq : q.val = p.val + 1) : C.splitPerm w p q ∈ C.reflectionPermutations π :=
  C.mem_reflectionPermutations π (C.isMirrorFamily_splitPerm w p q)
    (C.splitIwahoriReflection_mem (w := w) (π := π) (hπ := hπ) hpq)

private theorem orbitPerm_inertSwap_mem (w : C.unitary.W) (hw : w ≤ C.unitary.bar w)
    {p q : Fin n} (hpq : q.val = p.val + 1) (hq : q < q.rev) :
    C.orbitPerm w (inertSwap p q) ∈ C.reflectionPermutations π := by
  by_cases he : C.unitary.bar w = w
  · let u : C.unitary.FixedIndex := ⟨w, he⟩
    have heq : C.orbitPerm w (inertSwap p q) = C.inertPerm u p q := by
      funext v
      simp [orbitPerm, inertPerm, show (u : C.unitary.W) = w from rfl, he]
    rw [heq]
    exact C.mem_reflectionPermutations π (C.isMirrorFamily_inertPerm u hpq hq)
      (C.inertIwahoriReflection_mem (w := u) (π := π) (hπ := hπ) hpq hq)
  · let u : C.unitary.PairedIndex := ⟨w, lt_of_le_of_ne hw (Ne.symm he)⟩
    have hrev : p.rev.val = q.rev.val + 1 := by
      simp only [Fin.val_rev]
      have := q.isLt
      omega
    have heq : C.orbitPerm w (inertSwap p q) = C.splitPerm u p q * C.splitPerm u q.rev p.rev := by
      refine C.eq_of_mirrorFamily w (C.isMirrorFamily_orbitPerm w (inertSwap_mirror hpq hq))
        ((C.isMirrorFamily_splitPerm u p q).mul C (C.isMirrorFamily_splitPerm u q.rev p.rev)) ?_ ?_
      · change C.orbitPerm w (inertSwap p q) w = C.splitPerm u p q u * C.splitPerm u q.rev p.rev u
        simp [orbitPerm, C.splitPerm_self, inertSwap]
      · intro v hv hb
        change C.orbitPerm w (inertSwap p q) v = C.splitPerm u p q v * C.splitPerm u q.rev p.rev v
        simp [orbitPerm, hv, hb, C.splitPerm_of_ne u _ _ hv hb]
    rw [heq]
    exact (C.reflectionPermutations π).mul_mem
      (C.splitPerm_mem_reflectionPermutations π hπ u hpq)
      (C.splitPerm_mem_reflectionPermutations π hπ u hrev)

private theorem affineIwahoriPerm_mem_of_gap_le_two (w : C.unitary.W) (hw : w ≤ C.unitary.bar w)
    {p : Fin n} (hp : p < p.rev) (hgap : p.rev.val ≤ p.val + 2) :
    C.affineIwahoriPerm w p ∈ C.reflectionPermutations π := by
  have hg : p.rev.val = p.val + 1 ∨ p.rev.val = p.val + 2 := by
    have : p.val < p.rev.val := hp
    omega
  by_cases he : C.unitary.bar w = w
  · let u : C.unitary.FixedIndex := ⟨w, he⟩
    have heq : C.affineIwahoriPerm w p = C.middlePerm u p := by
      funext v
      simp [affineIwahoriPerm, middlePerm, show (u : C.unitary.W) = w from rfl, he]
    rw [heq]
    rcases hg with h₁ | h₂
    · exact C.mem_reflectionPermutations π (C.isMirrorFamily_middlePerm u p)
        (C.middleIwahoriReflection_mem (w := u) (π := π) (hπ := hπ) h₁)
    · exact C.mem_reflectionPermutations π (C.isMirrorFamily_middlePerm u p)
        (C.middleTripleIwahoriReflection_mem (w := u) (π := π) (hπ := hπ) (hp := h₂))
  · let u : C.unitary.PairedIndex := ⟨w, lt_of_le_of_ne hw (Ne.symm he)⟩
    rcases hg with h₁ | h₂
    · have heq : C.affineIwahoriPerm w p = C.splitPerm u p p.rev := by
        refine C.eq_of_mirrorFamily w (C.isMirrorFamily_affineIwahoriPerm w p)
          (C.isMirrorFamily_splitPerm u p p.rev) ?_ ?_
        · change C.affineIwahoriPerm w p w = C.splitPerm u p p.rev u
          simp [affineIwahoriPerm, C.splitPerm_self]
        · intro v hv hb
          simp [affineIwahoriPerm, hv, hb, C.splitPerm_of_ne u _ _ hv hb]
      rw [heq]
      exact C.splitPerm_mem_reflectionPermutations π hπ u h₁
    · let q : Fin n := ⟨p.val + 1, by have := p.rev.isLt; omega⟩
      have hpq : q.val = p.val + 1 := rfl
      have hqr : p.rev.val = q.val + 1 := by omega
      have hrq : p.rev ≠ q := by intro h; rw [h] at hqr; omega
      let σ := C.splitPerm u p q
      let τ := C.splitPerm u q p.rev
      have hσ := C.isMirrorFamily_splitPerm u p q
      have hτ := C.isMirrorFamily_splitPerm u q p.rev
      have heq : C.affineIwahoriPerm w p = σ * τ * σ⁻¹ := by
        refine C.eq_of_mirrorFamily w (C.isMirrorFamily_affineIwahoriPerm w p)
          ((hσ.mul C hτ).mul C (hσ.inv C)) ?_ ?_
        · change C.affineIwahoriPerm w p w = C.splitPerm u p q u * C.splitPerm u q p.rev u *
            (C.splitPerm u p q u)⁻¹
          simp only [affineIwahoriPerm, true_or, ite_true, C.splitPerm_self]
          rw [← Equiv.swap_apply_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hp.ne.symm hrq]
        · intro v hv hb
          change C.affineIwahoriPerm w p v = C.splitPerm u p q v * C.splitPerm u q p.rev v *
            (C.splitPerm u p q v)⁻¹
          simp [affineIwahoriPerm, hv, hb, C.splitPerm_of_ne u _ _ hv hb]
      rw [heq]
      have hs := C.splitPerm_mem_reflectionPermutations π hπ u hpq
      have ht := C.splitPerm_mem_reflectionPermutations π hπ u hqr
      exact (C.reflectionPermutations π).mul_mem ((C.reflectionPermutations π).mul_mem hs ht)
        ((C.reflectionPermutations π).inv_mem hs)

private theorem affineIwahoriPerm_mem_reflectionPermutations (w : C.unitary.W)
    (hw : w ≤ C.unitary.bar w) {p : Fin n} (hp : p < p.rev) :
    C.affineIwahoriPerm w p ∈ C.reflectionPermutations π := by
  generalize hm : p.rev.val - p.val = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hgap : p.rev.val ≤ p.val + 2
    · exact C.affineIwahoriPerm_mem_of_gap_le_two π hπ w hw hp hgap
    let q : Fin n := ⟨p.val + 1, by have := p.rev.isLt; omega⟩
    have hpq : q.val = p.val + 1 := rfl
    have hq : q < q.rev := by
      simp only [Fin.lt_def, Fin.val_rev] at hgap ⊢
      have := p.isLt
      omega
    have hlt : q.rev.val - q.val < m := by
      simp only [Fin.val_rev] at hm hgap ⊢
      omega
    have hs := C.orbitPerm_inertSwap_mem π hπ w hw hpq hq
    have ht := ih _ hlt hq rfl
    let σ := C.orbitPerm w (inertSwap p q)
    have heq : C.affineIwahoriPerm w p = σ * C.affineIwahoriPerm w q * σ⁻¹ := by
      funext v
      by_cases hv : v = w ∨ v = C.unitary.bar w
      · have hr : inertSwap p q q.rev = p.rev := by
          rw [inertSwap_mirror hpq hq q.rev, Fin.rev_rev, inertSwap_apply_q hpq hq]
        simp only [σ, affineIwahoriPerm, orbitPerm, ite_eq_left hv, Pi.mul_apply, Pi.inv_apply]
        rw [← Equiv.swap_apply_apply, inertSwap_apply_q hpq hq, hr]
      · simp [σ, affineIwahoriPerm, orbitPerm, hv]
    rw [heq]
    exact (C.reflectionPermutations π).mul_mem ((C.reflectionPermutations π).mul_mem hs ht)
      ((C.reflectionPermutations π).inv_mem hs)

omit hπ

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [LinearOrder C.unitary.W] in
private theorem monomialPi_zero (σ : C.unitary.W → Equiv.Perm (Fin n)) :
    C.monomialPi π σ 0 = C.permPi σ := by
  have h := C.monomialPi_one π
  have h₁ : C.permPi 1 = 1 := C.permPiHom.map_one
  simp only [monomialPi, h₁, one_mul] at h
  simp only [monomialPi, h, mul_one]

private def reflectionExponents : AddSubgroup (C.unitary.W → Fin n → ℤ) where
  carrier := {e | C.monomialPi π 1 e ∈ C.reflectionMatrices π}
  zero_mem' := by
    change C.monomialPi π 1 0 ∈ C.reflectionMatrices π
    rw [C.monomialPi_one]
    exact (C.reflectionMatrices π).one_mem
  add_mem' {e f} he hf := by
    change C.monomialPi π 1 e ∈ C.reflectionMatrices π at he
    change C.monomialPi π 1 f ∈ C.reflectionMatrices π at hf
    change C.monomialPi π 1 (fun w i => e w i + f w i) ∈ C.reflectionMatrices π
    simpa only [C.monomialPi_mul, one_mul, Pi.one_apply, Equiv.Perm.one_apply, Pi.add_apply] using
      (C.reflectionMatrices π).mul_mem he hf
  neg_mem' {e} he := by
    change C.monomialPi π 1 e ∈ C.reflectionMatrices π at he
    change C.monomialPi π 1 (fun w i => -e w i) ∈ C.reflectionMatrices π
    simpa only [C.monomialPi_inv, inv_one, Pi.one_apply, Equiv.Perm.one_apply, Pi.neg_apply] using
      (C.reflectionMatrices π).inv_mem he

include hπ in
private theorem affineIwahoriExponent_mem_reflectionExponents (w : C.unitary.W)
    (hw : w ≤ C.unitary.bar w) {p : Fin n} (hp : p < p.rev) :
    C.affineIwahoriExponent w p ∈ C.reflectionExponents π := by
  generalize hm : p.val = m
  induction m generalizing p with
  | zero =>
    have hfirst (i : Fin n) : p ≤ i := by
      change p.val ≤ i.val
      omega
    have ha : C.affineIwahoriReflection π w hp ∈ C.iwahoriReflections π := by
      by_cases he : C.unitary.bar w = w
      · exact C.affineIwahoriReflection_mem_fixed π hπ ⟨w, he⟩ hp hfirst
      · exact C.affineIwahoriReflection_mem_paired π hπ ⟨w, lt_of_le_of_ne hw (Ne.symm he)⟩ hp hfirst
    let σ := C.affineIwahoriPerm w p
    have hf : C.monomialPi π σ 0 ∈ C.reflectionMatrices π := by
      rw [C.monomialPi_zero]
      exact C.affineIwahoriPerm_mem_reflectionPermutations π hπ w hw hp
    have ha' : C.monomialPi π σ (C.affineIwahoriExponent w p) ∈ C.reflectionMatrices π :=
      ⟨_, Subgroup.subset_closure ha, C.toPi_affineIwahoriReflection π w hp⟩
    have hσσ : σ * σ = 1 := by
      funext v
      by_cases hv : v = w ∨ v = C.unitary.bar w <;> simp [σ, affineIwahoriPerm, hv]
    change C.monomialPi π 1 (C.affineIwahoriExponent w p) ∈ C.reflectionMatrices π
    simpa only [C.monomialPi_mul, hσσ, Pi.zero_apply, zero_add] using
      (C.reflectionMatrices π).mul_mem hf ha'
  | succ m ih =>
    let q : Fin n := ⟨m, by have := p.isLt; omega⟩
    have hqp : p.val = q.val + 1 := hm
    have hq : q < q.rev := by
      simp only [Fin.lt_def, Fin.val_rev] at hp ⊢
      omega
    let σ := C.orbitPerm w (inertSwap q p)
    have hs : C.monomialPi π σ 0 ∈ C.reflectionMatrices π := by
      rw [C.monomialPi_zero]
      exact C.orbitPerm_inertSwap_mem π hπ w hw hqp hp
    have ht : C.monomialPi π 1 (C.affineIwahoriExponent w q) ∈ C.reflectionMatrices π :=
      ih hq rfl
    have he (v : C.unitary.W) (i : Fin n) :
        C.affineIwahoriExponent w q v ((σ v)⁻¹ i) = C.affineIwahoriExponent w p v i := by
      by_cases hv : v = w ∨ v = C.unitary.bar w
      · have hleft : σ v q = p := by
          simpa only [σ, orbitPerm, ite_eq_left hv] using inertSwap_apply_p hqp hp
        have hright : σ v q.rev = p.rev := by
          simp only [σ, orbitPerm, ite_eq_left hv]
          rw [inertSwap_mirror hqp hp q.rev, Fin.rev_rev, inertSwap_apply_p hqp hp]
        simp only [affineIwahoriExponent, ite_eq_left hv, Equiv.Perm.inv_eq_iff_eq,
          hleft, hright]
      · simp [affineIwahoriExponent, hv]
    have heq : C.monomialPi π σ 0 * C.monomialPi π 1 (C.affineIwahoriExponent w q) *
        (C.monomialPi π σ 0)⁻¹ = C.monomialPi π 1 (C.affineIwahoriExponent w p) := by
      simp only [C.monomialPi_inv, C.monomialPi_mul, mul_one, mul_inv_cancel, Pi.zero_apply,
        Pi.inv_apply, zero_add, neg_zero, add_zero, he]
    change C.monomialPi π 1 (C.affineIwahoriExponent w p) ∈ C.reflectionMatrices π
    rw [← heq]
    exact (C.reflectionMatrices π).mul_mem ((C.reflectionMatrices π).mul_mem hs ht)
      ((C.reflectionMatrices π).inv_mem hs)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [LinearOrder C.unitary.W] in
private theorem sum_reflectionExponents_on_orbit (w v : C.unitary.W)
    (hv : v = w ∨ v = C.unitary.bar w) (i : Fin n) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n => p < p.rev),
      contractingExponent p * C.affineIwahoriExponent w p v i = contractingExponent i := by
  have hoff (p : Fin n) (hp : p ≠ i) (hpr : p ≠ i.rev) :
      contractingExponent p * C.affineIwahoriExponent w p v i = 0 := by
    have hi : i ≠ p.rev := fun h => hpr (Fin.rev_eq_iff.mp h.symm)
    simp [affineIwahoriExponent, hv, Ne.symm hp, hi]
  rcases lt_trichotomy i i.rev with hi | hi | hi
  · rw [Finset.sum_eq_single_of_mem i (by simp [hi])]
    · simp [affineIwahoriExponent, hv]
    · intro p hp hpi
      refine hoff p hpi ?_
      intro h
      subst p
      exact (by simpa using hp : i.rev < i).not_gt hi
  · have hz : contractingExponent i = 0 := by simp [contractingExponent, ← hi]
    rw [hz]
    apply Finset.sum_eq_zero
    intro p hp
    refine hoff p ?_ ?_
    · intro h
      subst p
      exact (by simpa using hp : i < i.rev).ne hi
    · intro h
      subst p
      exact (by simpa using hp : i.rev < i).ne hi.symm
  · rw [Finset.sum_eq_single_of_mem i.rev (by simp [hi])]
    · simp [affineIwahoriExponent, hv, Ne.symm hi.ne]
      have h := contractingExponent_add_rev i
      omega
    · intro p hp hpi
      refine hoff p ?_ hpi
      intro h
      subst p
      exact (by simpa using hp : i < i.rev).not_gt hi

include hπ in
/-- The finite reflections and the affine endpoint reflections generate the contracting diagonal. -/
theorem contractingDiagonal_mem_reflection_closure :
    C.contractingDiagonal π ∈ Subgroup.closure (C.iwahoriReflections π) := by
  let : Fintype C.unitary.W := Fintype.ofFinite _
  let W := Finset.univ.filter (fun w : C.unitary.W => w ≤ C.unitary.bar w)
  let P := Finset.univ.filter (fun p : Fin n => p < p.rev)
  let e : C.unitary.W → Fin n → ℤ :=
    ∑ w ∈ W, ∑ p ∈ P, contractingExponent p • C.affineIwahoriExponent w p
  have he : e ∈ C.reflectionExponents π := by
    apply sum_mem
    intro w hw
    apply sum_mem
    intro p hp
    exact (C.reflectionExponents π).zsmul_mem
      (C.affineIwahoriExponent_mem_reflectionExponents π hπ w
        (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hp).2) _
  have heq : e = fun _ i => contractingExponent i := by
    funext v i
    let w := min v (C.unitary.bar v)
    have hw : w ≤ C.unitary.bar w ∧ (v = w ∨ v = C.unitary.bar w) := by
      dsimp [w]
      rcases le_total v (C.unitary.bar v) with h | h
      · rw [min_eq_left h]
        exact ⟨h, Or.inl rfl⟩
      · rw [min_eq_right h, C.unitary.bar_involutive]
        exact ⟨h, Or.inr rfl⟩
    simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem w (by simp [W, hw.1])]
    · exact C.sum_reflectionExponents_on_orbit w v hw.2 i
    · intro z hz hne
      have hz' : z ≤ C.unitary.bar z := (Finset.mem_filter.mp hz).2
      have hv : ¬(v = z ∨ v = C.unitary.bar z) := by
        intro hv
        apply hne
        change z = min v (C.unitary.bar v)
        rcases hv with h | h
        · rw [h, min_eq_left hz']
        · rw [h, C.unitary.bar_involutive, min_eq_right hz']
      simp [affineIwahoriExponent, hv]
  change C.monomialPi π 1 e ∈ C.reflectionMatrices π at he
  have hd : C.toPi (C.contractingDiagonal π) = C.monomialPi π 1 e := by
    funext w
    apply Units.ext
    ext i j
    rw [C.toPi_val, C.monomialPi_entry, heq]
    change C.scalarDiagonal (fun k => ((π ^ contractingExponent k : Sˣ) : S)) w i j =
      if i = j then _ else 0
    rw [C.scalarDiagonal_apply, C.val_componentUnit_zpow]
    split <;> simp_all
  rw [← hd] at he
  obtain ⟨g, hg, hge⟩ := he
  exact C.toPi_injective hge ▸ hg

end Langlands.BaseChange.Unitary.SimilitudeModel
