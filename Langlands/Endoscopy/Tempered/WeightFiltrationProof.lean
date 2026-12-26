import Langlands.Endoscopy.Tempered.WeightFiltrationStatement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Homogeneous reduction for filtered matrix spaces -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

namespace WeightFiltration
variable {F ι : Type} [Field F] [Fintype ι]
  (h : Matrix ι ι F)

private abbrev W (i : ℤ) := Module.End.eigenspace h.mulVecLin (i : F)

private def supported (s : Finset ℤ) (z : Matrix ι ι F) : Prop :=
  ∀ i : ℤ, ∀ u ∈ W h i, z *ᵥ u ∈ ⨆ j : {j : ℤ // j - i ∈ s}, W h j.val

private def shift (z : Matrix ι ι F) (a : ℤ) := h * z - z * h - (a : F) • z

private theorem erase {s : Finset ℤ} {z : Matrix ι ι F}
    (hs : supported h s z) (a : ℤ) : supported h (s.erase a) (shift h z a) := by
  intro i u hu
  have he : h *ᵥ u = (i : F) • u := Module.End.mem_eigenspace_iff.mp hu
  let R := ⨆ j : {j : ℤ // j - i ∈ s.erase a}, W h j.val
  have haux : ∀ v ∈ ⨆ j : {j : ℤ // j - i ∈ s}, W h j.val,
      h *ᵥ v - (i : F) • v - (a : F) • v ∈ R := by
    intro v hv
    refine Submodule.iSup_induction _ (motive := fun w =>
      h *ᵥ w - (i : F) • w - (a : F) • w ∈ R) hv ?_ (by simp) ?_
    · intro j w hw
      have hj : h *ᵥ w = (j.val : F) • w := Module.End.mem_eigenspace_iff.mp hw
      rw [hj, ← sub_smul, ← sub_smul, ← Int.cast_sub, ← Int.cast_sub]
      by_cases ho : j.val - i = a
      · simp [ho]
      exact R.smul_mem _ ((le_iSup (fun k : {j : ℤ // j - i ∈ s.erase a} => W h k.val)
        ⟨j.val, Finset.mem_erase.mpr ⟨ho,j.property⟩⟩ : W h j.val ≤ R) hw)
    · intro v w hv hw
      rw [mulVec_add, smul_add, smul_add, add_sub_add_comm, add_sub_add_comm]
      exact R.add_mem hv hw
  simp only [shift, sub_mulVec, smul_mulVec, ← mulVec_mulVec, he, mulVec_smul]
  exact haux _ (hs i u hu)

private theorem empty (ht : (⨆ i, W h i) = ⊤) {z : Matrix ι ι F}
    (hs : supported h ∅ z) : z = 0 := by
  apply mulVec_injective
  funext u
  rw [zero_mulVec]
  refine Submodule.iSup_induction _ (motive := fun v => z *ᵥ v = 0)
    (show u ∈ ⨆ i, W h i by rw [ht]; trivial) ?_ (mulVec_zero _) ?_
  · intro i v hv
    have he : (⨆ j : {j : ℤ // j - i ∈ (∅ : Finset ℤ)}, W h j.val) ≤ ⊥ :=
      iSup_le fun j => (Finset.notMem_empty _ j.property).elim
    exact he (hs i v hv)
  · intro v w hv hw
    rw [mulVec_add, hv, hw, zero_add]

variable [CharZero F]

private theorem reduce (ht : (⨆ i, W h i) = ⊤)
    (P Q : Matrix ι ι F → Prop) (T : ℤ → Prop)
    (hp : ∀ z, P z → ∀ a, P (shift h z a))
    (hq : Q 0) (hlin : ∀ c : F, ∀ u v, Q u → Q v → Q (c • (u - v)))
    (hom : ∀ a, T a → ∀ z, P z → h * z - z * h = (a : F) • z → Q z)
    (s : Finset ℤ) (hs : ∀ a ∈ s, T a) (z : Matrix ι ι F) (hz : P z)
    (hd : supported h s z) : Q z := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · rwa [empty h ht hd]
    by_cases hn : ∃ b ∈ s, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hn
      have aux (e : ℤ) (he : e ∈ s) : Q (shift h z e) :=
        ih (s.erase e) (Finset.erase_ssubset he) (fun d hd => hs d (Finset.mem_of_mem_erase hd))
          _ (hp z hz e) (erase h hd e)
      have hne : (b : F) - (a : F) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hba)
      have he := hlin ((b : F) - (a : F))⁻¹ _ _ (aux a ha) (aux b hb)
      rwa [shift, shift, sub_sub_sub_cancel_left, ← sub_smul, inv_smul_smul₀ hne] at he
    · apply hom a (hs _ ha) z hz
      apply sub_eq_zero.mp
      have hem : s.erase a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd =>
        hn ⟨d,(Finset.mem_erase.mp hd).2,(Finset.mem_erase.mp hd).1⟩
      exact empty h ht (hem ▸ erase h hd a)

private theorem induction_on (ht : (⨆ i, W h i) = ⊤)
    (P Q : Matrix ι ι F → Prop) (T : ℤ → Prop)
    (hp : ∀ z, P z → ∀ a, P (shift h z a))
    (hq : Q 0) (hlin : ∀ c : F, ∀ u v, Q u → Q v → Q (c • (u - v)))
    (hom : ∀ a, T a → ∀ z, P z → h * z - z * h = (a : F) • z → Q z)
    (z : Matrix ι ι F) (hz : P z)
    (hd : ∀ i : ℤ, ∀ u ∈ W h i, z *ᵥ u ∈ ⨆ j : {j : ℤ // T (j - i)}, W h j.val) : Q z := by
  classical
  let H := {i : ℤ | Module.End.HasEigenvalue h.mulVecLin (i : F)}
  have hf : H.Finite :=
    (Module.End.finite_hasEigenvalue h.mulVecLin).preimage Int.cast_injective.injOn
  let B := (fun ij : ℤ × ℤ => ij.1 - ij.2) '' (H ×ˢ H)
  have hb : B.Finite := (hf.prod hf).image _
  let s := hb.toFinset.filter T
  refine reduce h ht P Q T hp hq hlin hom s (fun a ha => (Finset.mem_filter.mp ha).2) z hz ?_
  intro i u hu
  by_cases hu₀ : u = 0
  · simp [hu₀]
  have hi : i ∈ H := Module.End.hasEigenvalue_of_hasEigenvector ⟨hu,hu₀⟩
  suffices (⨆ j : {j : ℤ // T (j - i)}, W h j.val) ≤
      ⨆ j : {j : ℤ // j - i ∈ s}, W h j.val from this (hd i u hu)
  apply iSup_le
  intro j v hv
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have hj : j.val ∈ H := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv,hv₀⟩
  have hm : j.val - i ∈ s := Finset.mem_filter.mpr
    ⟨hb.mem_toFinset.mpr ⟨(j.val,i),⟨hj,hi⟩,rfl⟩,j.property⟩
  exact (le_iSup (fun a : {j : ℤ // j - i ∈ s} => W h a.val) ⟨j.val,hm⟩ :
    W h j.val ≤ _) hv

private theorem all_degrees (ht : (⨆ i, W h i) = ⊤)
    (P Q : Matrix ι ι F → Prop) (hp : ∀ z, P z → ∀ a, P (shift h z a))
    (hq : Q 0) (hlin : ∀ c : F, ∀ u v, Q u → Q v → Q (c • (u - v)))
    (hom : ∀ a : ℤ, ∀ z, P z → h * z - z * h = (a : F) • z → Q z)
    (z : Matrix ι ι F) (hz : P z) : Q z := by
  refine induction_on h ht P Q (fun _ => True) hp hq hlin (fun a _ => hom a) z hz ?_
  intro i u hu
  have he : (⨆ j, W h j) ≤ ⨆ j : {j : ℤ // True}, W h j.val :=
    iSup_le fun j => le_iSup (fun a : {j : ℤ // True} => W h a.val) ⟨j,trivial⟩
  exact he (by rw [ht]; trivial)

private theorem filtered (ht : (⨆ i, W h i) = ⊤)
    (L : Submodule F (Matrix ι ι F)) (hl : ∀ z ∈ L, h * z - z * h ∈ L)
    (k : ℤ) (Q : Matrix ι ι F → Prop)
    (hq : Q 0) (hlin : ∀ c : F, ∀ u v, Q u → Q v → Q (c • (u - v)))
    (hom : ∀ a : ℤ, k ≤ a → ∀ z ∈ L, h * z - z * h = (a : F) • z → Q z)
    (z : Matrix ι ι F) (hz : z ∈ L) (hk : z ∈ weightMaps (W h) k) : Q z := by
  refine induction_on h ht (· ∈ L) Q (k ≤ ·)
    (fun y hy a => L.sub_mem (hl _ hy) (L.smul_mem _ hy)) hq hlin hom z hz ?_
  intro i u hu
  have he : gradeAtLeast (W h) (i + k) ≤ ⨆ j : {j : ℤ // k ≤ j - i}, W h j.val :=
    iSup_le fun j => le_iSup (fun a : {j : ℤ // k ≤ j - i} => W h a.val)
      ⟨j.val, by have := j.property; omega⟩
  have hi : W h i ≤ gradeAtLeast (W h) i :=
    le_iSup (fun a : {j : ℤ // i ≤ j} => W h a.val) ⟨i, le_rfl⟩
  exact he (hk i u (hi hu))

omit [CharZero F] in
private theorem homogeneous {z : Matrix ι ι F} {a k : ℤ} (ha : k ≤ a)
    (he : h * z - z * h = (a : F) • z) : z ∈ weightMaps (W h) k := by
  intro i u hu
  refine Submodule.iSup_induction _ (motive := fun v =>
    z *ᵥ v ∈ gradeAtLeast (W h) (i + k)) hu ?_ (by simp) ?_
  · intro j v hv
    have hj : h *ᵥ v = (j.val : F) • v := Module.End.mem_eigenspace_iff.mp hv
    have hd : W h (j.val + a) ≤ gradeAtLeast (W h) (i + k) :=
      le_iSup (fun r : {r : ℤ // i + k ≤ r} => W h r.val) ⟨j.val+a,add_le_add j.property ha⟩
    apply hd
    apply Module.End.mem_eigenspace_iff.mpr
    change h *ᵥ (z *ᵥ v) = _
    rw [mulVec_mulVec, sub_eq_iff_eq_add.mp he, add_mulVec, smul_mulVec, ← mulVec_mulVec, hj,
      mulVec_smul, Int.cast_add, add_smul, add_comm]
  · intro v w hv hw
    rw [mulVec_add]
    exact Submodule.add_mem _ hv hw

omit [CharZero F] in
private theorem cyclic (z y : Matrix ι ι F) :
    ((h * z - z * h) * y).trace = -(z * (h * y - y * h)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
    trace_mul_cycle z y h, neg_sub]

private theorem orthogonal {z y : Matrix ι ι F} {a b : ℤ}
    (he : h * z - z * h = (a : F) • z) (hf : h * y - y * h = (b : F) • y)
    (hne : a + b ≠ 0) : (z * y).trace = 0 := by
  have hc := cyclic h z y
  rw [he, hf, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul] at hc
  have hn : (↑(a + b : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr hne
  exact (mul_eq_zero.mp (show (↑(a + b : ℤ) : F) * (z * y).trace = 0 by
    rw [Int.cast_add, add_mul, hc, neg_add_cancel])).resolve_left hn

private theorem duality (ht : (⨆ i, W h i) = ⊤) (L : Submodule F (Matrix ι ι F))
    (hl : ∀ z ∈ L, h * z - z * h ∈ L)
    (hn : ∀ z ∈ L, (∀ y ∈ L, (z * y).trace = 0) → z = 0)
    (k : ℤ) (z : Matrix ι ι F) (hz : z ∈ L) :
    z ∈ weightMaps (W h) k ↔
      ∀ y ∈ L, y ∈ weightMaps (W h) (1 - k) → (z * y).trace = 0 := by
  constructor
  · intro hk y hy hyk
    refine filtered h ht L hl k (fun u => (u * y).trace = 0) (by simp) ?_ ?_ z hz hk
    · intro c u v hu hv
      rw [smul_mul_assoc, trace_smul, sub_mul, trace_sub, hu, hv, sub_zero, smul_zero]
    intro a ha u _ he
    refine filtered h ht L hl (1 - k) (fun v => (u * v).trace = 0) (by simp) ?_ ?_ y hy hyk
    · intro c v w hv hw
      rw [mul_smul_comm, trace_smul, mul_sub, trace_sub, hv, hw, sub_zero, smul_zero]
    exact fun b hb v _ hf => orthogonal h he hf (by omega)
  · intro hz'
    let P (u : Matrix ι ι F) := u ∈ L ∧ ∀ b : ℤ, 1 - k ≤ b → ∀ y ∈ L,
      h * y - y * h = (b : F) • y → (u * y).trace = 0
    let R := weightMaps (W h) k
    refine all_degrees h ht P (· ∈ R) ?_ R.zero_mem
      (fun c _ _ hu hv => R.smul_mem c (R.sub_mem hu hv)) ?_ z
      ⟨hz,fun b hb y hy hf => hz' y hy (homogeneous h hb hf)⟩
    · intro u hu a
      refine ⟨L.sub_mem (hl _ hu.1) (L.smul_mem _ hu.1), ?_⟩
      intro b hb y hy hf
      rw [shift, sub_mul, trace_sub, cyclic, hf, mul_smul_comm, smul_mul_assoc,
        trace_smul, trace_smul, hu.2 b hb y hy hf, smul_zero, smul_zero, neg_zero, sub_zero]
    intro a u hu he
    rcases le_or_gt k a with ha | ha
    · exact homogeneous h ha he
    suffices u = 0 by rw [this]; exact R.zero_mem
    refine hn u hu.1 fun y hy => all_degrees h ht (· ∈ L) (fun v => (u * v).trace = 0)
      (fun v hv b => L.sub_mem (hl _ hv) (L.smul_mem _ hv)) (by simp) ?_ ?_ y hy
    · intro c v w hv hw
      rw [mul_smul_comm, trace_smul, mul_sub, trace_sub, hv, hw, sub_zero, smul_zero]
    intro b v hv hf
    rcases le_or_gt (1-k) b with hb | hb
    · exact hu.2 b hb v hv hf
    exact orthogonal h he hf (by omega)

end WeightFiltration

open WeightFiltration in
/-- The annihilator of a filtration step and lifts in positive degrees. -/
theorem weightFiltration : WeightFiltrationStatement := by
  intro F ι _ _ _ _ h x L hl hn W ht hp
  refine ⟨duality h ht L hl hn, ?_⟩
  intro k hk z hz hzk
  let R := weightMaps W (k - 2)
  refine filtered h ht L hl k (fun u => ∃ y ∈ L, y ∈ R ∧ x * y - y * x = u)
    ⟨0,L.zero_mem,R.zero_mem,by simp⟩ ?_ ?_ z hz hzk
  · rintro c _ _ ⟨u,hu,hu',rfl⟩ ⟨v,hv,hv',rfl⟩
    refine ⟨c • (u - v),L.smul_mem _ (L.sub_mem hu hv),R.smul_mem _ (R.sub_mem hu' hv'),?_⟩
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul, sub_sub_sub_comm]
  · intro a ha u hu he
    obtain ⟨v,hv,hf,hx⟩ := hp a (hk.trans_le ha) u hu he
    exact ⟨v,hv,homogeneous h (show k - 2 ≤ a - 2 by omega) hf,hx⟩

end Langlands.Endoscopy.Tempered
