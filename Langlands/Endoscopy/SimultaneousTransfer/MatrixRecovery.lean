import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Continuous interpolation on clusters of diagonal entries -/

noncomputable section
open Matrix Topology Filter MulOpposite
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
namespace MatrixRecovery

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  {n : Type*} [Fintype n] [DecidableEq n] {B : Type*} [TopologicalSpace B]

/-- A continuous formula which takes a conjugate of the diagonal with entries `b`
    to the corresponding conjugate of the diagonal with entries `d`. -/
private def Recover (b d : B → n → K) : Prop :=
  ∃ P : B × Matrix n n K → Matrix n n K, Continuous P ∧
    ∀ w X Y, X * Y = Y * diagonal (b w) → P (w, X) * Y = Y * diagonal (d w)

variable {b d e : B → n → K}

omit [IsTopologicalRing K] in
private theorem Recover.input : Recover b b := ⟨Prod.snd, continuous_snd, fun _ _ _ h => h⟩

private theorem Recover.scalar {c : B → K} (hc : Continuous c) :
    Recover b (fun w _ => c w) := by
  refine ⟨fun z => c z.1 • (1 : Matrix n n K), (hc.comp continuous_fst).smul continuous_const, ?_⟩
  intro w X Y _
  rw [smul_mul_assoc, one_mul]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, mul_comm]

private theorem Recover.sub (hd : Recover b d) (he : Recover b e) :
    Recover b (fun w i => d w i - e w i) := by
  obtain ⟨P, hp, hp'⟩ := hd
  obtain ⟨Q, hq, hq'⟩ := he
  refine ⟨fun z => P z - Q z, hp.sub hq, ?_⟩
  intro w X Y h
  rw [sub_mul, hp' w X Y h, hq' w X Y h, ← mul_sub, diagonal_sub]

private theorem Recover.mul (hd : Recover b d) (he : Recover b e) :
    Recover b (fun w i => d w i * e w i) := by
  obtain ⟨P, hp, hp'⟩ := hd
  obtain ⟨Q, hq, hq'⟩ := he
  refine ⟨fun z => P z * Q z, hp.mul hq, ?_⟩
  intro w X Y h
  rw [Matrix.mul_assoc, hq' w X Y h, ← Matrix.mul_assoc, hp' w X Y h,
    Matrix.mul_assoc, diagonal_mul_diagonal]

variable [ContinuousInv₀ K] {a : n → K}

private theorem separator (hb : Continuous b)
    (hsep : ∀ w i j, a i ≠ a j → b w i ≠ b w j) (i : n) (s : Finset n) :
    ∃ d, Recover b d ∧ (∀ w, d w i = 1) ∧ ∀ w j, j ∈ s → a i ≠ a j → d w j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Recover.scalar (continuous_const (y := (1 : K))), fun _ => rfl, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨d, hd, hi, he⟩ := ih
    by_cases h : a i = a j
    · refine ⟨d, hd, hi, ?_⟩
      intro w k hk hne
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (hne h).elim
      · exact he w k hk hne
    have ci := (continuous_apply i).comp hb
    have cj := (continuous_apply j).comp hb
    have cinv : Continuous (fun w => (b w i - b w j)⁻¹) :=
      (ci.sub cj).inv₀ (fun w => sub_ne_zero.mpr (hsep w i j h))
    refine ⟨_, hd.mul ((Recover.input.sub (Recover.scalar cj)).mul (Recover.scalar cinv)), ?_, ?_⟩
    · intro w
      dsimp [Function.comp_def]
      rw [hi, one_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hsep w i j h))]
    · intro w k hk hne
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp
      · rw [he w k hk hne, zero_mul]

private theorem interpolate (hb : Continuous b)
    (hsep : ∀ w i j, a i ≠ a j → b w i ≠ b w j) (s : Finset n) :
    ∃ d, Recover b d ∧ ∀ w j, j ∈ s → d w j = a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Recover.scalar (continuous_const (y := (0 : K))), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, hd, he⟩ := ih
    obtain ⟨f, hf, hi, hz⟩ := separator hb hsep i s
    have hc : Recover b (fun _ _ => a i) := Recover.scalar continuous_const
    refine ⟨_, hd.sub (hf.mul (hd.sub hc)), ?_⟩
    intro w j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hi, one_mul, sub_sub_cancel]
    rw [he w j hj]
    by_cases h : a i = a j
    · rw [h, sub_self, mul_zero, sub_zero]
    · rw [hz w j hj h, zero_mul, sub_zero]

variable [T2Space K] [LocallyCompactSpace B]

private theorem compact_val (A : B → GL n K) (ha : Continuous A) (p : B)
    (hp : (A p).val.IsDiag) {C : Set (GL n K)} (hc : IsCompact C) :
    ∃ D : Set (Matrix n n K), IsCompact D ∧ ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ∀ X : GL n K, X⁻¹ * A w * X ∈ C → (X⁻¹ * A p * X).val ∈ D := by
  let b (w : B) := (A w).val.diag
  have hb : Continuous b := (Units.continuous_val.comp ha).matrix_diag
  have he : ∀ᶠ w in 𝓝 p, ∀ i j, b p i ≠ b p j → b w i ≠ b w j := by
    simp only [eventually_all]
    intro i j h
    have hi := ((continuous_apply i).comp hb).continuousAt (x := p)
    have hj := ((continuous_apply j).comp hb).continuousAt (x := p)
    exact (hi.ne_iff_eventually_ne hj).mp h
  obtain ⟨U, hu, hsub, hU⟩ := local_compact_nhds he
  have := isCompact_iff_compactSpace.mp hU
  obtain ⟨d, ⟨P, hP, hPY⟩, hd⟩ := interpolate (hb.comp (continuous_subtype_val : Continuous (fun z : U => z.val)))
    (a := b p) (fun w => hsub w.property) Finset.univ
  refine ⟨_, (isCompact_univ.prod (hc.image Units.continuous_val)).image hP, ?_⟩
  filter_upwards [hu] with w hw
  intro hw' X hx
  let z : U := ⟨w, hw⟩
  let Y := (X⁻¹).val
  let M := (X⁻¹ * A w * X).val
  refine ⟨(z, M), ⟨Set.mem_univ _, _, hx, rfl⟩, ?_⟩
  have hM : M * Y = Y * diagonal ((b ∘ Subtype.val) z) := by
    change (X⁻¹ * A w * X * X⁻¹).val = Y * diagonal (A w).val.diag
    rw [mul_inv_cancel_right, hw'.diagonal_diag]
    rfl
  have eq : d z = b p := funext fun i => hd z i (Finset.mem_univ _)
  have hh := hPY z M Y hM
  rw [eq, show diagonal (b p) = _ from hp.diagonal_diag] at hh
  change P (z, M) = (X⁻¹ * A p).val * X.val
  rw [← show P (z, M) * Y = (X⁻¹ * A p).val from hh, Matrix.mul_assoc,
    show Y * X.val = 1 from X.inv_val, Matrix.mul_one]

/-- Conjugators taking a nearby diagonal matrix into a fixed compact set also take
    the original diagonal matrix into a common compact set, even with repeated entries. -/
theorem compact_conj (A : B → GL n K) (ha : Continuous A) (p : B)
    (hp : (A p).val.IsDiag) (hp' : ((A p)⁻¹).val.IsDiag)
    {C : Set (GL n K)} (hc : IsCompact C) :
    ∃ D : Set (GL n K), IsCompact D ∧ ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ((A w)⁻¹).val.IsDiag → ∀ X : GL n K, X⁻¹ * A w * X ∈ C → X⁻¹ * A p * X ∈ D := by
  obtain ⟨S, hS, hs⟩ := compact_val A ha p hp hc
  obtain ⟨T, hT, ht⟩ := compact_val (fun w => (A w)⁻¹) ha.inv p hp' (hc.image continuous_inv)
  have hst := hS.prod (hT.image opHomeomorph.continuous)
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage hst, ?_⟩
  filter_upwards [hs, ht] with w hw hw'
  intro h h' X hx
  refine ⟨hw h X hx, _, hw' h' X ⟨_, hx, ?_⟩, ?_⟩
  · simp [mul_assoc]
  · change op (X⁻¹ * (A p)⁻¹ * X).val = op ((X⁻¹ * A p * X)⁻¹).val
    simp [mul_assoc]

end MatrixRecovery
end Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
