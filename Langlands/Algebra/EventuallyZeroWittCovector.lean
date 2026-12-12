import Langlands.Algebra.TruncatedWittVerschiebung
import Mathlib.Algebra.Colimit.DirectLimit

/-! # Eventually zero Witt covectors over a perfect base -/

noncomputable section

namespace Langlands.WittCovector

universe u v

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (R : Type v) [CommRing R] [CharP R p] [Algebra k R]

local notation "W" => WittVector p
local notation "Wₙ" => TruncatedWittVector p

/-- The length-`n + 1` presentation of finite covectors, tagged by its scalar field. -/
def Stage (p : ℕ) (_k : Type u) (R : Type v) (n : ℕ) : Type v :=
  TruncatedWittVector p (n + 1) R

instance stageCommRing (n : ℕ) : CommRing (Stage p k R n) :=
  inferInstanceAs (CommRing (Wₙ (n + 1) R))

/-- Inverse Witt Frobenius iterated according to the length of the covector. -/
def inverseFrobeniusIter : ℕ → (W k ≃+* W k)
  | 0 => RingEquiv.refl _
  | n + 1 => (inverseFrobeniusIter n).trans (WittVector.frobeniusEquiv p k).symm

private def wittScalar (n : ℕ) : W k →+* W R :=
  (WittVector.map (algebraMap k R)).comp (inverseFrobeniusIter p k n).toRingHom

/-- A length-`n + 1` covector uses the `n`th inverse Frobenius twist of the scalar. -/
def stageScalar (n : ℕ) : W k →+* Stage p k R n :=
  (WittVector.truncate (n + 1)).comp (wittScalar p k R n)

instance stageModule (n : ℕ) : Module (W k) (Stage p k R n) :=
  Module.compHom (Stage p k R n) (stageScalar p k R n)

private theorem wittScalar_succ (n : ℕ) (a : W k) :
    WittVector.frobenius (wittScalar p k R (n + 1) a) = wittScalar p k R n a := by
  let e := WittVector.frobeniusEquiv p k
  let b := inverseFrobeniusIter p k n a
  let f : W k →+* W R := WittVector.map (algebraMap k R)
  change WittVector.frobenius (f (e.symm b)) = f b
  have h (z : W k) : WittVector.frobenius (f z) = f (WittVector.frobenius z) := by
    apply WittVector.ext
    intro i
    simp only [f, WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]
  exact (h (e.symm b)).trans (congrArg f (e.apply_symm_apply b))

/-- Padding a covector on the left by zero is linear for the twisted scalars. -/
def stageStep (n : ℕ) : Stage p k R n →ₗ[W k] Stage p k R (n + 1) where
  toFun := TruncatedWitt.verschiebung (n + 1)
  map_add' := (TruncatedWitt.verschiebung (p := p) (R := R) (n + 1)).map_add
  map_smul' a x := by
    let z : Wₙ (n + 1) R := x
    change TruncatedWitt.verschiebung (n + 1)
        (WittVector.truncate (n + 1) (wittScalar p k R n a) * z) =
      WittVector.truncate (n + 1 + 1) (wittScalar p k R (n + 1) a) *
        TruncatedWitt.verschiebung (n + 1) z
    rw [mul_comm _ z, mul_comm _ (TruncatedWitt.verschiebung _ z),
      ← wittScalar_succ p k R n a, TruncatedWitt.verschiebung_mul_frobenius]

theorem stageStep_injective (n : ℕ) : Function.Injective (stageStep p k R n) :=
  TruncatedWitt.verschiebung_injective (n + 1)

/-- The transition along a length inequality pads with as many zeroes as needed. -/
def transition (i j : ℕ) (h : i ≤ j) : Stage p k R i →ₗ[W k] Stage p k R j :=
  Nat.leRecOn h (fun {l} f => (stageStep p k R l).comp f) LinearMap.id

@[simp]
theorem transition_refl (i : ℕ) :
    transition p k R i i le_rfl = LinearMap.id := by
  rw [transition, Nat.leRecOn_self]

theorem transition_succ {i j : ℕ} (h : i ≤ j) :
    transition p k R i (j + 1) (h.trans (Nat.le_succ j)) =
      (stageStep p k R j).comp (transition p k R i j h) := by
  rw [transition, Nat.leRecOn_succ h]
  rfl

theorem transition_succ_self (n : ℕ) :
    transition p k R n (n + 1) (Nat.le_succ n) = stageStep p k R n := by
  rw [transition_succ p k R le_rfl, transition_refl, LinearMap.comp_id]

instance stageDirected :
    DirectedSystem (Stage p k R) fun i j h => transition p k R i j h where
  map_self {_} x := by rw [transition_refl]; rfl
  map_map {l j i} hij hjl x := by
    induction l, hjl using Nat.le_induction with
    | base => rw [transition_refl]; rfl
    | succ l h ih =>
      rw [transition_succ p k R h, transition_succ p k R (hij.trans h),
        LinearMap.comp_apply, LinearMap.comp_apply, ih]

theorem transition_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (transition p k R i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_refl]; exact fun _ _ he => he
  | succ j h ih =>
    rw [transition_succ p k R h]
    exact (stageStep_injective p k R j).comp ih

/-- The eventually zero covectors with Witt scalar action are the direct limit
of the truncated Witt stages under Verschiebung. -/
def EventuallyZero : Type v := DirectLimit (Stage p k R) (transition p k R)

instance : AddCommGroup (EventuallyZero p k R) :=
  inferInstanceAs (AddCommGroup (DirectLimit (Stage p k R) (transition p k R)))

instance : Module (W k) (EventuallyZero p k R) :=
  inferInstanceAs (Module (W k) (DirectLimit (Stage p k R) (transition p k R)))

/-- Include a truncated Witt vector as a covector with its last entry at index zero. -/
def ofStage (n : ℕ) : Stage p k R n →ₗ[W k] EventuallyZero p k R :=
  DirectLimit.Module.of (W k) ℕ (Stage p k R) (transition p k R) n

@[simp]
theorem ofStage_transition {i j : ℕ} (h : i ≤ j) (x : Stage p k R i) :
    ofStage p k R j (transition p k R i j h x) = ofStage p k R i x :=
  DirectLimit.Module.of_f

theorem ofStage_injective (n : ℕ) : Function.Injective (ofStage p k R n) :=
  DirectLimit.mk_injective _ (transition_injective p k R) n

theorem exists_ofStage (z : EventuallyZero p k R) : ∃ n x, z = ofStage p k R n x :=
  DirectLimit.exists_eq_mk _ z

private def stageCoeff (n : ℕ) (x : Stage p k R n) (i : ℕ) : R :=
  if h : i ≤ n then (x : Wₙ (n + 1) R).coeff ⟨n - i, by omega⟩ else 0

private theorem stageCoeff_step (n : ℕ) (x : Stage p k R n) (i : ℕ) :
    stageCoeff p k R (n + 1) (stageStep p k R n x) i = stageCoeff p k R n x i := by
  unfold stageCoeff
  by_cases h : i ≤ n
  · rw [dite_eq_left h, dite_eq_left (h.trans (Nat.le_succ n))]
    have he : (⟨n + 1 - i, by omega⟩ : Fin (n + 1 + 1)) =
        (⟨n - i, by omega⟩ : Fin (n + 1)).succ := by
      apply Fin.ext
      change n + 1 - i = n - i + 1
      omega
    rw [he]
    exact TruncatedWitt.verschiebung_coeff_succ x _
  · rw [dite_eq_right h]
    by_cases h' : i ≤ n + 1
    · rw [dite_eq_left h']
      have he : i = n + 1 := by omega
      subst i
      have hzero : (⟨n + 1 - (n + 1), by omega⟩ : Fin (n + 1 + 1)) = 0 := by
        apply Fin.ext
        simp
      rw [hzero]
      exact TruncatedWitt.verschiebung_coeff_zero (n + 1) x
    · rw [dite_eq_right h']

private theorem stageCoeff_transition {n m : ℕ} (h : n ≤ m) (x : Stage p k R n) (i : ℕ) :
    stageCoeff p k R m (transition p k R n m h x) i = stageCoeff p k R n x i := by
  induction m, h using Nat.le_induction with
  | base => rw [transition_refl, LinearMap.id_apply]
  | succ m hm ih =>
    rw [transition_succ p k R hm, LinearMap.comp_apply, stageCoeff_step, ih]

/-- The coefficient at index `i` is the entry labelled `-i` in covector notation. -/
def coeff (z : EventuallyZero p k R) (i : ℕ) : R :=
  DirectLimit.lift (transition p k R) (fun n x => stageCoeff p k R n x i)
    (fun _ _ h x => (stageCoeff_transition p k R h x i).symm) z

@[simp]
theorem coeff_ofStage (n : ℕ) (x : Stage p k R n) (i : ℕ) :
    coeff p k R (ofStage p k R n x) i =
      if h : i ≤ n then (x : Wₙ (n + 1) R).coeff ⟨n - i, by omega⟩ else 0 :=
  rfl

theorem coeff_eventuallyZero (z : EventuallyZero p k R) :
    ∃ n, ∀ i > n, coeff p k R z i = 0 := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
  exact ⟨n, fun i h => dite_eq_right h.not_ge⟩

theorem ext {z w : EventuallyZero p k R} (h : ∀ i, coeff p k R z i = coeff p k R w i) :
    z = w := by
  obtain ⟨n, x, y, hx, hy⟩ := DirectLimit.exists_eq_mk₂ (transition p k R) z w
  change z = ofStage p k R n x at hx
  change w = ofStage p k R n y at hy
  subst z w
  congr 1
  apply TruncatedWittVector.ext
  intro i
  let j := n - i.val
  have hj : j ≤ n := Nat.sub_le _ _
  have he : (⟨n - j, by omega⟩ : Fin (n + 1)) = i := by
    apply Fin.ext
    change n - (n - i.val) = i.val
    omega
  simpa only [coeff_ofStage, dite_eq_left hj, he] using h j

/-- The underlying covectors are exactly the eventually zero sequences,
with indices counted from the last Witt coordinate. -/
def coeffEquiv :
    EventuallyZero p k R ≃ {s : ℕ → R // ∃ n, ∀ i > n, s i = 0} := by
  refine Equiv.ofBijective (fun z => ⟨coeff p k R z, coeff_eventuallyZero p k R z⟩) ⟨?_, ?_⟩
  · intro z w h
    exact ext p k R (congrFun (congrArg Subtype.val h))
  · rintro ⟨s, n, hs⟩
    let x : Stage p k R n := TruncatedWittVector.mk p fun j : Fin (n + 1) => s (n - j.val)
    refine ⟨ofStage p k R n x, Subtype.ext (funext fun i => ?_)⟩
    change coeff p k R (ofStage p k R n x) i = s i
    rw [coeff_ofStage]
    by_cases h : i ≤ n
    · rw [dite_eq_left h]
      change s (n - (n - i)) = s i
      congr 1
      omega
    · rw [dite_eq_right h, hs i (lt_of_not_ge h)]

end Langlands.WittCovector
