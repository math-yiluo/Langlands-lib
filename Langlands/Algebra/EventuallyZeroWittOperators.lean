import Langlands.Algebra.EventuallyZeroWittCovector

/-! # Frobenius and Verschiebung on eventually zero Witt covectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.WittCovector

universe u v

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (R : Type v) [CommRing R] [CharP R p] [Algebra k R]

local notation "W" => WittVector p
local notation "Wₙ" => TruncatedWittVector p
local notation "σ" => WittVector.frobeniusEquiv p k

private theorem inverseFrobeniusIter_comm (n : ℕ) (a : W k) :
    inverseFrobeniusIter p k n (σ a) = σ (inverseFrobeniusIter p k n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [inverseFrobeniusIter, RingEquiv.trans_apply] at *
    rw [ih, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

private def scalarLift (n : ℕ) (a : W k) : W R :=
  WittVector.map (algebraMap k R) (inverseFrobeniusIter p k n a)

private theorem frobenius_scalarLift (n : ℕ) (a : W k) :
    WittVector.frobenius (scalarLift p k R n a) = scalarLift p k R n (σ a) := by
  unfold scalarLift
  rw [inverseFrobeniusIter_comm]
  apply WittVector.ext
  intro i
  have he (a : W k) : σ a = WittVector.frobenius a := rfl
  simp only [he, WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]

private def stageFrobenius (n : ℕ) : Stage p k R n →ₛₗ[(σ).toRingHom] Stage p k R n where
  toFun := TruncatedWitt.frobenius (n + 1)
  map_add' := (TruncatedWitt.frobenius (p := p) (R := R) (n + 1)).map_add
  map_smul' a x := by
    let z : Wₙ (n + 1) R := x
    change TruncatedWitt.frobenius (n + 1) (WittVector.truncate (n + 1) (scalarLift p k R n a) * z) =
      WittVector.truncate (n + 1) (scalarLift p k R n (σ a)) * TruncatedWitt.frobenius (n + 1) z
    rw [map_mul, TruncatedWitt.frobenius_truncate, frobenius_scalarLift]

omit [CharP R p] in
private theorem verschiebungEnd_projection (n : ℕ) (x : Wₙ n R) (a : W R) :
    TruncatedWitt.verschiebungEnd n (x * WittVector.truncate n (WittVector.frobenius a)) =
      TruncatedWitt.verschiebungEnd n x * WittVector.truncate n a := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [← map_mul, TruncatedWitt.verschiebungEnd_truncate, WittVector.verschiebung_mul_frobenius,
    map_mul, TruncatedWitt.verschiebungEnd_truncate]

private def stageVerschiebung (n : ℕ) : Stage p k R n →ₛₗ[(σ).symm.toRingHom] Stage p k R n where
  toFun := TruncatedWitt.verschiebungEnd (n + 1)
  map_add' := (TruncatedWitt.verschiebungEnd (p := p) (R := R) (n + 1)).map_add
  map_smul' a x := by
    let z : Wₙ (n + 1) R := x
    let b := scalarLift p k R n ((σ).symm a)
    have hb : WittVector.frobenius b = scalarLift p k R n a := by
      change WittVector.frobenius (scalarLift p k R n ((σ).symm a)) = _
      rw [frobenius_scalarLift, RingEquiv.apply_symm_apply]
    change TruncatedWitt.verschiebungEnd (n + 1) (WittVector.truncate (n + 1) (scalarLift p k R n a) * z) =
      WittVector.truncate (n + 1) b * TruncatedWitt.verschiebungEnd (n + 1) z
    rw [mul_comm _ z, mul_comm _ (TruncatedWitt.verschiebungEnd _ z), ← hb, verschiebungEnd_projection]

private theorem stageFrobenius_step (n : ℕ) (x : Stage p k R n) :
    stageFrobenius p k R (n + 1) (stageStep p k R n x) =
      stageStep p k R n (stageFrobenius p k R n x) := by
  let z : Wₙ (n + 1) R := x
  change TruncatedWitt.frobenius (n + 1 + 1) (TruncatedWitt.verschiebung (n + 1) z) =
    TruncatedWitt.verschiebung (n + 1) (TruncatedWitt.frobenius (n + 1) z)
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p (n + 1) R z
  rw [TruncatedWitt.verschiebung_truncate, TruncatedWitt.frobenius_truncate,
    TruncatedWitt.frobenius_truncate, TruncatedWitt.verschiebung_truncate,
    WittVector.verschiebung_frobenius_comm]

private theorem stageVerschiebung_step (n : ℕ) (x : Stage p k R n) :
    stageVerschiebung p k R (n + 1) (stageStep p k R n x) =
      stageStep p k R n (stageVerschiebung p k R n x) := by
  let z : Wₙ (n + 1) R := x
  change TruncatedWitt.verschiebungEnd (n + 1 + 1) (TruncatedWitt.verschiebung (n + 1) z) =
    TruncatedWitt.verschiebung (n + 1) (TruncatedWitt.verschiebungEnd (n + 1) z)
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p (n + 1) R z
  rw [TruncatedWitt.verschiebung_truncate, TruncatedWitt.verschiebungEnd_truncate,
    TruncatedWitt.verschiebungEnd_truncate, TruncatedWitt.verschiebung_truncate]

private theorem compatible_transitions {P : Type*}
    (g : ∀ n, Stage p k R n → P)
    (hstep : ∀ n x, g (n + 1) (stageStep p k R n x) = g n x) :
    ∀ i j (h : i ≤ j) x, g i x = g j (transition p k R i j h x) := by
  intro i j h x
  induction j, h using Nat.le_induction with
  | base => rw [transition_refl, LinearMap.id_apply]
  | succ j h ih => rw [transition_succ p k R h, LinearMap.comp_apply, hstep, ← ih]

private def liftSemilinear {P : Type*} [AddCommGroup P] [Module (W k) P]
    {τ : W k →+* W k} (g : ∀ n, Stage p k R n →ₛₗ[τ] P)
    (hstep : ∀ n x, g (n + 1) (stageStep p k R n x) = g n x) :
    EventuallyZero p k R →ₛₗ[τ] P where
  toFun := DirectLimit.lift (transition p k R) (g · ·)
    (compatible_transitions p k R (g · ·) hstep)
  map_add' := DirectLimit.lift_add g (compatible_transitions p k R (g · ·) hstep)
  map_smul' a z := by
    obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
    rw [← (ofStage p k R n).map_smul]
    exact (g n).map_smulₛₗ a x

private def liftStageOperator {τ : W k →+* W k}
    (g : ∀ n, Stage p k R n →ₛₗ[τ] Stage p k R n)
    (hstep : ∀ n x, g (n + 1) (stageStep p k R n x) = stageStep p k R n (g n x)) :
    EventuallyZero p k R →ₛₗ[τ] EventuallyZero p k R :=
  liftSemilinear p k R (fun n => (ofStage p k R n).comp (g n)) (fun n x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hstep n x]
    exact (congrArg (ofStage p k R (n + 1))
      (LinearMap.congr_fun (transition_succ_self p k R n).symm (g n x))).trans
        (ofStage_transition p k R (Nat.le_succ n) (g n x)))

/-- Witt covector Frobenius raises each entry to its `p`th power. -/
def frobenius : EventuallyZero p k R →ₛₗ[(σ).toRingHom] EventuallyZero p k R :=
  liftStageOperator p k R (stageFrobenius p k R) (stageFrobenius_step p k R)

/-- Witt covector Verschiebung discards entry zero and shifts the other
entries one step to the right. -/
def verschiebung : EventuallyZero p k R →ₛₗ[(σ).symm.toRingHom] EventuallyZero p k R :=
  liftStageOperator p k R (stageVerschiebung p k R) (stageVerschiebung_step p k R)

@[simp]
theorem frobenius_ofStage (n : ℕ) (x : Stage p k R n) :
    frobenius p k R (ofStage p k R n x) =
      ofStage p k R n (stageFrobenius p k R n x) :=
  rfl

@[simp]
theorem verschiebung_ofStage (n : ℕ) (x : Stage p k R n) :
    verschiebung p k R (ofStage p k R n x) =
      ofStage p k R n (stageVerschiebung p k R n x) :=
  rfl

theorem frobenius_coeff (z : EventuallyZero p k R) (i : ℕ) :
    coeff p k R (frobenius p k R z) i = coeff p k R z i ^ p := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
  rw [frobenius_ofStage, coeff_ofStage, coeff_ofStage]
  by_cases h : i ≤ n
  · rw [dite_eq_left h, dite_eq_left h]
    exact TruncatedWitt.map_coeff (_root_.frobenius R p) x _
  · rw [dite_eq_right h, dite_eq_right h, zero_pow (Fact.out : Nat.Prime p).ne_zero]

theorem verschiebung_coeff (z : EventuallyZero p k R) (i : ℕ) :
    coeff p k R (verschiebung p k R z) i = coeff p k R z (i + 1) := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
  rw [verschiebung_ofStage, coeff_ofStage, coeff_ofStage]
  by_cases h : i + 1 ≤ n
  · have hi : i ≤ n := by omega
    rw [dite_eq_left hi, dite_eq_left h]
    let z : Wₙ (n + 1) R := x
    change (TruncatedWitt.verschiebungEnd (n + 1) z).coeff ⟨n - i, by omega⟩ = _
    have he : (⟨n - i, by omega⟩ : Fin (n + 1)).castLE (Nat.le_succ (n + 1)) =
        (⟨n - (i + 1), by omega⟩ : Fin (n + 1)).succ := by
      apply Fin.ext
      change n - i = n - (i + 1) + 1
      omega
    change TruncatedWittVector.coeff ⟨n - i, by omega⟩
      (TruncatedWittVector.truncate (Nat.le_succ (n + 1)) (TruncatedWitt.verschiebung (n + 1) z)) = _
    rw [TruncatedWittVector.coeff_truncate, he, TruncatedWitt.verschiebung_coeff_succ]
  · rw [dite_eq_right h]
    by_cases hi : i ≤ n
    · rw [dite_eq_left hi]
      have he : i = n := by omega
      subst i
      let z : Wₙ (n + 1) R := x
      change (TruncatedWitt.verschiebungEnd (n + 1) z).coeff ⟨n - n, by omega⟩ = 0
      have hz : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by
        apply Fin.ext
        simp
      rw [hz]
      exact TruncatedWitt.verschiebung_coeff_zero (n + 1) z
    · rw [dite_eq_right hi]

theorem frobenius_verschiebung (z : EventuallyZero p k R) :
    frobenius p k R (verschiebung p k R z) = p • z := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
  rw [verschiebung_ofStage, frobenius_ofStage, ← map_nsmul]
  exact congrArg (ofStage p k R n) (TruncatedWitt.frobenius_verschiebungEnd (n + 1) x)

theorem verschiebung_frobenius (z : EventuallyZero p k R) :
    verschiebung p k R (frobenius p k R z) = p • z := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
  rw [frobenius_ofStage, verschiebung_ofStage, ← map_nsmul]
  exact congrArg (ofStage p k R n) (TruncatedWitt.verschiebungEnd_frobenius (n + 1) x)

section CoefficientMap

variable {R S : Type v} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
variable [Algebra k R] [Algebra k S]

omit [CharP R p] [CharP S p] in
private theorem scalarLift_map (f : R →ₐ[k] S) (n : ℕ) (a : W k) :
    WittVector.map f.toRingHom (scalarLift p k R n a) = scalarLift p k S n a := by
  apply WittVector.ext
  intro i
  simp only [scalarLift, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

private def stageMap (f : R →ₐ[k] S) (n : ℕ) : Stage p k R n →ₗ[W k] Stage p k S n where
  toFun := TruncatedWitt.map (n + 1) f.toRingHom
  map_add' := (TruncatedWitt.map (p := p) (n + 1) f.toRingHom).map_add
  map_smul' a x := by
    let z : Wₙ (n + 1) R := x
    let e := TruncatedWitt.map (p := p) (n + 1) f.toRingHom
    change e (WittVector.truncate (n + 1) (scalarLift p k R n a) * z) =
      WittVector.truncate (n + 1) (scalarLift p k S n a) * e z
    rw [e.map_mul]
    exact congrArg (fun r => r * e z)
      ((TruncatedWitt.map_truncate (n + 1) f.toRingHom _).trans
        (congrArg (WittVector.truncate (n + 1)) (scalarLift_map p k f n a)))

private theorem stageMap_step (f : R →ₐ[k] S) (n : ℕ) (x : Stage p k R n) :
    stageMap p k f (n + 1) (stageStep p k R n x) = stageStep p k S n (stageMap p k f n x) :=
  TruncatedWitt.map_verschiebung (n + 1) f.toRingHom x

/-- Apply a homomorphism of base algebras to the Witt covector entries. -/
def map (f : R →ₐ[k] S) : EventuallyZero p k R →ₗ[W k] EventuallyZero p k S :=
  liftSemilinear p k R (fun n => (ofStage p k S n).comp (stageMap p k f n)) (fun n x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, stageMap_step p k f]
    exact (congrArg (ofStage p k S (n + 1))
      (LinearMap.congr_fun (transition_succ_self p k S n).symm (stageMap p k f n x))).trans
        (ofStage_transition p k S (Nat.le_succ n) (stageMap p k f n x)))

@[simp]
theorem map_ofStage (f : R →ₐ[k] S) (n : ℕ) (x : Stage p k R n) :
    map p k f (ofStage p k R n x) = ofStage p k S n (stageMap p k f n x) :=
  rfl

@[simp]
theorem map_coeff (f : R →ₐ[k] S) (z : EventuallyZero p k R) (i : ℕ) :
    coeff p k S (map p k f z) i = f (coeff p k R z i) := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage p k R z
  rw [map_ofStage, coeff_ofStage, coeff_ofStage]
  by_cases h : i ≤ n
  · rw [dite_eq_left h, dite_eq_left h]
    exact TruncatedWitt.map_coeff f.toRingHom x _
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

@[simp]
theorem map_frobenius (f : R →ₐ[k] S) (z : EventuallyZero p k R) :
    map p k f (frobenius p k R z) = frobenius p k S (map p k f z) := by
  apply ext
  intro i
  rw [map_coeff, frobenius_coeff, frobenius_coeff, map_coeff, map_pow]

@[simp]
theorem map_verschiebung (f : R →ₐ[k] S) (z : EventuallyZero p k R) :
    map p k f (verschiebung p k R z) = verschiebung p k S (map p k f z) := by
  apply ext
  intro i
  rw [map_coeff, verschiebung_coeff, verschiebung_coeff, map_coeff]

theorem map_injective (f : R →ₐ[k] S) (hf : Function.Injective f) :
    Function.Injective (map p k f) := by
  intro x y he
  apply ext
  intro i
  apply hf
  rw [← map_coeff, ← map_coeff, he]

@[simp]
theorem map_id : map p k (AlgHom.id k R) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply ext
  intro i
  rw [map_coeff, AlgHom.id_apply, LinearMap.id_apply]

theorem map_comp {T : Type v} [CommRing T] [CharP T p] [Algebra k T]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    map p k (g.comp f) = (map p k g).comp (map p k f) := by
  apply LinearMap.ext
  intro z
  apply ext
  intro i
  rw [LinearMap.comp_apply, map_coeff, map_coeff, map_coeff, AlgHom.comp_apply]

end CoefficientMap

end Langlands.WittCovector
