import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # The determinant on the centralizer of a scalar-conjugated element -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open LinearMap Module

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

theorem mem_centralizer_singleton_iff {N X : A} :
    X ∈ Subalgebra.centralizer F ({N} : Set A) ↔ N * X = X * N := by
  simp [Subalgebra.mem_centralizer_iff]

theorem conjugationLinearEquiv_mul (u : Aˣ) (X Y : A) :
    conjugationLinearEquiv F u (X * Y) =
      conjugationLinearEquiv F u X * conjugationLinearEquiv F u Y := by
  simp only [conjugationLinearEquiv_apply, mul_assoc, Units.inv_mul_cancel_left]

private def commutator (N : A) : Module.End F A :=
  LinearMap.mulLeft F N - LinearMap.mulRight F N

private theorem commutator_apply (N X : A) : commutator (F := F) N X = N * X - X * N :=
  rfl

private theorem commutator_eq_zero_iff (N X : A) :
    commutator (F := F) N X = 0 ↔ X ∈ Subalgebra.centralizer F ({N} : Set A) := by
  rw [commutator_apply, sub_eq_zero, mem_centralizer_singleton_iff]

private theorem traceFormPairing_commutator (N X Y : A) :
    traceFormPairing F A (commutator (F := F) N X) Y =
      traceFormPairing F A N (X * Y - Y * X) := by
  have hassoc (x y z : A) : traceFormPairing F A (x * y) z =
      traceFormPairing F A x (y * z) := by
    simp only [traceFormPairing_apply, mul_assoc]
  rw [commutator_apply, map_sub, LinearMap.sub_apply, map_sub, hassoc N X Y,
    hassoc X N Y, traceFormPairing_comm X (N * Y), hassoc N Y X]

private theorem conjugation_commutator {N : A} {u : Aˣ} {s : F}
    (hu : conjugationLinearEquiv F u N = s • N) (X : A) :
    conjugationLinearEquiv F u (commutator (F := F) N X) =
      s • commutator (F := F) N (conjugationLinearEquiv F u X) := by
  simp only [commutator_apply, map_sub, conjugationLinearEquiv_mul, hu, smul_mul_assoc,
    mul_smul_comm, smul_sub]

theorem conjugation_mem_centralizer_iff {N : A} {u : Aˣ} {s : F} (hs : s ≠ 0)
    (hu : conjugationLinearEquiv F u N = s • N) (X : A) :
    conjugationLinearEquiv F u X ∈ Subalgebra.centralizer F ({N} : Set A) ↔
      X ∈ Subalgebra.centralizer F ({N} : Set A) := by
  rw [← commutator_eq_zero_iff, ← commutator_eq_zero_iff]
  rw [← (conjugationLinearEquiv F u).map_eq_zero_iff
      (x := commutator (F := F) N X), conjugation_commutator hu,
    smul_eq_zero, or_iff_right hs]

private theorem centralizer_map_eq {N : A} {u : Aˣ} {s : F} (hs : s ≠ 0)
    (hu : conjugationLinearEquiv F u N = s • N) :
    let C := (Subalgebra.centralizer F ({N} : Set A)).toSubmodule
    C.map (conjugationLinearEquiv F u).toLinearMap = C := by
  intro C
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact (conjugation_mem_centralizer_iff hs hu Y).mpr hY
  · intro hX
    let Y := (conjugationLinearEquiv F u).symm X
    have hY : conjugationLinearEquiv F u Y = X :=
      (conjugationLinearEquiv F u).apply_symm_apply X
    exact ⟨Y, (conjugation_mem_centralizer_iff hs hu Y).mp (hY ▸ hX), hY⟩

/-- A unit conjugating `N` to a nonzero scalar multiple acts on its associative centralizer. -/
def conjugationCentralizerLinearEquiv {N : A} {u : Aˣ} {s : F} (hs : s ≠ 0)
    (hu : conjugationLinearEquiv F u N = s • N) :
    Subalgebra.centralizer F ({N} : Set A) ≃ₗ[F] Subalgebra.centralizer F ({N} : Set A) :=
  (conjugationLinearEquiv F u).ofSubmodules _ _ (centralizer_map_eq hs hu)

@[simp] theorem coe_conjugationCentralizerLinearEquiv_apply {N : A} {u : Aˣ} {s : F}
    (hs : s ≠ 0) (hu : conjugationLinearEquiv F u N = s • N)
    (X : Subalgebra.centralizer F ({N} : Set A)) :
    (conjugationCentralizerLinearEquiv hs hu X : A) = conjugationLinearEquiv F u X := rfl

private theorem det_sq_of_pairing_mul {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    (e : V ≃ₗ[F] V) (r : F) (hr : ∀ x y, r * B (e x) (e y) = B x y) :
    r ^ finrank F V * (LinearEquiv.det e : F) ^ 2 = 1 := by
  let i := B.toDual hB
  have H : r • e.toLinearMap.dualMap.comp (i.conj e.toLinearMap) = LinearMap.id := by
    apply LinearMap.ext
    intro L
    apply LinearMap.ext
    intro x
    change r * B (e (i.symm L)) (e x) = L x
    rw [hr]
    exact congrArg (fun L' : Module.Dual F V => L' x) (i.apply_symm_apply L)
  have hdet := congrArg LinearMap.det H
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id] at hdet
  have hc : (i.conj e.toLinearMap).det = e.toLinearMap.det := by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  rw [hc] at hdet
  simpa only [LinearEquiv.coe_det, Subspace.dual_finrank_eq, pow_two] using hdet

/-- The determinant on the centralizer has the same square as `t ^ dim (A / C)`
when conjugation sends `N` to `t² • N`. -/
theorem det_conjugationCentralizer_sq [FiniteDimensional F A] [IsSemisimpleRing A] [CharZero F]
    {N : A} {u : Aˣ} (t : Fˣ) (hu : conjugationLinearEquiv F u N = (↑(t ^ 2) : F) • N) :
    LinearEquiv.det (conjugationCentralizerLinearEquiv (Units.ne_zero (t ^ 2)) hu) ^ 2 =
      (t ^ (finrank F A - finrank F (Subalgebra.centralizer F ({N} : Set A)))) ^ 2 := by
  let C := (Subalgebra.centralizer F ({N} : Set A)).toSubmodule
  let e := conjugationLinearEquiv F u
  let r : F := ↑(t ^ 2)
  let eC := conjugationCentralizerLinearEquiv (Units.ne_zero (t ^ 2)) hu
  let eQ := Submodule.Quotient.equiv C C e (centralizer_map_eq (Units.ne_zero (t ^ 2)) hu)
  let B₀ := traceFormPairing F A
  let B : LinearMap.BilinForm F A := B₀.compLeft (commutator (F := F) N)
  have hL : C ≤ B.ker := by
    intro X hX
    apply LinearMap.mem_ker.mpr
    change B₀ (commutator (F := F) N X) = 0
    rw [(commutator_eq_zero_iff N X).mpr hX, map_zero]
  have hR : C ≤ B.flip.ker := by
    intro Y hY
    apply LinearMap.mem_ker.mpr
    ext X
    change B₀ (commutator (F := F) N X) Y = 0
    have hY' := (mem_centralizer_singleton_iff (F := F)).mp hY
    calc
      _ = B₀ N (X * Y - Y * X) := traceFormPairing_commutator N X Y
      _ = -(B₀ N (Y * X - X * Y)) := by rw [← map_neg, neg_sub]
      _ = -(B₀ (commutator (F := F) N Y) X) := by rw [traceFormPairing_commutator]
      _ = 0 := by rw [commutator_apply, hY', sub_self, map_zero, LinearMap.zero_apply, neg_zero]
  let BQ : LinearMap.BilinForm F (A ⧸ C) := B.liftQ₂ C C hL hR
  have hleft (x : A ⧸ C) (hx : ∀ y, BQ x y = 0) : x = 0 := by
    induction x using Submodule.Quotient.induction_on with
    | _ X =>
      apply (Submodule.Quotient.mk_eq_zero C).mpr
      apply (commutator_eq_zero_iff (F := F) N X).mp
      exact traceFormPairing_separatingLeft _ (fun Y => hx (Submodule.Quotient.mk Y))
  have hBQ : BQ.Nondegenerate := by
    refine ⟨hleft, ?_⟩
    intro y hy
    apply hleft
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ X =>
      induction y using Submodule.Quotient.induction_on with
      | _ Y =>
        change B₀ (commutator (F := F) N Y) X = 0
        have h := hy (Submodule.Quotient.mk X)
        change B₀ (commutator (F := F) N X) Y = 0 at h
        rw [traceFormPairing_commutator] at h ⊢
        rw [show Y * X - X * Y = -(X * Y - Y * X) by rw [neg_sub], map_neg, h, neg_zero]
  have hsim (x y : A ⧸ C) : r * BQ (eQ x) (eQ y) = BQ x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ X =>
      induction y using Submodule.Quotient.induction_on with
      | _ Y =>
        change r * B₀ (commutator (F := F) N (e X)) (e Y) = B₀ (commutator (F := F) N X) Y
        calc
          _ = B₀ (e (commutator (F := F) N X)) (e Y) := by
            rw [conjugation_commutator hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = _ := traceFormPairing_conj u _ _
  have hQ := det_sq_of_pairing_mul hBQ eQ r hsim
  have hA : (LinearEquiv.det e : F) ^ 2 = 1 := by
    have h := det_conjugationLinearEquiv_mul_self (isInvariantPairing_traceFormPairing (F := F) (A := A)) u
    simpa only [pow_two, Units.val_mul, Units.val_one, e] using congrArg (fun a : Fˣ => (a : F)) h
  have hp : (LinearEquiv.det e : F) = (LinearEquiv.det eC : F) * (LinearEquiv.det eQ : F) := by
    have he : C ≤ C.comap e.toLinearMap := fun X hX =>
      (conjugation_mem_centralizer_iff (Units.ne_zero (t ^ 2)) hu X).mpr hX
    have hC' : eC.toLinearMap = e.toLinearMap.restrict (p := C) (q := C) he := by
      ext X
      rfl
    have hQ' : eQ.toLinearMap = C.mapQ C e.toLinearMap he := by
      apply LinearMap.ext
      intro X
      induction X using Submodule.Quotient.induction_on with
      | _ X => rfl
    simp only [LinearEquiv.coe_det, hC', hQ']
    exact LinearMap.det_eq_det_mul_det C e.toLinearMap he
  have hrank : finrank F (A ⧸ C) = finrank F A - finrank F C := by
    have h := C.finrank_quotient_add_finrank
    omega
  have hC : (LinearEquiv.det eC : F) ^ 2 = r ^ finrank F (A ⧸ C) := calc
    _ = (LinearEquiv.det eC : F) ^ 2 * (r ^ finrank F (A ⧸ C) *
        (LinearEquiv.det eQ : F) ^ 2) := by rw [hQ, mul_one]
    _ = r ^ finrank F (A ⧸ C) * (LinearEquiv.det e : F) ^ 2 := by rw [hp, mul_pow]; ring
    _ = _ := by rw [hA, mul_one]
  apply Units.ext
  change ((LinearEquiv.det eC ^ 2 : Fˣ) : F) =
    (((t ^ (finrank F A - finrank F C)) ^ 2 : Fˣ) : F)
  rw [Units.val_pow_eq_pow_val, hC, hrank]
  simp only [r, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm 2]

end Langlands.HarmonicAnalysis.UnitConjugation
