import Langlands.Endoscopy.Real.RealEllipticRegularStatement
import Langlands.Endoscopy.Real.RealEllipticEmbeddingProof

/-! # Realization of the last inversion on a marked compact torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s} (E : ComplexChart e)

private theorem realVector_injective : Function.Injective (realVector (m := m)) := by
  intro x y h
  exact funext fun i => Complex.ofReal_injective (congrFun h i)

/-- The exchange on the last isotropic pair restricts to signed conjugation. -/
private theorem real_mirror : ∃ J : full m d, ∀ x : Space m ℝ,
    E.mirror.val (realVector x) = realVector (J.val x) := by
  let f : Planes m → Planes m := fun x i => match i with
    | some j => x (some j)
    | none => (ellipticSigns m s none).val * star (x none)
  have hf : Function.Involutive f := by
    intro x
    funext i
    cases i with
    | some i => rfl
    | none =>
      rcases Int.units_eq_one_or (s none) with hs | hs <;> simp [f, ellipticSigns, hs]
  let L : Planes m ≃ₗ[ℝ] Planes m :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_add' := by intro x y; funext i; cases i <;> simp [f, mul_add]
      map_smul' := by
        intro a x
        funext i
        cases i <;> simp [f, Complex.real_smul, mul_left_comm] }
  have isom (x y : Planes m) : signed s (L x) (L y) = signed s x y := by
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | some i => rfl
    | none =>
      rcases Int.units_eq_one_or (s none) with hs | hs <;>
        simp [L, f, ellipticSigns, hs, Complex.mul_re]
  let J : full m d := ⟨e.coord.trans (L.trans e.coord.symm), by
    intro x y
    change pairing m d (e.coord.symm (L (e.coord x))) (e.coord.symm (L (e.coord y))) = pairing m d x y
    rw [← e.isometry, e.coord.apply_symm_apply, e.coord.apply_symm_apply, isom, e.isometry]⟩
  refine ⟨J, fun x => E.coord.injective ?_⟩
  have hJ : e.coord (J.val x) = f (e.coord x) := e.coord.apply_symm_apply _
  rw [E.mirror_apply]
  funext i
  cases i with
  | some i =>
    change E.coord (realVector x) (some i) = _
    rw [E.real, E.real, hJ]
  | none =>
    change (E.coord (realVector x) none).swap = _
    rw [E.real, E.real, hJ]
    rcases Int.units_eq_one_or (s none) with hs | hs <;> simp [f, ellipticSigns, hs]

private theorem mirror_action (J : full m d)
    (hJ : ∀ x : Space m ℝ, E.mirror.val (realVector x) = realVector (J.val x))
    (u : CompactElliptic m) : J * e.rotate u = e.rotate (compactReflection m u) * J := by
  have hu : theta m (includeCircle m u) = includeCircle m (compactReflection m u) := by
    funext i
    cases i with
    | some i => rfl
    | none => exact (map_inv Circle.toUnits (u none)).symm
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply realVector_injective
  change realVector (J.val ((e.rotate u).val x)) =
    realVector ((e.rotate (compactReflection m u)).val (J.val x))
  rw [← hJ, ← E.rotate_real, ← E.rotate_real, ← hJ, ← hu]
  exact congrArg (fun g : full m (complexUnit d) => g.val (realVector x))
    (E.mirror_rotate (includeCircle m u))

end EllipticPlanes

/-- The real isometries inducing last inversion are exactly the rotations times
that plane's signed conjugation, with a unique rotation for each isometry. -/
theorem realEllipticTwistedInvariant : RealEllipticTwistedInvariantStatement := by
  intro m d s e E
  obtain ⟨J, hJ⟩ := real_mirror E
  have action := mirror_action E J hJ
  have realizes (δ : full m d) (u : CompactElliptic m) :
      E.Realizes δ u ↔ δ = e.rotate u * J := by
    have hu : E.Realizes (e.rotate u * J) u := by
      intro x
      change (E.rotate (includeCircle m u)).val (E.mirror.val (realVector x)) =
        realVector ((e.rotate u).val (J.val x))
      rw [hJ, E.rotate_real]
    constructor
    · intro h
      exact Subtype.ext (LinearEquiv.ext fun x =>
        realVector_injective ((h x).symm.trans (hu x)))
    · rintro rfl
      exact hu
  have outside {δ : full m d} {u : CompactElliptic m} (h : E.Realizes δ u) :
      δ ∉ special m d := by
    rw [notMem_special_iff, matrix_det, E.det_realizes h]
    rfl
  constructor
  · intro u
    have hu := (realizes (e.rotate u * J) u).mpr rfl
    exact ⟨_, ⟨outside hu, hu⟩, fun δ hδ => (realizes δ u).mp hδ.2⟩
  intro δ
  constructor
  · intro hδ
    have hc : e.Intertwines e (δ * J⁻¹) := by
      intro v
      obtain ⟨u, rfl⟩ := (compactReflection m).surjective v
      apply mul_right_cancel (b := J)
      rw [mul_assoc, ← action, ← mul_assoc, inv_mul_cancel_right, hδ, mul_assoc,
        inv_mul_cancel_right]
    obtain ⟨u, hu⟩ := (realEllipticEmbedding.centralizer e _).mp hc
    have he : δ = e.rotate u * J := mul_inv_eq_iff_eq_mul.mp hu.symm
    have hr := (realizes δ u).mpr he
    refine ⟨outside hr, u, hr, fun v hv => e.rotate_injective ?_⟩
    exact mul_right_cancel (((realizes δ v).mp hv).symm.trans he)
  · rintro ⟨_, u, hu, _⟩ v
    rw [(realizes δ u).mp hu, mul_assoc, action, ← mul_assoc, ← map_mul, mul_comm u,
      map_mul, mul_assoc]

end Langlands.Endoscopy.Real
