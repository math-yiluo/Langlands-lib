import Langlands.Endoscopy.Real.RealEllipticAlternatingCone
import Langlands.Endoscopy.Real.RealEllipticStableProof
import Langlands.Endoscopy.Real.RealEllipticSignatureProof

/-! # A discriminant square root determined by the stable class of an elliptic chart -/

noncomputable section
set_option autoImplicit false
open scoped _root_.Matrix

namespace Langlands.Endoscopy.Real.EllipticFrame

open EvenOrthogonal EllipticPlanes EllipticFiltration EllipticKernel EllipticTransport
open private det_sq from Langlands.Endoscopy.Real.RealEllipticFrameProof

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
  (E : ComplexChart e) (F : ComplexChart f) {r : ℂ}

/-- Reversing the root interchanges the output axes of the zero plane. -/
theorem frame_neg (r : ℂ) : frame (-r) E = (frame r E).submatrix (flip m) id := by
  ext j i
  rw [column, Matrix.submatrix_apply, id_eq, column]
  let v := E.coord.symm (pairs m (Pi.single i 1))
  have hp := change r v
  have hn := change (-r) v
  change (changeBasis m (-r) *ᵥ v) j = (changeBasis m r *ᵥ v) (flip m j)
  rcases j with (_ | j) | (_ | j) <;>
    simp [EllipticKernel.flip, Equiv.swap_apply_def, hp.1, hp.2.1, hn.1, hn.2.1,
      (hp.2.2 _).1, (hp.2.2 _).2, (hn.2.2 _).1, (hn.2.2 _).2, sub_eq_add_neg]

theorem det_frame_neg (r : ℂ) : (frame (-r) E).det = -(frame r E).det := by
  rw [frame_neg, Matrix.det_permute, show (flip m).sign = -1 from Equiv.Perm.sign_swap (by simp)]
  simp

private theorem exists_orientedRoot :
    ∃ r : ℂ, r ^ 2 = d.val ∧ (frame r E).det = 1 ∧ star r = if Even m then -r else r := by
  obtain ⟨r,hr,hreal⟩ := squareRoot realEllipticSignature e
  rcases sq_eq_one_iff.mp (det_sq (isometry hr E)) with h | h
  · exact ⟨r,hr,h,hreal⟩
  exact ⟨-r, by rw [neg_sq,hr], by rw [det_frame_neg,h,neg_neg],
    by rw [star_neg,hreal]; split <;> rfl⟩

/-- The square root for which the given elliptic frame is special orthogonal. -/
def orientedRoot : ℂ := (exists_orientedRoot E).choose

theorem orientedRoot_sq : orientedRoot E ^ 2 = d.val := (exists_orientedRoot E).choose_spec.1

theorem orientedRoot_det : (frame (orientedRoot E) E).det = 1 :=
  (exists_orientedRoot E).choose_spec.2.1

theorem orientedRoot_star : star (orientedRoot E) = if Even m then -orientedRoot E else orientedRoot E :=
  (exists_orientedRoot E).choose_spec.2.2

theorem eq_orientedRoot_iff (hr : r ^ 2 = d.val) : r = orientedRoot E ↔ (frame r E).det = 1 := by
  constructor
  · rintro rfl
    exact orientedRoot_det E
  intro hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (orientedRoot_sq E).symm) with h | h
  · exact h
  rw [h, det_frame_neg, orientedRoot_det] at hd
  norm_num at hd

/-- The transition expressed in the first chart converts its frame to the second. -/
theorem frame_mul_transition (r : ℂ) : frame r E * inChart E (E.transition F) = frame r F := by
  have h (v : Space m ℂ) :
      (frame r E * inChart E (E.transition F)) *ᵥ v = frame r F *ᵥ v := by
    obtain ⟨x,rfl⟩ := (coordinates E).surjective v
    have ht : coordinates F ((E.transition F).val x) = coordinates E x := by
      simp only [coordinates, LinearEquiv.trans_apply, E.transition_apply F]
    rw [← Matrix.mulVec_mulVec, inChart_apply, LinearEquiv.symm_apply_apply, frame_apply,
      ← frame_apply F r ((E.transition F).val x), ht]
  ext i j
  have he := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
  exact congrFun he i

theorem orientedRoot_eq_iff : orientedRoot E = orientedRoot F ↔ E.Stable F := by
  rw [eq_orientedRoot_iff F (orientedRoot_sq E), ← frame_mul_transition E F,
    Matrix.det_mul, orientedRoot_det, one_mul, inChart_det, realEllipticStable.stable_iff]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

open EllipticClifford EllipticSpin EllipticSplitting EllipticKilling EllipticDescent

theorem stable_of_commonFrame [NeZero m] {w : Fin m → ℕ} {D : Module.Dual ℂ (algebra m)}
    {g : Spin m} {q : cycles (diagram m)} (h : CommonFrame (orientedRoot E) F w D g q) :
    E.Stable F := by
  rw [← orientedRoot_eq_iff, eq_orientedRoot_iff F (orientedRoot_sq E), h.1.2.1]
  exact EllipticClifford.special g

end Langlands.Endoscopy.Real.EllipticFrame
