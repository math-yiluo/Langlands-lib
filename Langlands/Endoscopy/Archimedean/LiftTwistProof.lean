import Langlands.Endoscopy.Archimedean.LiftTwist

/-! # Compatibility of scalar modification with transport of lifts -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
universe u v w

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {B : TwistedSpace G X} {ω ω' : G →* ℂ} {n : ℕ}

namespace Multiplier

variable (C : Multiplier B ω ω')

theorem char_conj {a b g : G} (h : b * g = g * a) : C.char b = C.char a := by
  apply mul_right_cancel₀ (C.char_ne_zero g)
  rw [← map_mul, h, map_mul, mul_comm]

theorem factor_conj {γ δ : X} {g m : G} (h : B.right δ g = B.left (m * g) γ) :
    C.factor δ * ω g⁻¹ = ω' g⁻¹ * C.char m * C.factor γ := by
  have e := C.right (B.left (m * g) γ) g⁻¹
  rw [← h, ← B.right_mul, mul_inv_cancel, B.right_one, h, C.left, map_mul] at e
  rw [e]
  calc
    _ = ω' g⁻¹ * C.char m * C.factor γ * (C.char g * C.char g⁻¹) := by ring
    _ = _ := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]

end Multiplier

namespace NormalizerLift
variable (p q : NormalizerLift.{u,v,w} B ω) (C : Multiplier B ω ω')
    (hc : ∀ γ, ‖C.factor γ‖ = 1)

private theorem intertwine_iff {g : G} (e : p.levi ≃* q.levi)
    (U : p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space) (he : ∀ a : p.levi, (e a : G) * g = g * a) :
    (∀ (a : p.levi) x, U ((p.modifyRep C).action a x) = (q.modifyRep C).action (e a) (U x)) ↔
    ∀ (a : p.levi) x, U (p.rep.action a x) = q.rep.action (e a) (U x) := by
  refine forall_congr' fun a => forall_congr' fun x => ?_
  change U (C.char a • p.rep.action a x) = C.char (e a) • q.rep.action (e a) (U x) ↔ _
  rw [map_smul, C.char_conj (he a), smul_right_inj (C.char_ne_zero _)]

private theorem op_iff (g : G) (U : p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space) (m : q.levi)
    (h : B.right q.point g = B.left ((m : G) * g) p.point) :
    (∀ x, (q.modify C hc).op (U x) = ω' g⁻¹ • (q.modifyRep C).action m
      (U ((p.modify C hc).op x))) ↔
    ∀ x, q.op (U x) = ω g⁻¹ • q.rep.action m (U (p.op x)) := by
  refine forall_congr' fun x => ?_
  change C.factor q.point • q.op (U x) = ω' g⁻¹ • C.char m • q.rep.action m
    (U (C.factor p.point • p.op x)) ↔ _
  rw [map_smul, map_smul, ← mul_smul, ← mul_smul, ← C.factor_conj h, mul_smul,
    smul_right_inj (C.nonzero _)]

theorem modify_conjugate_iff : (p.modify C hc).Conjugate (q.modify C hc) ↔ p.Conjugate q := by
  unfold Conjugate
  refine exists_congr fun g => exists_congr fun e => exists_congr fun U =>
    exists_congr fun m => and_congr_right fun he => ?_
  exact and_congr (p.intertwine_iff q C e U he) (and_congr_right (p.op_iff q C hc g U m))

theorem modify_phase (z : Circle) : (p.phase z).modify C hc = (p.modify C hc).phase z := by
  unfold modify phase
  congr 1
  ext x
  change C.factor p.point • (z : ℂ) • p.op x = (z : ℂ) • C.factor p.point • p.op x
  rw [smul_comm]

theorem modify_essential_iff : (p.modify C hc).Essential ↔ p.Essential := by
  unfold Essential
  refine forall_congr' fun z => ?_
  rw [← modify_phase, modify_conjugate_iff]

private theorem exp_sum (z t : PW.imaginary n) (a : PW.Parameter n) :
    Height.exponential (z + t : PW.imaginary n) a =
      Height.exponential t a * Height.exponential z a := by
  simp [Height.exponential, add_mul, Finset.sum_add_distrib, Complex.exp_add]
  rw [mul_comm]

theorem twist_laws (H : Height B n) : p.TwistLaws H := by
  constructor
  · refine ⟨1, MulEquiv.refl p.levi, LinearIsometryEquiv.refl ℂ p.rep.Space, 1, ?_, ?_, ?_, ?_⟩
    · intro a; simp; rfl
    · change ∀ (a : p.levi) (x : p.rep.Space), Height.exponential 0 (H.group a) •
        p.rep.action a x = p.rep.action a x
      simp [Height.exponential]
    · change B.right p.point 1 = B.left (((1 : p.levi) : G) * 1) p.point
      simp [B.right_one, B.one_left]
    · change ∀ x : p.rep.Space, p.op x = ω (1 : G)⁻¹ • p.rep.action 1
        (Height.exponential 0 (H.space p.point) • p.op x)
      simp [Height.exponential]
  · intro z t
    refine ⟨1, MulEquiv.refl p.levi, LinearIsometryEquiv.refl ℂ p.rep.Space, 1, ?_, ?_, ?_, ?_⟩
    · intro a; simp; rfl
    · change ∀ (a : p.levi) (x : p.rep.Space), Height.exponential t (H.group a) •
        Height.exponential z (H.group a) • p.rep.action a x =
        Height.exponential (z + t : PW.imaginary n) (H.group a) • p.rep.action a x
      intro a x
      rw [exp_sum, mul_smul]
    · change B.right p.point 1 = B.left (((1 : p.levi) : G) * 1) p.point
      simp [B.right_one, B.one_left]
    · rw [map_one]
      change ∀ x : p.rep.Space, Height.exponential (z + t : PW.imaginary n) (H.space p.point) •
        p.op x = ω (1 : G)⁻¹ • Height.exponential t (H.space p.point) •
          Height.exponential z (H.space p.point) • p.op x
      intro x
      rw [exp_sum, mul_smul, inv_one, map_one, one_smul]

end NormalizerLift

theorem liftTwist : LiftTwistStatement.{u,v,w} := by
  intro G X _ _ B ω ω' p q C hc
  exact ⟨p.modify_conjugate_iff q C hc, p.modify_phase C hc, p.modify_essential_iff C hc,
    fun _ H => p.twist_laws H⟩

end Langlands.Endoscopy.Archimedean
