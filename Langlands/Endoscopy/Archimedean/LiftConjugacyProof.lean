import Langlands.Endoscopy.Archimedean.NormalizerLift

/-! # Conjugation of unitary normalizer lifts -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
universe u v w

namespace NormalizerLift

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {B : TwistedSpace G X} {ω : G →* ℂ} {p q r : NormalizerLift.{u,v,w} B ω}

theorem Conjugate.refl (p : NormalizerLift.{u,v,w} B ω) : p.Conjugate p := by
  refine ⟨1, MulEquiv.refl _, LinearIsometryEquiv.refl _ _, 1, ?_, ?_, ?_, ?_⟩
  · intro a; simp
  · intro a x; rfl
  · simp [B.right_one, B.one_left]
  · intro x; simp

theorem Conjugate.trans (h : p.Conjugate q) (k : q.Conjugate r) : p.Conjugate r := by
  obtain ⟨g,e,U,m,he,hU,hp,ho⟩ := h
  obtain ⟨g',e',U',m',he',hU',hp',ho'⟩ := k
  refine ⟨g' * g, e.trans e', U.trans U', m' * e' m, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [MulEquiv.trans_apply, ← mul_assoc, he', mul_assoc, he, mul_assoc]
  · intro a x
    rw [LinearIsometryEquiv.trans_apply, hU, hU', LinearIsometryEquiv.trans_apply,
      MulEquiv.trans_apply]
  · rw [B.right_mul, hp', B.commute, hp, ← B.mul_left, Subgroup.coe_mul,
      mul_assoc, mul_assoc (m' : G), ← mul_assoc (e' m : G), he']
    simp only [mul_assoc]
  · intro x
    simp only [LinearIsometryEquiv.trans_apply, ho', ho, map_smul, hU', map_mul,
      mul_inv_rev, mul_smul, mul_apply_eq_comp]
    rw [smul_comm]

theorem Conjugate.symm (h : p.Conjugate q) : q.Conjugate p := by
  obtain ⟨g,e,U,m,he,hU,hp,ho⟩ := h
  have he' (a : q.levi) : (e.symm a : G) * g⁻¹ = g⁻¹ * (a : G) := by
    have h := he (e.symm a)
    rw [e.apply_symm_apply] at h
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_inv_cancel_right]
  refine ⟨g⁻¹, e.symm, U.symm, e.symm m⁻¹, he', ?_, ?_, ?_⟩
  · intro a y
    apply U.injective
    rw [U.apply_symm_apply, hU, e.apply_symm_apply, U.apply_symm_apply]
  · have hinj : Function.Injective (fun x : X => B.right x g) := by
      intro x y h
      simpa only [← B.right_mul, mul_inv_cancel, B.right_one] using
        congrArg (fun t => B.right t g⁻¹) h
    apply hinj
    change B.right (B.right p.point g⁻¹) g = B.right (B.left _ q.point) g
    rw [← B.right_mul, inv_mul_cancel, B.right_one, B.commute, hp, ← B.mul_left,
      he', Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, B.one_left]
  · intro y
    obtain ⟨x,rfl⟩ := U.surjective y
    rw [U.symm_apply_apply, ho]
    apply U.injective
    rw [map_smul, hU, U.apply_symm_apply, e.apply_symm_apply, map_smul, ← mul_smul,
      ← map_mul, inv_inv, mul_inv_cancel, map_one, one_smul, ← mul_apply_eq_comp,
      ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem inner_translate (p : NormalizerLift.{u,v,w} B ω) (a b : p.levi)
    (e : B.ad p.point a = b) :
    B.right p.point a = B.left (((b * a⁻¹ : p.levi) : G) * a) p.point ∧
    ∀ x, p.op (p.rep.action a x) = ω (a : G)⁻¹ •
      p.rep.action (b * a⁻¹) (p.rep.action a (p.op x)) := by
  constructor
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right, ← e]
    exact ((B.chart p.point).apply_symm_apply _).symm
  · intro x
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, p.intertwines a b e,
      ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

theorem Conjugate.phase (h : p.Conjugate q) (z : Circle) : (p.phase z).Conjugate (q.phase z) := by
  obtain ⟨g,e,U,m,he,hU,hp,ho⟩ := h
  refine ⟨g,e,U,m,he,hU,hp,?_⟩
  change ∀ x : p.rep.Space, (z : ℂ) • q.op (U x) = ω g⁻¹ • q.rep.action m (U ((z : ℂ) • p.op x))
  intro x
  rw [ho, map_smul, map_smul, smul_comm]

theorem phase_one (p : NormalizerLift.{u,v,w} B ω) : p.phase 1 = p := by
  unfold phase
  congr 1
  ext x
  change ((1 : Circle) : ℂ) • p.op x = p.op x
  simp

theorem phase_mul (p : NormalizerLift.{u,v,w} B ω) (z t : Circle) :
    (p.phase z).phase t = p.phase (z * t) := by
  unfold phase
  congr 1
  ext x
  change (t : ℂ) • (z : ℂ) • p.op x = ((z * t : Circle) : ℂ) • p.op x
  rw [Circle.coe_mul, mul_smul, smul_comm]

theorem phase_conjugate_iff (p q : NormalizerLift.{u,v,w} B ω) (z : Circle) :
    (p.phase z).Conjugate (q.phase z) ↔ p.Conjugate q := by
  refine ⟨fun h => ?_, fun h => h.phase z⟩
  simpa only [phase_mul, mul_inv_cancel, phase_one] using h.phase z⁻¹

theorem Conjugate.essential (h : p.Conjugate q) (hp : p.Essential) : q.Essential := by
  intro z hz
  exact hp z ((h.trans hz).trans (h.symm.phase z))

theorem phase_essential_iff (p : NormalizerLift.{u,v,w} B ω) (z : Circle) :
    (p.phase z).Essential ↔ p.Essential := by
  unfold Essential
  apply forall_congr'
  intro t
  rw [phase_mul, mul_comm z t, ← phase_mul, phase_conjugate_iff]

theorem Essential.eq_phase (hp : p.Essential) (z t : Circle)
    (h : (p.phase z).Conjugate (q.phase t)) (e : p.Conjugate q) : z = t := by
  have h' := (h.trans (e.symm.phase t)).phase z⁻¹
  rw [phase_mul, mul_inv_cancel, phase_one, phase_mul] at h'
  exact (mul_inv_eq_one.mp (hp _ h')).symm

end NormalizerLift

open NormalizerLift

theorem liftConjugacy : LiftConjugacyStatement.{u,v,w} := by
  intro G X _ _ B ω
  exact ⟨⟨Conjugate.refl, Conjugate.symm, Conjugate.trans⟩,
    fun p q => ⟨inner_translate p, phase_conjugate_iff p q, fun h => ⟨h.essential, h.symm.essential⟩,
      phase_essential_iff p, fun hp => hp.eq_phase⟩⟩

end Langlands.Endoscopy.Archimedean
