import Langlands.Endoscopy.Archimedean.EllipticFibres
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Comparing elliptic lifts by Weyl cosets -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

namespace NormalizerLift

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {B : TwistedSpace G X} {ω : G →* ℂ} {p q r : NormalizerLift.{u,v,w} B ω}

private def alpha (p : NormalizerLift.{u,v,w} B ω) : p.levi ≃* p.levi where
  toFun a := ⟨B.ad p.point a, (p.normalizes _).mpr a.property⟩
  invFun b := ⟨(B.ad p.point).symm b, (p.normalizes _).mp (by simp)⟩
  left_inv a := Subtype.ext ((B.ad p.point).symm_apply_apply _)
  right_inv b := Subtype.ext ((B.ad p.point).apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul (B.ad p.point) _ _)

private theorem alpha_left (p : NormalizerLift.{u,v,w} B ω) (a : p.levi) :
    B.left (p.alpha a) p.point = B.right p.point a := (B.chart p.point).apply_symm_apply _

private theorem phase_of_actions (hu : p.rep.IsUnitary) (hi : p.rep.IsIrreducible)
    (b : p.levi ≃* p.levi) (V : p.rep.Space ≃ₗᵢ[ℂ] p.rep.Space)
    (L : p.rep.Space →L[ℂ] p.rep.Space) (hn : ∀ x, ‖L x‖ = ‖x‖)
    (hV : ∀ a x, p.rep.action (b a) (V x) = ω a.val • V (p.rep.action a x))
    (hL : ∀ a x, p.rep.action (b a) (L x) = ω a.val • L (p.rep.action a x)) :
    ∃ z : Circle, ∀ x, L x = (z : ℂ) • V x := by
  let D := V.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp L
  have hc (a : p.levi) : Commute D (p.rep.action a) := by
    apply ContinuousLinearMap.ext
    intro x
    change V.symm (L (p.rep.action a x)) = p.rep.action a (V.symm (L x))
    apply V.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply smul_right_injective _ (isUnit_iff_ne_zero.mp ((Group.isUnit a.val).map ω))
    dsimp only
    rw [← hV, ← hL, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨c, he⟩ := exists_eq_scalar_of_unitary_commute p.rep.action hu hi D hc
  have eq (x : p.rep.Space) : L x = c • V x := by
    have hd : V.symm (L x) = c • x := by
      change D x = _
      rw [he]
      rfl
    rw [← map_smul, ← hd, LinearIsometryEquiv.apply_symm_apply]
  have : Nontrivial p.rep.Space := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : p.rep.Space)
  have hnorm := hn x
  rw [eq, norm_smul, V.norm_map] at hnorm
  have h1 : ‖c‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    (hnorm.trans (one_mul _).symm)
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr h1⟩, eq⟩

/-- Two unitary lifts of the same point on a unitary irreducible inducing
representation differ by a phase. -/
theorem eq_phase_of_intertwines (p : NormalizerLift.{u,v,w} B ω)
    (hu : p.rep.IsUnitary) (hi : p.rep.IsIrreducible)
    (U : p.rep.Space ≃ₗᵢ[ℂ] p.rep.Space)
    (hU : ∀ g h : p.levi, B.ad p.point g = h → ∀ x,
      p.rep.action h (U x) = ω g • U (p.rep.action g x)) :
    ∃ z : Circle, ∀ x, U x = (z : ℂ) • p.op x :=
  phase_of_actions hu hi p.alpha p.op U.toContinuousLinearEquiv.toContinuousLinearMap
    U.norm_map (fun a => p.intertwines a (p.alpha a) rfl) (fun a => hU a (p.alpha a) rfl)

/-- The transported normalizing point has left coordinate `n⁻¹` in the
chart at the fixed point. This convention uses cosets in `G ⧸ p.levi`. -/
private structure Transport (p q : NormalizerLift.{u,v,w} B ω) where
  g : G
  e : p.levi ≃* q.levi
  U : p.rep.Space ≃ₗᵢ[ℂ] q.rep.Space
  group : ∀ a : p.levi, (e a : G) * g = g * (a : G)
  action : ∀ a x, U (p.rep.action a x) = q.rep.action (e a) (U x)
  n : G
  point : B.right q.point g = B.left (g * n⁻¹) p.point

private theorem SameInducing.transport (h : p.SameInducing q) : Nonempty (Transport p q) := by
  obtain ⟨g, e, U, he, hU⟩ := h
  obtain ⟨y, hy⟩ := (B.left_bijective p.point).2 (B.right q.point g)
  refine ⟨⟨g, e, U, he, hU, (g⁻¹ * y)⁻¹, ?_⟩⟩
  rw [inv_inv, mul_inv_cancel_left]
  exact hy.symm

namespace Transport

variable (T : Transport p q)

private def beta : p.levi ≃* p.levi := T.e.trans (q.alpha.trans T.e.symm)

private def V : p.rep.Space ≃ₗᵢ[ℂ] p.rep.Space := T.U.trans (q.op.trans T.U.symm)

private theorem n_beta (a : p.levi) : T.n * (T.beta a : G) = (p.alpha a : G) * T.n := by
  have eq : (T.e (T.beta a) : G) * (T.g * T.n⁻¹) = (T.g * T.n⁻¹) * (p.alpha a : G) := by
    apply (B.left_bijective p.point).1
    dsimp only
    rw [B.mul_left, ← T.point, ← B.commute, B.mul_left (T.g * _), alpha_left,
      ← B.commute, ← T.point, ← B.right_mul]
    simp only [beta, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, alpha_left]
    rw [← B.right_mul, T.group]
  rw [← mul_assoc, T.group, mul_assoc, mul_assoc] at eq
  have h := mul_left_cancel eq
  calc
    _ = T.n * ((T.beta a : G) * T.n⁻¹) * T.n := by group
    _ = _ := by rw [h, mul_inv_cancel_left]

private theorem V_action (a : p.levi) (x : p.rep.Space) :
    p.rep.action (T.beta a) (T.V x) = ω a.val • T.V (p.rep.action a x) := by
  have hc : ω (T.e a) = ω a.val := by
    have h := congrArg ω (T.group a)
    rw [map_mul, map_mul, mul_comm (ω T.g)] at h
    exact mul_right_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit T.g).map ω)) h
  apply T.U.injective
  simp only [V, beta, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, map_smul, T.action]
  rw [q.intertwines (T.e a) (q.alpha (T.e a)) rfl, hc]

private theorem stabilizes : (T.n : G ⧸ p.levi) ∈ weylStabilizer p.levi p.rep := by
  refine ⟨T.n, T.beta.symm.trans p.alpha, T.V.symm.trans p.op, rfl, ?_, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := T.beta.surjective b
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact (T.n_beta a).symm
  · intro b y
    obtain ⟨a, rfl⟩ := T.beta.surjective b
    obtain ⟨x, rfl⟩ := T.V.surjective y
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rw [T.V_action, map_smul, LinearIsometryEquiv.symm_apply_apply, map_smul,
      p.intertwines a (p.alpha a) rfl]

variable (S : Transport p r)

private theorem compare (hu : p.rep.IsUnitary) (hi : p.rep.IsIrreducible)
    (m : p.levi) (hm : S.n * (m : G) = T.n) :
    ∃ z : Circle, ∀ x, p.rep.action m (T.V x) = (z : ℂ) • S.V x := by
  have h (a : p.levi) : S.beta a * m = m * T.beta a := by
    apply Subtype.ext
    apply mul_left_cancel (a := S.n)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, S.n_beta, mul_assoc, hm,
      ← T.n_beta, ← mul_assoc, hm]
  refine phase_of_actions hu hi S.beta S.V
    ((p.rep.action m).comp T.V.toContinuousLinearEquiv.toContinuousLinearMap)
    ?_ S.V_action ?_
  · intro x
    change ‖p.rep.action m (T.V x)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hu, ← norm_sq_eq_re_inner, T.V.norm_map]
  · intro a x
    change p.rep.action (S.beta a) (p.rep.action m (T.V x)) =
      ω a.val • p.rep.action m (T.V (p.rep.action a x))
    have h' := congrArg (fun b => p.rep.action b (T.V x)) (h a)
    simp only [map_mul, mul_apply_eq_comp] at h'
    rw [h', T.V_action, map_smul]

private theorem conjugate (hw : ∀ g, ‖ω g‖ = 1)
    (hu : p.rep.IsUnitary) (hi : p.rep.IsIrreducible)
    (h : (T.n : G ⧸ p.levi) = S.n) : ∃ z : Circle, q.Conjugate (r.phase z) := by
  let m : p.levi := ⟨S.n⁻¹ * T.n, QuotientGroup.eq.mp h.symm⟩
  obtain ⟨z, hz⟩ := T.compare S hu hi m (mul_inv_cancel_left _ _)
  let g := S.g * T.g⁻¹
  let t : Circle := ⟨ω g⁻¹, mem_sphere_zero_iff_norm.mpr (hw _)⟩
  refine ⟨t * z, g, T.e.symm.trans S.e, T.U.symm.trans S.U, S.e m, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨b, rfl⟩ := T.e.surjective a
    change (S.e (T.e.symm (T.e b)) : G) * (S.g * T.g⁻¹) = (S.g * T.g⁻¹) * (T.e b : G)
    rw [MulEquiv.symm_apply_apply, ← mul_assoc, S.group, mul_assoc, mul_assoc,
      eq_inv_mul_iff_mul_eq.mpr (show T.g * ((b : G) * T.g⁻¹) = (T.e b : G) by
        rw [← mul_assoc, ← T.group, mul_inv_cancel_right]) |>.symm]
  · intro a x
    obtain ⟨b, rfl⟩ := T.e.surjective a
    obtain ⟨y, rfl⟩ := T.U.surjective x
    change S.U (T.U.symm (q.rep.action (T.e b) (T.U y))) =
      r.rep.action (S.e (T.e.symm (T.e b))) (S.U (T.U.symm (T.U y)))
    rw [← T.action, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      MulEquiv.symm_apply_apply, S.action]
  · have hinj : Function.Injective (fun x : X => B.right x T.g) := by
      intro x y hxy
      simpa only [← B.right_mul, mul_inv_cancel, B.right_one] using
        congrArg (fun t => B.right t T.g⁻¹) hxy
    apply hinj
    change B.right (B.right r.point (S.g * T.g⁻¹)) T.g =
      B.right (B.left ((S.e m : G) * (S.g * T.g⁻¹)) q.point) T.g
    rw [← B.right_mul, inv_mul_cancel_right, S.point, B.commute, T.point, ← B.mul_left,
      ← mul_assoc (S.e m : G), S.group]
    dsimp only [m]
    group
  · intro x
    obtain ⟨y, rfl⟩ := T.U.surjective x
    change (r.phase (t * z)).op (S.U (T.U.symm (T.U y))) =
      ω g⁻¹ • r.rep.action (S.e m) (S.U (T.U.symm (q.op (T.U y))))
    rw [phase_apply, Circle.coe_mul, LinearIsometryEquiv.symm_apply_apply,
      ← S.action, mul_smul]
    change ω g⁻¹ • (z : ℂ) • r.op (S.U y) = ω g⁻¹ • S.U (p.rep.action m (T.V y))
    rw [hz, map_smul]
    simp only [V, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

end Transport

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The inducing representation and its finite stabilizer read on the
subgroup stored in the lift. -/
theorem IsElliptic.inducing {P₀ : ParabolicPair R} (hp : p.IsElliptic P₀) :
    p.rep.IsUnitary ∧ p.rep.IsIrreducible ∧ (weylStabilizer p.levi p.rep).Finite := by
  obtain ⟨P, h, ν, _, _, hu, hd, _, _, hf⟩ := hp.2.2
  cases p with
  | mk M σ x hn A ha =>
    change P.leviSubgroup = M at h
    subst M
    exact ⟨hu, hd.1, hf.1⟩

end NormalizerLift

theorem ellipticFibres : EllipticFibresStatement.{u,v,w,d,k} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B ω hw I s p F W
  obtain ⟨hu, hi, hf⟩ := p.property.1.inducing
  let T (i : F) : NormalizerLift.Transport p.val (s.rep i.val).val :=
    Classical.choice (NormalizerLift.SameInducing.transport i.property)
  let f : F → W := fun i => ⟨(T i).n, (T i).stabilizes⟩
  have hinj : Function.Injective f := by
    intro i j e
    obtain ⟨z, hz⟩ := (T i).conjugate (T j) hw hu hi (congrArg Subtype.val e)
    exact Subtype.ext (s.separates i.val j.val z hz)
  have : Finite W := Set.finite_coe_iff.mpr hf
  exact ⟨hf, ⟨⟨f, hinj⟩⟩, Set.finite_coe_iff.mp (Finite.of_injective f hinj)⟩

end Langlands.Endoscopy.Archimedean
