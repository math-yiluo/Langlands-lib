import Langlands.Endoscopy.Archimedean.LiftInductionDescent
import Langlands.Endoscopy.Archimedean.LiftInductionProof

/-! # Equivariance of transport and descent of the extension -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w w'

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
  {B : TwistedSpace G X} {ω : G →* ℂ}

theorem TwistedIntertwiner.extend_left {ρ : HilbertRepresentation.{u,w} G} {δ : X}
    (T : TwistedIntertwiner B ω ρ δ) (a : G) (γ : X) (x : ρ.Space) :
    (T.left a).extend.op γ x = T.extend.op γ x := by
  obtain ⟨g, rfl⟩ := (B.left_bijective (B.left a δ)).surjective γ
  dsimp only
  rw [(T.left a).extend_apply, ← B.mul_left, T.extend_apply, map_mul]
  rfl

theorem NormalizerLift.conjugate_leftLevi (p : NormalizerLift.{u,v,w} B ω)
    (hu : p.rep.IsUnitary) (m : p.levi) : p.Conjugate (p.leftLevi hu m) := by
  refine ⟨1, MulEquiv.refl _, LinearIsometryEquiv.refl _ _, m, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro a; rw [one_mul, mul_one]; rfl
  · rw [B.right_one, mul_one]; rfl
  · intro x; rw [inv_one, map_one, one_smul]; rfl

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {ν : P.ComplexDual} {η : Q.ComplexDual}

namespace Induction.TransportData

variable {σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup}
  {θ : G ≃* G} (A : TransportData P σ ν Q τ η θ ω)
  (a : Q.inducingSubgroup) (L : τ.Space ≃ₗᵢ[ℂ] τ.Space) {r : ℝ}

/-- Conjugating the target by an element of the inducing subgroup contributes
its unitary part on the inducing space. -/
private def conjugateTarget (hr : 0 < r)
    (hL : ∀ y, Q.inducingRep τ η a y = (r : ℂ) • L y) :
    TransportData P σ ν Q τ η (θ.trans (MulAut.conj (a : G))) ω where
  continuous := (continuous_const.mul A.continuous).mul continuous_const
  continuous_symm := A.continuous_symm.comp ((continuous_const.mul continuous_id).mul continuous_const)
  unitary := A.unitary
  subgroup s := by
    change (a : G) * θ s * (a : G)⁻¹ ∈ Q.inducingSubgroup ↔ _
    rw [mul_mem_cancel_right (inv_mem a.2), mul_mem_cancel_left a.2, A.subgroup]
  op := A.op.trans L
  intertwines s t e x := by
    change (a : G) * θ s * (a : G)⁻¹ = (t : G) at e
    have he : θ s = ↑(a⁻¹ * t * a) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← e]
      group
    change Q.inducingRep τ η t (L (A.op x)) = ω s • L (A.op _)
    apply smul_right_injective (τ.Space) (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')
    dsimp only
    rw [← map_smul, ← hL, ← mul_apply_eq_comp, ← map_mul,
      show t * a = a * (a⁻¹ * t * a) by group, map_mul, mul_apply_eq_comp,
      A.intertwines s _ he, map_smul, hL, smul_comm]

private theorem rescale {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℝ)
    (hr : (r : ℂ) ≠ 0) (x : V) :
    (c : ℂ) • x = ((c * r : ℝ) : ℂ) • (r : ℂ)⁻¹ • x := by
  rw [Complex.ofReal_mul, mul_smul, smul_inv_smul₀ hr]

theorem conjugate_transport (hτ : τ.IsUnitary) (hη : ∀ Y, (η Y).re = 0)
    (hr : 0 < r) (hL : ∀ y, Q.inducingRep τ η a y = (r : ℂ) • L y)
    {U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η}
    (hU : A.IsTransport U) {θ' : G ≃* G} (he : θ' = θ.trans (MulAut.conj (a : G))) :
    ∃ A' : TransportData P σ ν Q τ η θ' ω, (∀ x, A'.op x = L (A.op x)) ∧
      A'.IsTransport (U.trans (Q.normalizedInductionIsometryEquiv τ η hτ hη a)) := by
  subst θ'
  obtain ⟨c, hc, hu⟩ := hU
  refine ⟨A.conjugateTarget a L hr hL, fun _ => rfl, c * r, mul_pos hc hr, fun F => ?_⟩
  obtain ⟨D, hd, hu⟩ := hu F
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(r : ℂ)⁻¹ • translate (a : G) D, fun x => ?_, ?_⟩
  · change (r : ℂ)⁻¹ • D.val ((a : G)⁻¹ * ((a : G) * θ x * (a : G)⁻¹)) =
      ω x⁻¹ • L (A.op (F.val x))
    rw [← mul_assoc, inv_mul_cancel_left, ← Subgroup.coe_inv, D.property.2 (θ x) a⁻¹, inv_inv, hL,
      inv_smul_smul₀ hr', hd, map_smul]
  · change Q.normalizedInductionRep τ η a (U _) = _
    rw [hu, map_smul, map_smul, embed_translate]
    exact rescale c hr' (Q.normalizedInductionRep τ η a (embed Q τ η D))

end Induction.TransportData

namespace NormalizerLift

variable {p : NormalizerLift.{u,v,w} B ω} {hP : P.leviSubgroup = p.levi}
  {hQ : Q.leviSubgroup = p.levi}

/-- The inducing action at a Levi element is the original action times the
positive square root of the modular character in the normalization. -/
private theorem inducing_levi_scalar
    (ht : ∀ Y x, (p.onLevi Q hQ).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x)
    (m : p.levi) : ∃ (a : Q.inducingSubgroup) (r : ℝ), (a : G) = m ∧ 0 < r ∧
      ∀ y, Q.inducingRep (p.zeroLeviRep Q hQ) η a y = (r : ℂ) • p.rep.action m y := by
  let z : Q.leviSubgroup := Subgroup.inclusion hQ.ge m
  let a : Q.inducingSubgroup := Subgroup.inclusion Q.leviSubgroup_le_inducingSubgroup z
  have ha : Q.inducingLevi a = z := Subtype.ext
    (Q.inducingLevi_eq z.2 (Q.nilradicalSubgroup.one_mem) (mul_one (z : G)))
  refine ⟨a, Real.exp (Q.rho (Q.splitCoord z)), rfl, Real.exp_pos _, fun y => ?_⟩
  let i : Q.zeroLeviSubgroup →* Q.leviSubgroup := Subgroup.inclusion fun _ hm => hm.1
  have he : i (Q.zeroLeviPart z) * Q.splitPartExp (Q.splitCoord z) = z :=
    Subtype.ext (Q.zeroLeviPart_mul_splitPartExp z)
  have hz (x : (p.onLevi Q hQ).Space) : p.rep.action m x = Complex.exp (η (Q.splitCoord z)) •
      (p.onLevi Q hQ).action (i (Q.zeroLeviPart z)) x := by
    change (p.onLevi Q hQ).action z x = _
    conv_lhs => rw [← he, map_mul, mul_apply_eq_comp, ht, map_smul]
  change Complex.exp (η (Q.splitCoord (Q.inducingLevi a)) +
      (Q.rho (Q.splitCoord (Q.inducingLevi a)) : ℂ)) •
    (p.onLevi Q hQ).action (i (Q.zeroLeviPart (Q.inducingLevi a))) y = _
  rw [ha, Complex.exp_add, hz y, Complex.ofReal_exp, mul_comm, mul_smul]

theorem IsInduced.leftLevi (hu : p.rep.IsUnitary) (m : p.levi) (hη : ∀ Y, (η Y).re = 0)
    (ht : ∀ Y x, (p.onLevi Q hQ).action (Q.splitPartExp Y) x = Complex.exp (η Y) • x)
    {J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space}
    (hJ : ∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x))
    {T : TwistedIntertwiner B ω (p.inducedRep P hP ν) p.point}
    (h : p.IsInduced P hP ν Q hQ η J T) :
    (p.leftLevi hu m).IsInduced P hP ν Q hQ η J (T.left m) := by
  obtain ⟨A, ha, U, hU, he⟩ := h
  have hτ : (p.zeroLeviRep Q hQ).IsUnitary :=
    fun b => hu (Subgroup.inclusion hQ.le ⟨b, b.2.1⟩)
  obtain ⟨a, r, ham, hr, hL⟩ := inducing_levi_scalar ht m
  have hh : B.ad (B.left m p.point) = (B.ad p.point).trans (MulAut.conj (a : G)) := by
    rw [ham, B.ad_left]
  obtain ⟨A', ha', hV⟩ := A.conjugate_transport a (p.leviIsometry hu m) hτ hη hr hL hU hh
  refine ⟨A', fun x => ?_, _, hV, fun x => ?_⟩
  · exact (ha' x).trans (congrArg (p.leviIsometry hu m) (ha x))
  · change (p.inducedRep P hP ν).action m (T.op x) = J ((p.inducedRep Q hQ η).action a (U x))
    rw [ham]
    exact (congrArg ((p.inducedRep P hP ν).action m) (he x)).trans (hJ m (U x)).symm

end NormalizerLift

theorem liftInductionDescent : LiftInductionDescentStatement.{d,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R X B ω p hu m
  refine ⟨p.conjugate_leftLevi hu m, ?_⟩
  intro P hP ν Q hQ η hη ht J hJ T hT
  have h := hT.leftLevi hu m hη ht hJ
  refine ⟨h, fun T' hT' => ?_⟩
  have he := hT'.unique h
  subst T'
  exact ⟨rfl, T.extend_left m⟩

end Langlands.Endoscopy.Archimedean
