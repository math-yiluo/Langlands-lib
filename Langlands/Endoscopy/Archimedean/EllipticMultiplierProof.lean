import Langlands.Endoscopy.Archimedean.EllipticMultiplier
import Langlands.Endoscopy.Archimedean.InductionMultiplierProof

/-! # Unitary changes of twisting character on elliptic lifts -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace NormalizerLift

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
  {B : TwistedSpace G X} {ω ω' ω₁ ω₂ : G →* ℂ}
  (p : NormalizerLift.{u,v,w} B ω) (C : Multiplier B ω ω')
  (hc : ∀ γ, ‖C.factor γ‖ = 1)

/-- Two successive modifications agree if their products agree on the
group character and at the point of the lift. -/
theorem modify_modify_eq (D : Multiplier B ω' ω₂) (hd : ∀ γ, ‖D.factor γ‖ = 1)
    (E : Multiplier B ω ω₁) (he : ∀ γ, ‖E.factor γ‖ = 1)
    (F : Multiplier B ω₁ ω₂) (hf : ∀ γ, ‖F.factor γ‖ = 1)
    (hχ : ∀ a, D.char a * C.char a = F.char a * E.char a)
    (hδ : D.factor p.point * C.factor p.point = F.factor p.point * E.factor p.point) :
    (p.modify C hc).modify D hd = (p.modify E he).modify F hf := by
  unfold modify
  erw [NormalizerLift.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_, rfl, heq_of_eq ?_⟩
  · erw [HilbertRepresentation.mk.injEq]
    refine ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
    ext a x
    change D.char a • C.char a • p.rep.action a x = F.char a • E.char a • p.rep.action a x
    rw [smul_smul, smul_smul, hχ]
  · ext x
    change D.factor p.point • C.factor p.point • p.op x =
      F.factor p.point • E.factor p.point • p.op x
    rw [smul_smul, smul_smul, hδ]

private theorem modify_cancel (D : Multiplier B ω' ω) (hd : ∀ γ, ‖D.factor γ‖ = 1)
    (hχ : ∀ a, D.char a * C.char a = 1) (hδ : ∀ γ, D.factor γ * C.factor γ = 1) :
    (p.modify C hc).modify D hd = p := by
  obtain ⟨M, ⟨V, π, hπ⟩, δ, hn, U, hu⟩ := p
  unfold modify
  erw [NormalizerLift.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_, rfl, heq_of_eq ?_⟩
  · erw [HilbertRepresentation.mk.injEq]
    refine ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
    ext a x
    change D.char a • C.char a • π a x = π a x
    rw [smul_smul, hχ, one_smul]
  · ext x
    change D.factor δ • C.factor δ • U x = U x
    rw [smul_smul, hδ, one_smul]

theorem modify_reverse : (p.modify C hc).modify C.reverse (C.reverse_norm hc) = p :=
  p.modify_cancel C hc C.reverse (C.reverse_norm hc)
    (fun a => inv_mul_cancel₀ (C.char_ne_zero a)) (fun γ => inv_mul_cancel₀ (C.nonzero γ))

theorem twist_modify {n : ℕ} (H : Height B n) (z : PW.imaginary n) :
    (p.twist H z).modify C hc = (p.modify C hc).twist H z :=
  p.modify_modify_eq (H.twist ω z) (H.twist_norm ω z) C hc C hc
    (H.twist ω' z) (H.twist_norm ω' z) (fun _ => mul_comm _ _) (mul_comm _ _)

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P P₀ : ParabolicPair R}

section Discrete

variable {p} (h : P.leviSubgroup = p.levi)

local notation "σ" => p.onLevi P h
private abbrev modifiedLevi : HilbertRepresentation.{u,w} P.leviSubgroup where
  Space := p.rep.Space
  action := (p.modifyRep C).action.comp (Subgroup.inclusion h.le)
  continuous_action := ((p.modify C hc).onLevi P h).continuous_action

local notation "τ" => modifiedLevi C hc h
local notation "K" => P.leviGroup.maximalCompact

private theorem modified_unitary (hu : (σ).IsUnitary) : (τ).IsUnitary := by
  intro g x y
  change ⟪C.char g • (σ).action g x, C.char g • (σ).action g y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm _ (C.char _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, (C.unitary_char hc p.point).2, hu]
  simp

private theorem modified_admissible (ha : IsAdmissibleLC (σ).action K) :
    IsAdmissibleLC (τ).action K := by
  intro d ρ hρ
  let ρ' : K →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun k => C.reverse.char (k.val : G) • ρ k
      map_one' := by simp
      map_mul' := by intro a b; simp only [Subgroup.coe_mul, map_mul, smul_mul_smul_comm] }
  have hρ' : Continuous ρ' :=
    (C.reverse.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).smul hρ
  have : FiniteDimensional ℂ (intertwiners (σ).action K d ρ') := ha d ρ' hρ'
  change FiniteDimensional ℂ (intertwiners (τ).action K d ρ)
  apply Submodule.finiteDimensional_of_le (S₂ := intertwiners (σ).action K d ρ')
  intro T hT k x
  change T (Matrix.mulVec ((C.char (k.val : G))⁻¹ • ρ k) x) = (σ).action k.val (T x)
  rw [Matrix.smul_mulVec, map_smul, hT k x]
  exact inv_smul_smul₀ (C.char_ne_zero (k.val : G)) ((σ).action k.val (T x))

private theorem finite_of_modified (v : p.rep.Space)
    (hv : v ∈ kFiniteVectors (linearRepresentation (τ).action) K) :
    v ∈ kFiniteVectors (linearRepresentation (σ).action) K := by
  rw [mem_kFiniteVectors_iff] at hv ⊢
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
    (Set.range fun k : K => linearRepresentation (τ).action k.val v)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hk : C.char (k.val : G) • (σ).action k.val v ∈ Submodule.span ℂ
      (Set.range fun k : K => linearRepresentation (τ).action k.val v) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hv' := Submodule.smul_mem _ (C.char (k.val : G))⁻¹ hk
  rw [inv_smul_smul₀ (C.char_ne_zero _)] at hv'
  exact hv'

private theorem modified_discrete (hu : (τ).IsUnitary)
    (hd : P.leviGroup.IsIrreducibleDiscreteSeries σ) :
    P.leviGroup.IsIrreducibleDiscreteSeries τ := by
  obtain ⟨⟨hne, hirr⟩, ha, m, b, μ, hm, -, hl⟩ := hd
  refine ⟨⟨hne, ?_⟩, modified_admissible C hc h ha, m, b, μ, hm, fun g => hu g, ?_⟩
  · intro W hw hi
    apply hirr W hw
    intro g x hx
    have hg := W.smul_mem (C.char (g : G))⁻¹ (hi g x hx)
    change (C.char (g : G))⁻¹ • C.char g • (σ).action g x ∈ W at hg
    rwa [inv_smul_smul₀ (C.char_ne_zero _)] at hg
  · intro v hv w hw
    have hl' := hl v (finite_of_modified C hc h v hv) w (finite_of_modified C hc h w hw)
    apply hl'.congr_norm (continuous_coefficient P.leviGroup τ v w).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro g
    change ‖⟪v, (σ).action g.val w⟫_ℂ‖ = ‖⟪v, C.char (g.val : G) • (σ).action g.val w⟫_ℂ‖
    rw [inner_smul_right, norm_mul, (C.unitary_char hc p.point).2, one_mul]

end Discrete

variable {p}

theorem IsElliptic.modify (hp : p.IsElliptic P₀) : (p.modify C hc).IsElliptic P₀ := by
  obtain ⟨h₀, he, P, h, ν, hm, hr, hu, hd, hn, ha, hf⟩ := hp
  obtain ⟨⟨μ, hμ⟩, hi⟩ := inductionMultiplier C hc p P h
  obtain ⟨-, hfull, hsplit⟩ := hi ν μ hμ
  have hu' := modified_unitary C hc h hu
  refine ⟨h₀, (p.modify_essential_iff C hc).mpr he, P, h, ν + μ, hm, hr, hu',
    modified_discrete C hc h hu' hd, ?_, hsplit ha, hfull.mpr hf⟩
  intro Y
  change (ν Y + μ Y).re = 0
  rw [Complex.add_re, hn, (hμ Y).1, zero_add]

theorem modify_elliptic_iff (p : NormalizerLift.{u,v,w} B ω) (P₀ : ParabolicPair R) :
    (p.modify C hc).IsElliptic P₀ ↔ p.IsElliptic P₀ := by
  refine ⟨fun hp => ?_, fun hp => hp.modify C hc⟩
  have h := hp.modify C.reverse (C.reverse_norm hc)
  rwa [modify_reverse] at h

theorem modify_zero_iff (p : NormalizerLift.{u,v,w} B ω) (P₀ : ParabolicPair R)
    (hχ : ∀ a ∈ fixedSplit R B, C.char a = 1) :
    (p.modify C hc).IsEllipticZero P₀ ↔ p.IsEllipticZero P₀ := by
  refine and_congr (p.modify_elliptic_iff C hc P₀) (and_congr Iff.rfl ?_)
  refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun x => ?_
  change (C.char a • p.rep.action a x = x) ↔ p.rep.action a x = x
  rw [hχ a ha, one_smul]

end NormalizerLift

theorem ellipticMultiplier : EllipticMultiplierStatement.{d,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B ω ω' C hc
  constructor
  · intro q
    exact q.modify_cancel C.reverse (C.reverse_norm hc) C hc
      (fun a => mul_inv_cancel₀ (C.char_ne_zero a)) (fun γ => mul_inv_cancel₀ (C.nonzero γ))
  · intro p
    exact ⟨p.modify_reverse C hc, p.modify_elliptic_iff C hc P₀, fun {_} => p.twist_modify C hc,
      p.modify_zero_iff C hc P₀⟩

end Langlands.Endoscopy.Archimedean
