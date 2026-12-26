import Langlands.Endoscopy.Archimedean.InductionTransport
import Langlands.Endoscopy.Archimedean.InductionSectionsProof

/-! # Transport of normalized induction by a twisted group automorphism -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w w'

namespace Induction.TransportData

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {Q : ParabolicPair R} {τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup} {η : Q.ComplexDual}
  {θ : G ≃* G} {ω : G →* ℂ} (A : TransportData P σ ν Q τ η θ ω)

private def forward (F : sections P σ ν) : sections Q τ η := by
  refine ⟨fun y => ω (θ.symm y)⁻¹ • A.op (F.val (θ.symm y)),
    (A.unitary.1.comp A.continuous_symm.inv).smul
      (A.op.continuous.comp (F.property.1.comp A.continuous_symm)), ?_⟩
  intro y t
  let s : P.inducingSubgroup := ⟨θ.symm t, (A.subgroup _).mp (by rw [θ.apply_symm_apply]; exact t.2)⟩
  have ht : θ s = t := θ.apply_symm_apply _
  have hi : θ (s⁻¹ : P.inducingSubgroup) = (t⁻¹ : Q.inducingSubgroup) := by
    rw [Subgroup.coe_inv, map_inv, ht, Subgroup.coe_inv]
  dsimp only
  rw [map_mul, show θ.symm t = (s : G) from rfl, F.property.2,
    mul_inv_rev, map_mul, map_smul, A.intertwines _ _ hi, Subgroup.coe_inv,
    mul_comm (ω _), mul_smul]

private theorem forward_apply (F : sections P σ ν) (x : G) :
    (A.forward F).val (θ x) = ω x⁻¹ • A.op (F.val x) := by
  change ω (θ.symm (θ x))⁻¹ • A.op (F.val (θ.symm (θ x))) = _
  rw [θ.symm_apply_apply]

private def backward (D : sections Q τ η) : sections P σ ν := by
  refine ⟨fun x => ω x • A.op.symm (D.val (θ x)),
    A.unitary.1.smul (A.op.symm.continuous.comp (D.property.1.comp A.continuous)), ?_⟩
  intro x s
  let t : Q.inducingSubgroup := ⟨θ s, (A.subgroup _).mpr s.2⟩
  have ht : θ s = t := rfl
  have hi : θ (s⁻¹ : P.inducingSubgroup) = (t⁻¹ : Q.inducingSubgroup) := by
    rw [Subgroup.coe_inv, map_inv, ht, Subgroup.coe_inv]
  dsimp only
  rw [map_mul, map_mul, ht, D.property.2, mul_smul, map_smul]
  congr 1
  apply A.op.injective
  rw [map_smul, A.op.apply_symm_apply]
  conv_rhs => rw [← one_smul ℂ (A.op _), ← map_one ω, ← mul_inv_cancel (s : G), map_mul, mul_smul]
  rw [← Subgroup.coe_inv, ← A.intertwines _ _ hi, A.op.apply_symm_apply]

/-- Algebraic transport before the normalization of the Hilbert norm. -/
def sectionEquiv : sections P σ ν ≃ₗ[ℂ] sections Q τ η where
  toFun := A.forward
  invFun := A.backward
  left_inv F := by
    apply Subtype.ext
    funext x
    change ω x • A.op.symm ((A.forward F).val (θ x)) = F.val x
    rw [A.forward_apply, map_smul, A.op.symm_apply_apply, ← mul_smul, ← map_mul,
      mul_inv_cancel, map_one, one_smul]
  right_inv D := by
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := θ.surjective y
    rw [A.forward_apply]
    change ω x⁻¹ • A.op (ω x • A.op.symm (D.val (θ x))) = D.val (θ x)
    rw [map_smul, A.op.apply_symm_apply, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  map_add' F F' := by
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := θ.surjective y
    simp only [Submodule.coe_add, Pi.add_apply, A.forward_apply, map_add, smul_add]
  map_smul' z F := by
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := θ.surjective y
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, A.forward_apply, map_smul,
      RingHom.id_apply]
    exact smul_comm _ _ _

theorem sectionEquiv_apply (F : sections P σ ν) (x : G) :
    (A.sectionEquiv F).val (θ x) = ω x⁻¹ • A.op (F.val x) := A.forward_apply F x

theorem isTransport_iff (U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η) :
    A.IsTransport U ↔ ∃ c : ℝ, 0 < c ∧ ∀ F,
      U (embed P σ ν F) = (c : ℂ) • embed Q τ η (A.sectionEquiv F) := by
  constructor
  · rintro ⟨c, hc, hu⟩
    refine ⟨c, hc, fun F => ?_⟩
    obtain ⟨D, hD, he⟩ := hu F
    have hd : D = A.sectionEquiv F := by
      apply Subtype.ext
      funext y
      obtain ⟨x, rfl⟩ := θ.surjective y
      rw [hD, A.sectionEquiv_apply]
    rw [he, hd]
  · rintro ⟨c, hc, hu⟩
    exact ⟨c, hc, fun F => ⟨A.sectionEquiv F, A.sectionEquiv_apply F, hu F⟩⟩

theorem exists_transport (hσ : σ.IsUnitary) (hν : ∀ Y, (ν Y).re = 0)
    (hτ : τ.IsUnitary) (hη : ∀ Y, (η Y).re = 0) : ∃ U, A.IsTransport U := by
  obtain ⟨c, hc, he⟩ := norm_comparison hσ hν hτ hη θ A.continuous A.continuous_symm
  have h (F : sections P σ ν) :
      ‖embed Q τ η (A.sectionEquiv F)‖ = c * ‖embed P σ ν F‖ := by
    apply he
    intro x
    rw [A.sectionEquiv_apply, norm_smul, A.unitary.2, one_mul, A.op.norm_map]
  have hi : 0 < c⁻¹ := inv_pos.mpr hc
  let a := Units.mk0 ((c⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hi.ne')
  let e := A.sectionEquiv.trans (LinearEquiv.smulOfUnit a)
  have hv (F : sections P σ ν) : embed Q τ η (e F) =
      ((c⁻¹ : ℝ) : ℂ) • embed Q τ η (A.sectionEquiv F) :=
    map_smul (embed Q τ η) _ _
  have hn (F : sections P σ ν) : ‖embed Q τ η (e F)‖ = ‖embed P σ ν F‖ := by
    rw [hv, norm_smul, Complex.norm_of_nonneg hi.le, h, inv_mul_cancel_left₀ hc.ne']
  refine ⟨e.extendOfIsometry (embed P σ ν) (embed Q τ η) denseRange_embed denseRange_embed hn,
    (A.isTransport_iff _).mpr ⟨c⁻¹, hi, fun F => ?_⟩⟩
  rw [LinearEquiv.extendOfIsometry_eq, hv]

theorem unique_transport {U V : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η}
    (hU : A.IsTransport U) (hV : A.IsTransport V) : U = V := by
  obtain ⟨c, hc, hu⟩ := (A.isTransport_iff U).mp hU
  obtain ⟨b, hb, hv⟩ := (A.isTransport_iff V).mp hV
  apply DFunLike.coe_injective
  apply (denseRange_embed (P := P) (σ := σ) (ν := ν)).equalizer U.continuous V.continuous
  funext F
  simp only [Function.comp_apply, hu, hv]
  by_cases hz : embed Q τ η (A.sectionEquiv F) = 0
  · rw [hz, smul_zero, smul_zero]
  have h : ‖U (embed P σ ν F)‖ = ‖V (embed P σ ν F)‖ := by rw [U.norm_map, V.norm_map]
  rw [hu, hv, norm_smul, norm_smul, Complex.norm_of_nonneg hc.le,
    Complex.norm_of_nonneg hb.le] at h
  rw [mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) h]

theorem translate_sectionEquiv (g : G) (F : sections P σ ν) :
    translate (θ g) (A.sectionEquiv F) = ω g • A.sectionEquiv (translate g F) := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := θ.surjective y
  change (A.sectionEquiv F).val ((θ g)⁻¹ * θ x) = ω g • (A.sectionEquiv (translate g F)).val (θ x)
  rw [← map_inv, ← map_mul, A.sectionEquiv_apply, A.sectionEquiv_apply,
    mul_inv_rev, inv_inv, map_mul, mul_comm, mul_smul]
  rfl

private theorem intertwines_section (g : G) (F : sections P σ ν) :
    Q.normalizedInductionRep τ η (θ g) (embed Q τ η (A.sectionEquiv F)) =
      ω g • embed Q τ η (A.sectionEquiv (translate g F)) := by
  rw [← embed_translate, A.translate_sectionEquiv]
  exact (embed Q τ η).map_smul _ _

private theorem intertwines_scaled
    {U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η}
    (c : ℂ) (hu : ∀ F, U (embed P σ ν F) = c • embed Q τ η (A.sectionEquiv F))
    (g : G) (F : sections P σ ν) :
    Q.normalizedInductionRep τ η (θ g) (U (embed P σ ν F)) =
      ω g • U (P.normalizedInductionRep σ ν g (embed P σ ν F)) := by
  let T := Q.normalizedInductionRep τ η (θ g)
  have h₁ := congrArg T (hu F)
  have h₂ := T.map_smul c (embed Q τ η (A.sectionEquiv F))
  have h₃ := congrArg (fun y => c • y) (A.intertwines_section g F)
  have h₄ := smul_comm c (ω g) (embed Q τ η (A.sectionEquiv (translate g F)))
  have h₅ := congrArg (fun y => ω g • y) (hu (translate g F)).symm
  have h₆ := congrArg (fun y => ω g • U y) (embed_translate g F)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

theorem transport_intertwines {U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η}
    (hU : A.IsTransport U) (g : G) (x : P.normalizedInductionSpace σ ν) :
    Q.normalizedInductionRep τ η (θ g) (U x) = ω g • U (P.normalizedInductionRep σ ν g x) := by
  obtain ⟨c, _, hu⟩ := (A.isTransport_iff U).mp hU
  have he : (fun y => Q.normalizedInductionRep τ η (θ g) (U y)) =
      (fun y => ω g • U (P.normalizedInductionRep σ ν g y)) := by
    refine (denseRange_embed (P := P) (σ := σ) (ν := ν)).equalizer ?_ ?_ ?_
    · exact (Q.normalizedInductionRep τ η (θ g)).continuous.comp U.continuous
    · exact (U.continuous.comp (P.normalizedInductionRep σ ν g).continuous).const_smul (ω g)
    funext F
    exact A.intertwines_scaled (U := U) c hu g F
  exact congrFun he x

end Induction.TransportData

theorem inductionTransport : InductionTransportStatement.{d,u,v,w,w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ ν Q τ η X B δ ω A hσ hν hτ hη
  constructor
  · obtain ⟨U, hU⟩ := A.exists_transport hσ hν hτ hη
    exact ⟨U, hU, fun _ hV => A.unique_transport hV hU⟩
  intro U hU
  refine ⟨A.transport_intertwines hU, fun J hJ => ?_⟩
  let E := (U.trans J).toContinuousLinearEquiv
  have ht (g : G) (x : P.normalizedInductionSpace σ ν) :
      P.normalizedInductionRep σ ν (B.ad δ g) (J (U x)) =
        ω g • J (U (P.normalizedInductionRep σ ν g x)) := by
    rw [← hJ, A.transport_intertwines hU, map_smul]
  exact ⟨⟨E.toContinuousLinearMap, E.toUnit.isUnit, ht⟩, fun _ => rfl⟩

end Langlands.Endoscopy.Archimedean
