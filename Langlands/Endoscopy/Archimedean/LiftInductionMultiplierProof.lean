import Langlands.Endoscopy.Archimedean.LiftInductionMultiplier
import Langlands.Endoscopy.Archimedean.InductionMultiplierProof
import Langlands.Endoscopy.Archimedean.OmegaTraceTwistProof
import Langlands.Analysis.OperatorTraceIsometry

/-! # Multipliers in transport and the induced twisted trace -/

noncomputable section
open Langlands.RealReductive Langlands.Analysis.OperatorIdeals MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w w'

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} {B : TwistedSpace G X}
  {ω ω' : G →* ℂ}

namespace OmegaRepresentation

variable [MeasurableSpace G] [BorelSpace G] {π : OmegaRepresentation.{u,v,w} B ω}
  {ρ : OmegaRepresentation.{u,v,w'} B ω'} {δ : X} {dg : Measure G} {f : X → ℂ} {c : ℂ}

theorem HasTrace.of_isometry (h : π.HasTrace δ dg f c)
    (e : π.ordinary.Space ≃ₗᵢ[ℂ] ρ.ordinary.Space)
    (he : ∀ γ x, ρ.op γ (e x) = e (π.op γ x)) : ρ.HasTrace δ dg f c := by
  obtain ⟨S, hs, hc, hi⟩ := h
  refine ⟨isometryConj e S, isTraceClass_isometryConj e S hs,
    (operatorTrace_isometryConj e S hs).trans hc, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨hx, heq⟩ := hi x
  have hf : (fun g : (⊤ : Subgroup G) => f (B.left g δ) • ρ.ordinary.action g (ρ.op δ (e x))) =
      fun g : (⊤ : Subgroup G) => e (f (B.left g δ) • π.ordinary.action g (π.op δ x)) := by
    funext g
    rw [← ρ.left, ← π.left, he, map_smul]
  rw [hf, isometryConj_apply, heq]
  exact ⟨e.integrable_comp_iff.mpr hx, (e.toLinearIsometry.integral_comp_comm _).symm⟩

theorem hasTrace_iff_of_isometry (e : π.ordinary.Space ≃ₗᵢ[ℂ] ρ.ordinary.Space)
    (he : ∀ γ x, ρ.op γ (e x) = e (π.op γ x)) :
    ρ.HasTrace δ dg f c ↔ π.HasTrace δ dg f c := by
  refine ⟨fun h => h.of_isometry e.symm ?_, fun h => h.of_isometry e he⟩
  intro γ y
  apply e.injective
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

end OmegaRepresentation

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {C : Multiplier B ω ω'} {hc : ∀ γ, ‖C.factor γ‖ = 1} {p : NormalizerLift.{u,v,w} B ω}
  {P Q : ParabolicPair R} {hP : P.leviSubgroup = p.levi} {hQ : Q.leviSubgroup = p.levi}
  {ν μ : P.ComplexDual} {η ξ : Q.ComplexDual}

namespace NormalizerLift

open Langlands.Endoscopy.Archimedean.Induction

variable {V : p.Modification C hc P hP ν μ} {W : p.Modification C hc Q hQ η ξ}
  {J : (p.inducedRep Q hQ η).Space ≃ₗᵢ[ℂ] (p.inducedRep P hP ν).Space}

private theorem modified_intertwines (hv : p.IsModification C hc P hP ν μ V)
    (hw : p.IsModification C hc Q hQ η ξ W)
    (hJ : ∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x))
    (g : G) (x : ((p.modify C hc).inducedRep Q hQ (η + ξ)).Space) :
    modifyIntertwiner V W J (((p.modify C hc).inducedRep Q hQ (η + ξ)).action g x) =
      ((p.modify C hc).inducedRep P hP (ν + μ)).action g (modifyIntertwiner V W J x) := by
  change V (J (W.symm _)) = ((p.modify C hc).inducedRep P hP (ν + μ)).action g (V (J (W.symm x)))
  rw [hw.symm_action, map_smul, map_smul, hJ, hv.intertwines]

private theorem modified_unitary (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1)
    (δ : X) (hθ : Continuous (B.ad δ)) (hu : UnitaryCharacter ω) : UnitaryCharacter ω' := by
  have he : (ω' : G → ℂ) = fun g => C.char (B.ad δ g) * ω g * C.char g⁻¹ := by
    funext g
    rw [C.char_ad, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hn := (C.unitary_char hc δ).2
  constructor
  · rw [he]
    exact ((C.continuous.comp hθ).mul hu.1).mul (C.continuous.comp continuous_inv)
  intro g
  rw [he]
  simp only [norm_mul, hn, hu.2, one_mul]

private theorem scalar_relation (a b c d z : ℂ) (he : a * b = c * d)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (y : E) :
    a • z • b • y = c • z • d • y := by
  rw [smul_comm a z, smul_comm c z, ← mul_smul a b, ← mul_smul c d, he]

private theorem modified_data (hμ : C.IsShift P μ) (hξ : C.IsShift Q ξ)
    (hc : ∀ γ, ‖C.factor γ‖ = 1) (A : p.Transport P hP ν Q hQ η) :
    ∃ A' : (p.modify C hc).Transport P hP (ν + μ) Q hQ (η + ξ),
      ∀ x, A'.op x = C.factor p.point • A.op x := by
  let z : Circle := ⟨C.factor p.point, mem_sphere_zero_iff_norm.mpr (hc _)⟩
  refine ⟨⟨A.continuous, A.continuous_symm, modified_unitary C hc p.point A.continuous A.unitary,
    A.subgroup, A.op.trans (rotation z), ?_⟩, fun _ => rfl⟩
  intro s t e x
  change Q.inducingRep ((p.modify C hc).zeroLeviRep Q hQ) (η + ξ) t (C.factor p.point • A.op x) =
    ω' s • C.factor p.point • A.op (P.inducingRep ((p.modify C hc).zeroLeviRep P hP) (ν + μ) s x)
  have he := C.char_ad p.point s
  change B.ad p.point s = (t : G) at e
  rw [e] at he
  erw [p.inducingRep_modify hQ hc η hξ, p.inducingRep_modify hP hc ν hμ, map_smul,
    A.intertwines s t e, A.op.map_smul (C.char s)]
  exact scalar_relation _ _ _ _ (C.factor p.point) he
    (A.op (P.inducingRep (p.zeroLeviRep P hP) ν s x))

private theorem modified_transport (hv : p.IsModification C hc P hP ν μ V)
    (hw : p.IsModification C hc Q hQ η ξ W)
    {A : p.Transport P hP ν Q hQ η}
    {A' : (p.modify C hc).Transport P hP (ν + μ) Q hQ (η + ξ)}
    (ha : ∀ x, A'.op x = C.factor p.point • A.op x)
    {U : (p.inducedRep P hP ν).Space ≃ₗᵢ[ℂ] (p.inducedRep Q hQ η).Space}
    (hU : A.IsTransport U) :
    ∃ U', A'.IsTransport U' ∧ ∀ x, U' (V x) = C.factor p.point • W (U x) := by
  let z : Circle := ⟨C.factor p.point, mem_sphere_zero_iff_norm.mpr (hc _)⟩
  let U' := V.symm.trans (U.trans (W.trans (rotation z)))
  have eu (x) : U' (V x) = C.factor p.point • W (U x) := by
    change C.factor p.point • W (U (V.symm (V x))) = _
    rw [V.symm_apply_apply]
  refine ⟨U', ?_, eu⟩
  obtain ⟨c, hpos, hu⟩ := hU
  refine ⟨c, hpos, fun F' => ?_⟩
  obtain ⟨F, hf, ev⟩ := hv.backward F'
  obtain ⟨D, hd, e⟩ := hu F
  obtain ⟨D', hd', ew⟩ := hw.forward D
  refine ⟨C.factor p.point • D', fun x => ?_, ?_⟩
  · change C.factor p.point • D'.val (B.ad p.point x) = ω' x⁻¹ • A'.op (F'.val x)
    erw [hd', hd, ha, hf, A.op.map_smul (C.char x⁻¹), ← map_inv (B.ad p.point)]
    exact (smul_comm (C.factor p.point) (C.char (B.ad p.point x⁻¹))
      (ω x⁻¹ • A.op (F.val x))).trans
        (scalar_relation _ _ _ _ (C.factor p.point) (C.char_ad p.point x⁻¹) (A.op (F.val x)))
  · erw [← ev, eu, e, map_smul, ew, map_smul, smul_comm]
    rfl

/-- Form the point operator from any unitary transport and ordinary intertwiner. -/
private theorem induced_of_transport (A : p.Transport P hP ν Q hQ η) (ha : ∀ x, A.op x = p.op x)
    {U : (p.inducedRep P hP ν).Space ≃ₗᵢ[ℂ] (p.inducedRep Q hQ η).Space}
    (hU : A.IsTransport U)
    (hJ : ∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x)) :
    ∃ T, p.IsInduced P hP ν Q hQ η J T ∧ ∀ x, T.op x = J (U x) := by
  let E := (U.trans J).toContinuousLinearEquiv
  have hi (g : G) (x : (p.inducedRep P hP ν).Space) :
      (p.inducedRep P hP ν).action (B.ad p.point g) (J (U x)) =
        ω g • J (U ((p.inducedRep P hP ν).action g x)) := by
    rw [← hJ]
    exact (congrArg J (A.transport_intertwines hU g x)).trans (J.map_smul _ _)
  exact ⟨⟨E.toContinuousLinearMap, E.toUnit.isUnit, hi⟩, ⟨A, ha, U, hU, fun _ => rfl⟩,
    fun _ => rfl⟩

private theorem modify_point (hv : p.IsModification C hc P hP ν μ V)
    (hw : p.IsModification C hc Q hQ η ξ W) (hμ : C.IsShift P μ) (hξ : C.IsShift Q ξ)
    (hJ : ∀ g x, J ((p.inducedRep Q hQ η).action g x) = (p.inducedRep P hP ν).action g (J x))
    {T : TwistedIntertwiner B ω (p.inducedRep P hP ν) p.point}
    (hT : p.IsInduced P hP ν Q hQ η J T) :
    ∃ T', (p.modify C hc).IsInduced P hP (ν + μ) Q hQ (η + ξ) (modifyIntertwiner V W J) T' ∧
      ∀ x, T'.op (V x) = C.factor p.point • V (T.op x) := by
  obtain ⟨A, ha, U, hu, he⟩ := hT
  obtain ⟨A', ha'⟩ := modified_data hμ hξ hc A
  obtain ⟨U', hu', eu⟩ := modified_transport hv hw ha' hu
  have h : ∀ x, A'.op x = (p.modify C hc).op x := by
    intro x
    exact (ha' x).trans (congrArg (fun y : p.rep.Space => C.factor p.point • y) (ha x))
  obtain ⟨T', hT', he'⟩ := induced_of_transport A' h hu' (modified_intertwines hv hw hJ)
  refine ⟨T', hT', fun x => ?_⟩
  rw [he', he]
  change V (J (W.symm (U' (V x)))) = _
  erw [eu, map_smul, W.symm_apply_apply, map_smul, map_smul]
  rfl

end NormalizerLift

omit [IsTopologicalGroup G] in
theorem TwistedIntertwiner.extend_modify {ρ : HilbertRepresentation.{u,w} G}
    {ρ' : HilbertRepresentation.{u,w'} G} {δ : X}
    (T : TwistedIntertwiner B ω ρ δ) (T' : TwistedIntertwiner B ω' ρ' δ)
    (V : ρ.Space ≃ₗᵢ[ℂ] ρ'.Space)
    (hv : ∀ g x, ρ'.action g (V x) = C.char g • V (ρ.action g x))
    (he : ∀ x, T'.op (V x) = C.factor δ • V (T.op x)) (γ : X) (x : ρ.Space) :
    T'.extend.op γ (V x) = C.factor γ • V (T.extend.op γ x) := by
  obtain ⟨g, rfl⟩ := (B.left_bijective δ).surjective γ
  dsimp only
  rw [T'.extend_apply, T.extend_apply, he, map_smul, hv, C.left, mul_smul, smul_comm]

theorem liftInductionMultiplier : LiftInductionMultiplierStatement.{d,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R X B ω ω' C hc p P hP ν μ Q hQ η ξ hμ hξ V W hv hw J hJ
  refine ⟨NormalizerLift.modified_intertwines hv hw hJ, fun T hT => ?_⟩
  obtain ⟨T', hT', he⟩ := NormalizerLift.modify_point hv hw hμ hξ hJ hT
  refine ⟨⟨T', hT', fun _ hS => hS.unique hT'⟩, fun S hS => ?_⟩
  have h := hS.unique hT'
  subst S
  have ht := T.extend_modify (C := C) T' V hv.intertwines he
  refine ⟨ht, ?_⟩
  intro _ _ δ dg f c
  have hi : T'.extend.HasTrace δ dg f c ↔ (T.extend.modify C).HasTrace δ dg f c :=
    OmegaRepresentation.hasTrace_iff_of_isometry (π := T.extend.modify C) (ρ := T'.extend) V
      (fun γ x => (ht γ x).trans (V.map_smul (C.factor γ) (T.extend.op γ x)).symm)
  exact hi.trans (T.extend.hasTrace_modify δ dg f c C)

end Langlands.Endoscopy.Archimedean
