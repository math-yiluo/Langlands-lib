import Langlands.Endoscopy.Archimedean.InductionMultiplier
import Langlands.Endoscopy.Archimedean.LiftInductionProof
import Langlands.Endoscopy.Archimedean.LiftTwistProof
import Langlands.Endoscopy.Archimedean.HeightInductionProof
import Langlands.Representation.RealReductive.CartanCoverExponential

/-! # Character multiplication on sections and comparison of the commutants -/

noncomputable section
open Langlands.RealReductive Langlands.LinearLieGroup

namespace Langlands.Endoscopy.Archimedean

universe d u v w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω ω' : G →* ℂ}
  (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1)

namespace Multiplier

omit [IsTopologicalGroup G] in
include hc in
theorem unitary_char (δ : X) : UnitaryCharacter C.char := by
  refine ⟨C.continuous, fun g => ?_⟩
  have h := hc (B.left g δ)
  rw [C.left, norm_mul, hc, mul_one] at h
  exact h

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

include hc in
theorem exists_shift (δ : X) (P : ParabolicPair R) : ∃ μ, C.IsShift P μ := by
  let f : P.splitPart → ℂ := fun Y => C.char (P.splitPartExp Y)
  have hf : Continuous f := C.continuous.comp (continuous_subtype_val.comp P.continuous_splitPartExp)
  have hz : f 0 = 1 := by simp [f, P.splitPartExp_zero]
  have ha (Y Z : P.splitPart) : f (Y + Z) = f Y * f Z := by
    simp only [f, P.splitPartExp_add, Subgroup.coe_mul, map_mul]
  obtain ⟨μ, he⟩ := RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add hf hz ha
  refine ⟨μ, fun Y => ⟨?_, he Y⟩⟩
  have hn : ‖Complex.exp (μ Y)‖ = 1 := (congrArg norm (he Y).symm).trans
    ((C.unitary_char hc δ).2 (P.splitPartExp Y))
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at hn
  exact hn

end Multiplier

namespace NormalizerLift
open Langlands.Endoscopy.Archimedean.Induction

variable {C hc} {P : ParabolicPair R} {ν μ : P.ComplexDual} (p : NormalizerLift.{u,v,w} B ω)
  (hP : P.leviSubgroup = p.levi)

private theorem char_inducing (hμ : C.IsShift P μ) (s : P.inducingSubgroup) :
    C.char s = C.char (P.zeroLeviPart (P.inducingLevi s)) *
      Complex.exp (μ (P.splitCoord (P.inducingLevi s))) := by
  have hs : C.char (s : G) = C.char (P.inducingLevi s) := by
    obtain ⟨m, hm, n, hn, he⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
    rw [P.inducingLevi_eq hm hn he, ← he, map_mul, character_nilradical C.continuous hn, mul_one]
  rw [hs, ← (hμ _).2, ← map_mul, P.zeroLeviPart_mul_splitPartExp]

private theorem shift_scalar (a b c z : ℂ) :
    Complex.exp (a + b + c) * z = z * Complex.exp b * Complex.exp (a + c) := by
  simp only [Complex.exp_add]
  ring

/-- All of the character on the inducing subgroup is accounted for by
its zero Levi restriction and the shift of the split exponent. -/
theorem inducingRep_modify (hc : ∀ γ, ‖C.factor γ‖ = 1) (ν : P.ComplexDual)
    (hμ : C.IsShift P μ) (s : P.inducingSubgroup) (x : p.rep.Space) :
    P.inducingRep ((p.modify C hc).zeroLeviRep P hP) (ν + μ) s x =
      C.char s • P.inducingRep (p.zeroLeviRep P hP) ν s x := by
  let l := P.inducingLevi s
  let y := (p.zeroLeviRep P hP).action (P.zeroLeviPart l) x
  change Complex.exp (ν (P.splitCoord l) + μ (P.splitCoord l) + (P.rho (P.splitCoord l) : ℂ)) •
    (C.char (P.zeroLeviPart l) • y) = C.char s •
      (Complex.exp (ν (P.splitCoord l) + (P.rho (P.splitCoord l) : ℂ)) • y)
  rw [smul_smul, smul_smul, char_inducing hμ, shift_scalar]

variable (C hc)
local notation "oldRep" => zeroLeviRep p P hP
local notation "newRep" => zeroLeviRep (p.modify C hc) P hP

private def modificationData (ν : P.ComplexDual) (hμ : C.IsShift P μ) :
    TransportData P oldRep ν P newRep (ν + μ) (MulEquiv.refl G) C.char where
  continuous := continuous_id
  continuous_symm := continuous_id
  unitary := C.unitary_char hc p.point
  subgroup _ := Iff.rfl
  op := LinearIsometryEquiv.refl ℂ p.rep.Space
  intertwines s t e x := by
    have hst : s = t := Subtype.ext e
    subst t
    exact p.inducingRep_modify hP hc ν hμ s x

variable {C}

theorem exists_modification (ν : P.ComplexDual)
    (hμ : C.IsShift P μ) : ∃ V, p.IsModification C hc P hP ν μ V := by
  let A := p.modificationData C hc hP ν hμ
  have he (F : sections P oldRep ν) (x : G) :
      (A.sectionEquiv F).val x = C.char x⁻¹ • F.val x := A.sectionEquiv_apply F x
  have hn (F : sections P oldRep ν) : ‖embed P newRep (ν + μ) (A.sectionEquiv F)‖ = ‖embed P oldRep ν F‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [norm_embed_sq, norm_embed_sq]
    congr 1
    funext k
    rw [he]
    change ‖C.char (k : G)⁻¹ • F.val k‖ ^ 2 = ‖F.val k‖ ^ 2
    rw [norm_smul, (C.unitary_char hc p.point).2, one_mul]
  let V := A.sectionEquiv.extendOfIsometry (embed P oldRep ν) (embed P newRep (ν + μ))
    denseRange_embed denseRange_embed hn
  have hv (F : sections P oldRep ν) : V (embed P oldRep ν F) = embed P newRep (ν + μ) (A.sectionEquiv F) :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _
  have hu : A.IsTransport V := by
    refine (A.isTransport_iff V).mpr ⟨1, one_pos, fun F => ?_⟩
    rw [hv, Complex.ofReal_one, one_smul]
  refine ⟨V, fun F => ⟨A.sectionEquiv F, he F, hv F⟩, fun D => ?_, A.transport_intertwines hu⟩
  obtain ⟨F, rfl⟩ := A.sectionEquiv.surjective D
  exact ⟨F, he F, hv F⟩

variable {hc p hP} {V W : p.Modification C hc P hP ν μ}

theorem IsModification.unique (hV : p.IsModification C hc P hP ν μ V)
    (hW : p.IsModification C hc P hP ν μ W) : V = W := by
  apply DFunLike.coe_injective
  apply (denseRange_embed (P := P) (σ := oldRep) (ν := ν)).equalizer V.continuous W.continuous
  funext F
  obtain ⟨D, hd, hv⟩ := hV.forward F
  obtain ⟨D', hd', hw⟩ := hW.forward F
  have he : D = D' := Subtype.ext (funext fun x => (hd x).trans (hd' x).symm)
  subst D'
  exact hv.trans hw.symm

theorem IsModification.symm_action (hV : p.IsModification C hc P hP ν μ V)
    (g : G) (x : ((p.modify C hc).inducedRep P hP (ν + μ)).Space) :
    V.symm (((p.modify C hc).inducedRep P hP (ν + μ)).action g x) =
      C.char g • (p.inducedRep P hP ν).action g (V.symm x) := by
  obtain ⟨x, rfl⟩ := V.surjective x
  rw [hV.intertwines, map_smul, V.symm_apply_apply, V.symm_apply_apply]

variable (p hP C hc) in
theorem modify_action (a : P.leviSubgroup) (x : p.rep.Space) :
    ((p.modify C hc).onLevi P hP).action a x = C.char a • (p.onLevi P hP).action a x := rfl

variable (p hP C hc) in
theorem modify_stabilizer : weylStabilizer P.leviSubgroup ((p.modify C hc).onLevi P hP) =
    weylStabilizer P.leviSubgroup (p.onLevi P hP) := by
  ext c
  unfold weylStabilizer
  refine exists_congr fun g => exists_congr fun e => exists_congr fun U =>
    and_congr_right fun _ => and_congr_right fun he => ?_
  refine forall_congr' fun a => forall_congr' fun x => ?_
  have hχ : C.char (e a) = C.char a := C.char_conj (he a)
  erw [modify_action, modify_action, map_smul, hχ, smul_right_inj (C.char_ne_zero a)]
  rfl

theorem IsModification.full_iff (hV : p.IsModification C hc P hP ν μ V) :
    FullCommutant P ((p.modify C hc).onLevi P hP) (ν + μ) ↔
      FullCommutant P (p.onLevi P hP) ν := by
  obtain ⟨e⟩ := commutingOperators_equiv
    (π := (p.modify C hc).inducedRep P hP (ν + μ)) (ρ := p.inducedRep P hP ν)
    V.symm C.char hV.symm_action
  unfold FullCommutant
  rw [p.modify_stabilizer C hc hP]
  exact and_congr_right fun _ => ⟨fun ⟨b⟩ => ⟨b.map e⟩, fun ⟨b⟩ => ⟨b.map e.symm⟩⟩

end NormalizerLift

theorem inductionMultiplier : InductionMultiplierStatement.{d,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R X B ω ω' C hc p P hP
  refine ⟨C.exists_shift hc p.point P, fun ν μ hμ => ?_⟩
  obtain ⟨V, hv⟩ := p.exists_modification hc hP ν hμ
  refine ⟨⟨V, hv, fun _ hw => hw.unique hv⟩, hv.full_iff, ?_⟩
  intro hs Y x
  change C.char (P.splitPartExp Y) • (p.onLevi P hP).action (P.splitPartExp Y) x =
    Complex.exp (ν Y + μ Y) • x
  erw [hs, smul_smul, (hμ Y).2, Complex.exp_add, mul_comm]
  rfl

end Langlands.Endoscopy.Archimedean
