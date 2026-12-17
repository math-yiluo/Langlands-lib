import Langlands.Representation.RealReductive.VoganLoweringHull
import Langlands.Representation.RealReductive.VoganCoinducedConstants
import Langlands.Representation.RealReductive.VoganBottomSpectrum

/-! # A sharp grading bound on coinduced vectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open VoganLieResolution RealGrading
open Langlands.Archimedean.HarishChandraPair Langlands.Algebra UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open private conj_positive conj_mem_iff_opposite from
  Langlands.Representation.RealReductive.VoganOppositeNilradical
open private complexLieConj complexLieConj_involutive from
  Langlands.Representation.RealReductive.CartanRootComplexConjugation
open private conj_grading_lie from Langlands.Representation.RealReductive.CompactGradingNormalizer
open private VoganLieResolution.shift_eigen from Langlands.Representation.RealReductive.VoganLoweringHull
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
local notation "Z" => (γ.compactGradingPoint : R.complexLieAlgebra)
local notation "N" => Q.oppositeNilradical

theorem HasRootGeometry.opposite_eq_positive (h : Q.HasRootGeometry γ.cartan γ.weight) :
    Q.oppositeNilradical.toSubmodule = positivePart (-(Z)) := by
  ext X
  change X ∈ (N) ↔ _
  rw [← conj_mem_iff_opposite Q,h.nil_eq_positive]
  have hc : ∀ Y, complexLieConj R ⁅Z,Y⁆ = ⁅-(Z),complexLieConj R Y⁆ :=
    conj_grading_lie R γ.gradingGenerator
  constructor
  · intro hx
    have he := conj_positive hc hx
    rwa [complexLieConj_involutive X] at he
  · exact conj_positive (T := -(Z)) (fun Y => by rw [neg_lie,map_neg,hc,neg_lie,neg_neg])

namespace Coinduced
variable {W : ModuleRep.{v,u,w} Q.parabolicPair}
local notation "j" => LieEnvelopingEquiv.map Q.oppositeNilradical.incl
local notation "π" => lieAction Q W
/-- The counit with domain written as the subspace of functions. -/
abbrev evaluation (Q : VoganThetaParabolic R) (W : ModuleRep.{v,u,w} Q.parabolicPair) :
    space Q W →ₗ[ℂ] W.Space := counit Q W
local notation "e" => evaluation Q W

theorem evaluation_constants (x : W.Space) : e (constants Q W x) = x := counit_constants Q W x

/-- Evaluation at one detects an opposite-stable set of coinduced functions. -/
theorem counit_detects (S : Set (space Q W)) (he : ∀ f ∈ S, e f = 0)
    (hs : ∀ X : (N), ∀ f ∈ S, π X.val f ∈ S) {f} (hf : f ∈ S) : f = 0 := by
  have h (a : UniversalEnvelopingAlgebra ℂ (N)) (b : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
      (hb : ∀ g ∈ S, g.val b = 0) : ∀ g ∈ S, g.val (b * j a) = 0 := by
    induction a using envInduction generalizing b with
    | algebraMap c =>
      intro g hg
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_smul,
        hb g hg,smul_zero]
    | ι X =>
      intro g hg
      rw [LieEnvelopingEquiv.map_generator]
      exact hb _ (hs X g hg)
    | add a c ha hc =>
      intro g hg
      rw [map_add,mul_add,map_add,ha b hb g hg,hc b hb g hg,zero_add]
    | mul a c ha hc =>
      rw [map_mul,← mul_assoc]
      exact hc _ (ha b hb)
  apply ext_opposite
  intro a
  have hv := h a 1 he f hf
  rw [one_mul] at hv
  exact hv

/-- The grading acts by a fixed scalar after evaluation at the unit. -/
def HasCoefficientScalar (γ : VoganCharacterData R) (W : ModuleRep.{v,u,w} Q.parabolicPair)
    (z : ℂ) : Prop := ∀ f : space Q W,
    evaluation Q W (lieAction Q W γ.compactGradingPoint.val f) = z • evaluation Q W f

private theorem action_opposite {S : Submodule ℂ (space Q W)}
    (h : Q.HasRootGeometry γ.cartan γ.weight) (X : (N)) (f : space Q W)
    (hs : ∀ (a : ℝ) (Y : R.complexLieAlgebra), ⁅Z,Y⁆ = (a : ℂ) • Y → a < 0 → π Y f ∈ S) :
    π X.val f ∈ S := by
  have hx : X.val ∈ positivePart (-(Z)) := by
    rw [← h.opposite_eq_positive]; exact X.property
  generalize X.val = Y at hx ⊢
  unfold positivePart at hx
  induction hx using Submodule.iSup_induction' with
  | mem a Y hy =>
    rw [Module.End.mem_eigenspace_iff,LieAlgebra.ad_apply,neg_lie] at hy
    refine hs (-a.val) Y ?_ (neg_neg_of_pos a.property)
    rw [Complex.ofReal_neg,neg_smul,← hy,neg_neg]
  | zero => rw [map_zero,LinearMap.zero_apply]; exact S.zero_mem
  | add _ _ _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact S.add_mem ha hb

namespace HasCoefficientScalar
variable {z : ℂ} (hz : HasCoefficientScalar γ W z) (h : Q.HasRootGeometry γ.cartan γ.weight)
include hz h

set_option maxHeartbeats 500000 in
theorem lower_eq_zero {f : space Q W} (hf : f ∈ lowerSpectrum (π (Z)) z.re) : f = 0 := by
  refine counit_detects (↑(lowerSpectrum (π (Z)) z.re)) ?_ ?_ hf
  · intro g hg
    change g ∈ lowerSpectrum _ _ at hg
    unfold lowerSpectrum at hg
    induction hg using Submodule.iSup_induction' with
    | mem c x hx =>
      have he := hz x
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [hx,map_smul,← sub_eq_zero,← sub_smul] at he
      exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr fun he =>
        c.property.ne (congrArg Complex.re he))
    | zero => rw [map_zero]
    | add _ _ _ _ ha hb => rw [map_add,ha,hb,zero_add]
  · intro X g hg
    exact action_opposite h X g fun _ _ he ha => lowerSpectrum_action he ha.le hg

set_option maxHeartbeats 600000 in
theorem eq_constants {f : space Q W} {a : ℂ} (ha : a.re ≤ z.re)
    (hf : π (Z) f = a • f) : f = constants Q W (e f) := by
  have hk (X : N) : π X.val f = 0 := by
    apply hz.lower_eq_zero h
    refine action_opposite h X f fun b Y he hb => ?_
    have hl : ((b : ℂ) + a).re < z.re := by
      rw [Complex.add_re,Complex.ofReal_re]; exact (add_lt_of_neg_left a.re hb).trans_le ha
    exact Submodule.mem_iSup_of_mem (⟨_,hl⟩ : {c : ℂ // c.re < z.re})
      (VoganLieResolution.shift_eigen he (Module.End.mem_eigenspace_iff.mpr hf))
  apply sub_eq_zero.mp
  refine counit_detects {g | e g = 0 ∧ ∀ X : N, π X.val g = 0} (fun _ hg => hg.1) ?_ ?_
  · intro X g hg
    rw [hg.2 X]
    exact ⟨map_zero _,fun _ => map_zero _⟩
  · exact ⟨by rw [map_sub,evaluation_constants,sub_self],fun X => by
      rw [map_sub,hk,lie_opposite_constants,sub_self]⟩

end HasCoefficientScalar
end Coinduced
end Langlands.RealReductive.VoganThetaParabolic
