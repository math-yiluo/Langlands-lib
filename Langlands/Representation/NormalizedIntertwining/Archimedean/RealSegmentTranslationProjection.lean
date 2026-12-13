import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalCoinduction
import Langlands.Representation.RealReductive.Vogan.ZuckermanCentralSplit

/-! # Extremal translation projection for a real segment pair -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra
variable {n p m r s k : ℕ} (B : BlockShape n)
  (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k))
variable (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "I" => RealSegmentStringIndex r s
local notation "P" => @Sum.inl (Fin r) (Fin s ⊕ Fin s ⊕ Fin r)
local notation "U" => (fun j : Fin s => (Sum.inr (Sum.inl j) : I))

variable (S T : TranslationSubset n p) (pad : Fin k → ℝ) (b b' t u a' : ℝ)
local notation "V" => (fun j : Fin s => (Sum.inr (Sum.inr (Sum.inl j)) : I))
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

/-- Paired grading and four-string conditions for isolating the extremal line. -/
def RealSegmentTranslationData : Prop :=
  (∀ i, e (σ i) = -e i) ∧
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) ∧
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) ∧
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) ∧
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) ∧
  (∀ i ∈ S.val, ∀ j ∉ S.val, e j < e i) ∧ (∀ i ∈ T.val, ∀ j ∉ T.val, e i < e j) ∧
  0 < r ∧ 0 < s ∧ 0 ≤ u ∧ u ≤ t ∧ |b - b'| ≤ t - u ∧ (a' = 0 ∨ a' = m) ∧
  (m : ℝ) * p ≤ r * (m : ℝ) + s * a' ∧
  realSegmentStringBase B c E pad = realSegmentFourStrings r s (b+t+m) (b'+u+a') (b'-u-a') (b-t-m) ∧
  realSegmentStringWeight E v₀ = realSegmentFourCorrections r s m a' ∧
  StringReversesBlock B E P ∧ StringReversesBlock B E U ∧ StringReversesBlock B E V

/-- Split realization of the full generalized character subspace by a central operator. -/
def RealSegmentCentralProjection (ξ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (H₀ H : ModuleRep.{0,0,0} (glReal n).harishChandraPair) : Prop :=
  ∃ (z : (glReal n).envelopingCenter) (a : H₀.Space →ₗ[ℂ] H.Space) (b : H.Space →ₗ[ℂ] H₀.Space),
    ξ z = 1 ∧ H₀.Intertwines H a ∧ H.Intertwines H₀ b ∧ b.comp a = LinearMap.id ∧
      a.comp b = lift ℂ H.lieAction z.val ∧
      ∀ x : H.Space, x ∈ LinearMap.range a ↔ ∀ t : (glReal n).envelopingCenter, ∃ l : ℕ,
        ((lift ℂ H.lieAction t.val - algebraMap ℂ (Module.End ℂ H.Space) (ξ t)) ^ l) x = 0

variable (W₀ W : ModuleRep.{0,0,0} Q.parabolicPair) (i : W₀.Space →ₗ[ℂ] W.Space)
  (g : W.Space →ₗ[ℂ] (TranslationTensorIndex n p m → ℂ)) (j : ℕ)
  (H₀ H : ModuleRep.{0,0,0} (glReal n).harishChandraPair)

/-- Translation projection for coefficients embedded in the scalar twist of the
finite tensor, with the smaller coefficient mapping onto its extremal line. -/
def RealSegmentTranslationProjectionStatement : Prop :=
  RealSegmentTranslationData (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a' →
  W₀.Intertwines W i → Function.Injective i → Function.Injective g →
  (∀ X x, g (W.lieAction X x) = π X (g x)) →
  LinearMap.range (g.comp i) = realSegmentExtremalSubspace (m := m) S T →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W₀ H₀ →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W H →
  RealSegmentCentralProjection χ H₀ H

set_option maxHeartbeats 1200000 in
theorem realSegmentTranslationProjection :
    RealSegmentTranslationProjectionStatement B E e σ hσ Q hQ α c S T pad b b' t u a'
      W₀ W i g j H₀ H := by
  rintro ⟨he, hProjection, hGrade, hUpper, hα, hS, hT, hr, hs, hu, hut, hb, ha', hbudget,
    hbase, h₀, hP, hU, hV⟩ hi hinj hg hgLie him ⟨C₀, ε₀, hc₀, hh₀⟩ ⟨C, ε, hc, hh⟩
  apply zuckermanCentralSplit Q W₀ W i C₀ C ε₀ ε χ j H₀ H
    (connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)) hi hinj hc₀ hc _ _ hh₀ hh
  · apply realSegmentExtremalCoinduction e σ hσ Q hQ B α c S T W₀ C₀ ε₀ (g.comp i)
      he hProjection hGrade hUpper hα hS hT (hg.comp hinj) _ _ hc₀
    · intro x
      rw [← him]
      exact ⟨x, rfl⟩
    · intro X x
      exact (congrArg g (hi.2 X x)).trans (hgLie X (i x))
  · obtain ⟨z, hz, hl⟩ := realSegmentExtremalLowering (m := m) B E e σ hσ Q hQ α c S T
      pad b b' t u a' he hProjection hGrade hUpper hα hS hT hr hs hu hut hb ha' hbudget
      hbase h₀ hP hU hV
    refine ⟨z, hz, ?_⟩
    intro D f hf _ x
    have hx := hl D (g.comp f) (fun X y => by
      simp only [LinearMap.comp_apply, hf X y, hgLie]) (fun _ => Submodule.mem_top) x
    rw [← him] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hg hy⟩

#check RealSegmentTranslationProjectionStatement

end Langlands.NormalizedIntertwining.Archimedean
