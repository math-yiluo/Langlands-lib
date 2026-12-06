import Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionFromTranslates
import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionStatement
import Langlands.Global.AdelicCanonicalL2Smoothing

/-! # Closed spans of compact-profile packets -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Global.AdelicGroupPoints RestrictionSplitCentre

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) _

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

section Span

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ) {k : ℕ}
  (d : Fin (k + 1) → ℕ) (hd : ∑ j, (d j + 1) = r + 1)

local notation "G" => groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)
local notation "A" => AdelicGroupPoints F G
local notation "act" => canonicalL2RightAction F G centralSplitTorusCharacter
  (isConnectedReductive_generalLinear F (Fin (r + 1)))

/-- The \(L^2\) classes of compact-profile packets of a fixed block shape
from data with trivial positive split-centre action on each block. -/
def cuspidalDatumShapePacketClasses : Set V :=
  { y | ∃ (S : ∀ j, CuspidalOperatorRealization F (d j)),
      (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) ∧
      ∃ (φ : AdelicGL F (r + 1) → ℂ) (h₀ : (Fin (k + 1) → ℝ) → ℂ)
        (f : ContinuousRationalFunctions F (r + 1)),
        IsCuspidalDatumSection d hd S φ ∧ ContDiff ℝ (⊤ : ℕ∞) h₀ ∧ HasCompactSupport h₀ ∧
        (∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f g = cuspidalDatumPacket d hd φ h₀ g) ∧
        IsCanonicalGeneralLinearFormClass F r y f }

/-- The closed span of those packet classes in canonical \(L^2\). -/
def cuspidalDatumShapePacketSpan : Submodule ℂ V :=
  (Submodule.span ℂ (cuspidalDatumShapePacketClasses F r d hd)).topologicalClosure

theorem cuspidalDatumPacketSpace_le_shapePacketSpan
    (S : ∀ j, CuspidalOperatorRealization F (d j))
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) :
    cuspidalDatumPacketSpace F r d hd S ≤ cuspidalDatumShapePacketSpan F r d hd := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S, hS, hx⟩)
  · exact Submodule.isClosed_topologicalClosure _

/-- Invariance of the closed span under translation can be tested on the
individual packet classes, with the translations interpreted on canonical \(L^2\). -/
def GeneralLinearCuspidalDatumPacketTranslationStatement : Prop :=
  ∀ a : A, ∀ u ∈ cuspidalDatumShapePacketClasses F r d hd,
    act a u ∈ cuspidalDatumShapePacketSpan F r d hd

private theorem shapePacketSpan_isInvariant
    (h : GeneralLinearCuspidalDatumPacketTranslationStatement F r d hd) (a : A) :
    ∀ x ∈ cuspidalDatumShapePacketSpan F r d hd, act a x ∈ cuspidalDatumShapePacketSpan F r d hd := by
  let W := cuspidalDatumShapePacketSpan F r d hd
  have hClosed : IsClosed (W : Set V) := Submodule.isClosed_topologicalClosure _
  let act' := canonicalL2BoundedRightAction (isConnectedReductive_generalLinear F (Fin (r + 1))) a
  have hSub : Submodule.span ℂ (cuspidalDatumShapePacketClasses F r d hd) ≤ W.comap act'.toLinearMap :=
    Submodule.span_le.mpr (h a)
  exact Submodule.topologicalClosure_minimal _ hSub (hClosed.preimage act'.continuous)

end Span

/-- The unfolded pairing hypothesis detects the block period once right translation
preserves the closed span of the packets of the given shape. -/
theorem generalLinearCuspidalDatumUnfoldedDetection_of_packetTranslation
    (hTranslation : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
      (r k : ℕ) (d : Fin (k + 1) → ℕ) (hd : ∑ j, (d j + 1) = r + 1),
      GeneralLinearCuspidalDatumPacketTranslationStatement F r d hd) :
    GeneralLinearCuspidalDatumUnfoldedDetectionStatement := by
  intro F _ _ _ r y k d hd hRef P hP hTest
  cases k with
  | zero => simp at hd
  | succ k =>
    let G := groupScheme (Fin (r + 1)) (CommRingCat.of F)
    let hG := isConnectedReductive_generalLinear F (Fin (r + 1))
    let W := cuspidalDatumShapePacketSpan F r d hd
    let E := canonicalL2Equiv F G
    let act := canonicalL2RightAction F G centralSplitTorusCharacter hG
    have hOrth : y ∈ Wᗮ := by
      change y ∈ (Submodule.span ℂ (cuspidalDatumShapePacketClasses F r d hd)).topologicalClosureᗮ
      rw [Submodule.orthogonal_closure]
      have hLe : Submodule.span ℂ (cuspidalDatumShapePacketClasses F r d hd) ≤
          LinearMap.ker (innerSL ℂ y).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro u ⟨S, hS, φ, h₀, f, hφ, hSmooth, hCompact, hPacket, hu⟩
        obtain ⟨g, v, b, _, hg, hv, hUnfold⟩ :=
          generalLinearCuspidalDatumPacketUnfolding F r (k + 1) d hd S hS φ h₀ hφ hSmooth hCompact
        have hfg : f = g := by
          apply ContinuousRationalFunctions.toContinuousMap_injective F (r + 1)
          apply ContinuousMap.ext
          exact fun x => (hPacket x).trans (hg x).symm
        subst g
        have huv : u = v := E.symm.injective
          (GroupSchemeFunctions.IsGeneralLinearFormClass.unique hu hv)
        subst u
        change inner ℂ y v = 0
        have hzero := (hUnfold P hP y).2
        rw [(hTest S hS φ h₀ hφ hSmooth hCompact).2, mul_zero] at hzero
        rw [← inner_conj_symm, hzero, map_zero]
      exact (Submodule.mem_orthogonal' _ _).mpr fun x hx => hLe hx
    apply generalLinearCuspidalDatumDetectionFromTranslates F r d hd y hRef _ P hP
    intro a S hS
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    have huW : u ∈ W := cuspidalDatumPacketSpace_le_shapePacketSpan F r d hd S hS hu
    have hInv : act a⁻¹ u ∈ W :=
      shapePacketSpan_isInvariant F r d hd (hTranslation F r k d hd) a⁻¹ u huW
    change inner ℂ u (act a y) = 0
    have hu' : act a (act a⁻¹ u) = u := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← hu']
    exact (inner_canonicalL2RightAction hG a (act a⁻¹ u) y).trans
      (Submodule.inner_right_of_mem_orthogonal hInv hOrth)

end Langlands.Automorphic.DiscreteHeckeIsolation
