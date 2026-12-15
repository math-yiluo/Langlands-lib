import Langlands.Shimura.Unitary.HarrisClozelComplexConjugation
import Langlands.Shimura.Unitary.HarrisClozelComplexWeights

/-! # Infinitesimal character in either complex coordinate -/

noncomputable section

open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open Langlands.Global.CMConjugation Langlands.Automorphic.CuspidalOperatorRealization
open scoped Classical

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

/-- The action in the chosen complex coordinate (`false`) or its conjugate (`true`). -/
def orientedComplexRep (P : ComplexGroupRepresentation n) : Bool → ComplexGroupRepresentation n
  | false => P
  | true => conjugatedComplexRep P

/-- The coordinate change is the identity on the underlying Hilbert space. -/
def orientedComplexEquiv (P : ComplexGroupRepresentation n) (b : Bool) :
    (orientedComplexRep P b).Space ≃ₗᵢ[ℂ] P.Space := by
  cases b <;> exact LinearIsometryEquiv.refl ℂ P.Space

theorem orientedComplexEquiv_action (P : ComplexGroupRepresentation n) (b : Bool)
    (g : ComplexGroup n) (x : (orientedComplexRep P b).Space) :
    orientedComplexEquiv P b ((orientedComplexRep P b).action g x) =
      P.action (if b then complexConjugation n g else g) (orientedComplexEquiv P b x) := by
  cases b <;> rfl

/-- Exchange the two block characters when pulling back along complex conjugation. -/
theorem conjugatedComplexRep_character (P : ComplexGroupRepresentation n)
    (wt : Bool → Fin n → ℤ) (hP : HasInfinitesimalCharacterOfWeight P.lie wt)
    (a : Fin n → ℤ) (ha : StrictAnti a) (hw : (fun b => wt (!b)) = baseChangeWeight a) :
    HasInfinitesimalCharacterOfWeight (conjugatedComplexRep P).lie (baseChangeWeight a) := by
  obtain ⟨W, _, _, ρ, _, hirr, hhw⟩ := exists_highestWeight_witness a ha
  refine hasInfinitesimalCharacterOfWeight_of_block _ _ (fun b z => ?_) W ρ hirr hhw
  let e : (complexFinite n (conjugatedComplexRep P).action).toSubmodule ≃ₗ[ℂ]
      (complexFinite n P.action).toSubmodule := LinearEquiv.ofEq _ _ (complexFinite_conjugation P)
  have he : ∀ X x, e ((conjugatedComplexRep P).lie X x) = (P.lie.comp (complexFlip n)) X (e x) := by
    intro X x
    change e (e.symm (P.lie (complexFlip n X) (e x))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hb := lift_centralElement_of_hasInfinitesimalCharacterOfWeight P.lie wt hP (!b) z
  have hf : UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (complexFlip n)) (centralElement b z) =
      UniversalEnvelopingAlgebra.lift ℂ P.lie (centralElement (!b) z) := by
    rw [lift_centralElement, lift_centralElement, ← complexFlip_blockHom]
    rfl
  apply LinearMap.ext
  intro x
  apply e.injective
  rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, ← hw]
  refine (envelopingAction_intertwine _ _ e.toLinearMap he (centralElement b z) x).trans ?_
  change UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (complexFlip n)) (centralElement b z) (e x) = _
  rw [hf, hb, LinearMap.smul_apply, Module.End.one_apply]

open MeasureTheory AlgebraInvolution

/-- For any signature the matching regular character supplies an isometric twist
with nonzero twisted trace against a test of the given weight. -/
theorem exists_complexTwist_trace (p : ℕ) (a : Fin n → ℤ) (ha : StrictAnti a)
    (P : ComplexGroupRepresentation n) (hP : HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight a))
    {μ : Measure (ComplexGroup n)} {φ : ComplexGroup n → ℂ}
    (hφ : HasTwistedTracesOfWeight (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p)
      μ (baseChangeWeight a) φ) :
    ∃ U : P.Space ≃ₗᵢ[ℂ] P.Space,
      (∀ g x, U (P.action g x) =
        P.action ((AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).inverseUnits g) (U x)) ∧
      ∃ t : ℂ, t ≠ 0 ∧ HasTrace P.action μ φ U.toContinuousLinearEquiv.toContinuousLinearMap t := by
  obtain ⟨U, hU⟩ := regularUnitary_twist a ha
    (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p)
    (signatureMatrix n p) (signatureMatrix_star n p) (fun _ => rfl) P hP
  refine ⟨U, hU, (hφ P U.toContinuousLinearEquiv.toContinuousLinearMap ?_ ?_).1 hP⟩
  · let _ := P.irreducible.1
    obtain ⟨x, hx⟩ := exists_ne (0 : P.Space)
    intro h
    apply hx
    apply U.injective
    rw [map_zero]
    exact DFunLike.congr_fun h x
  · intro g
    exact ContinuousLinearMap.ext (hU g)

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [CompactSpace (AdeleQuotient F)] {r : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

/-- The infinitesimal character selected by a complex embedding of the CM field. -/
theorem orientedComplexRep_character (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {χ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hχ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) χ)
    (hS : S.realization.HasInfinitesimalCharacter χ) (v : CP) (P : ComplexGroupRepresentation (r + 1))
    (T : (complexFinite (r + 1) P.action).toSubmodule →ₗ[ℂ] S.realization.Space)
    (hi : Function.Injective T)
    (ht : ∀ X x, T (gkLie P X x) = S.realization.complexPlaceLieAction v X (T x)) (b : Bool) :
    HasInfinitesimalCharacterOfWeight (orientedComplexRep P b).lie
      (baseChangeWeight (complexCoefficientAt wt v b)) := by
  have hw : complexPlaceWeight wt v = baseChangeWeight (complexCoefficientAt wt v false) := by
    rw [← complexPlaceWeight_baseChange S hs ha hχ hS v false]
    funext c
    cases c <;> rfl
  have h := complexPlaceWeight_infinitesimalCharacter S.realization hχ hS v P T hi ht _
    (complexCoefficientAt_strictAnti ha v false) hw
  cases b with
  | false => exact h
  | true =>
    rw [← hw] at h
    refine conjugatedComplexRep_character P _ h _ (complexCoefficientAt_strictAnti ha v true) ?_
    rw [← complexPlaceWeight_baseChange S hs ha hχ hS v true]
    funext c
    cases c <;> rfl

end Langlands.Shimura.HarrisClozel
