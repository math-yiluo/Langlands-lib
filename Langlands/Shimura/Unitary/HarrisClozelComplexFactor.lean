import Langlands.Shimura.Unitary.HarrisClozelComplexOrientation
import Langlands.Automorphic.CuspidalHilbertPlaceRealization
import Langlands.Automorphic.PlaceComponentExistence

/-! # Complex factors in the cuspidal Hilbert realization -/

noncomputable section

open Langlands.Global.RankinSelbergGlobal
open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open Langlands.Global.CMConjugation Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Automorphic.OperatorDeterminantSlice Langlands.Automorphic.HilbertCoefficientComparison
open scoped Classical NumberField Matrix.Norms.Operator TensorProduct

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

/-- The infinite adelic general linear group coordinate for an oriented complex place. -/
def complexPlaceCoordinate (v : CP) (c : Bool) : ComplexGroup n →*
    Matrix.GeneralLinearGroup (Fin n) (InfiniteAdeleRing F) :=
  (archimedeanGLCoordinates F n).symm.toMonoidHom.comp ((complexPlaceGL F n v).comp
    ((complexMatrixChart n).toMonoidHom.comp (if c then (complexConjugation n).toMonoidHom else
      MonoidHom.id _)))

local notation "CM" => Matrix (Fin n) (Fin n) ℂ
local notation "CK" => Matrix.unitaryGroup (Fin n) ℂ
private abbrev matrixManifold (A : Type) [NormedRing A] [CompleteSpace A] :
    ChartedSpace A Aˣ := inferInstance

private theorem factor_of_closure {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup V] [Module ℂ V]
    {π : CMˣ →* (H →L[ℂ] H)} {j : V →ₗ[ℂ] H} {κ : Representation ℂ CK V}
    {d : (ℂ ⊗[ℝ] CM) →ₗ⁅ℂ⁆ Module.End ℂ V} {W : Submodule ℂ V}
    (hc : @HasPlaceHilbertRealization CM _ _ _ _ _ (matrixManifold CM) _ _ _ _ _ _ _ _ _ π j
      (Unitary.toUnits : CK →* CMˣ) κ d W) :
    ∃ P : ComplexGroupRepresentation n,
      (∃ T : (complexFinite n P.action).toSubmodule →ₗ[ℂ] V, Function.Injective T ∧
        ∀ X x, T (gkLie P X x) = d X (T x)) ∧
      ∃ f : P.Space →ₗᵢ[ℂ] H, ∀ g x, f (P.action g x) = π (complexMatrixChart n g) (f x) := by
  obtain ⟨hp, hW, h⟩ := hc
  unfold IsPlaceHilbertRealization at h
  let P := complexRealization h
  let e := complexRealizationEquiv h
  have ht : ∀ X x, (W.subtype.comp e.symm.toLinearMap) (gkLie P X x) =
      d X (W.subtype.comp e.symm.toLinearMap x) := by
    intro X x
    obtain ⟨w, rfl⟩ := e.surjective x
    change W.subtype (e.symm (gkLie (complexRealization h) X (complexRealizationEquiv h w))) =
      d X (W.subtype (e.symm (e w)))
    rw [← complexRealizationEquiv_lie, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  let f : P.Space →ₗᵢ[ℂ] H :=
    (LinearMap.range (j.comp W.subtype)).topologicalClosure.subtypeₗᵢ
  exact ⟨P, ⟨_, W.subtype_injective.comp e.symm.injective, ht⟩, f, fun _ _ => rfl⟩

variable [IsTotallyComplex F] [IsCMField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

private theorem complexFactor_of_support (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : S.realization.HasInfinitesimalCharacter ψ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : AdelicGL F (r + 1) →* (H →L[ℂ] H)) (j : S.realization.Space →ₗ[ℂ] H)
    (v : CP) (c : Bool) (W : Submodule ℂ S.realization.Space)
    (hc : @HasPlaceHilbertRealization (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) _ _ _ _ _
      (matrixManifold _) _ _ _ _ _ _ _ _ _ (placeAction π (complexPlaceGL F (r + 1) v)) j
      (Unitary.toUnits : Matrix.unitaryGroup (Fin (r + 1)) ℂ →* (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)ˣ)
      (S.realization.complexPlaceCompactRepresentation v) (S.realization.complexPlaceLieAction v) W) :
    ∃ P : ComplexGroupRepresentation (r + 1),
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight (complexCoefficientAt wt v c)) ∧
      ∃ f : P.Space →ₗᵢ[ℂ] H, ∀ g x, f (P.action g x) =
        π
          (AdelicGL.ofInfinite F (r + 1) (complexPlaceCoordinate v c g)) (f x) := by
  obtain ⟨P, ⟨T, hi, ht⟩, f, hf⟩ := factor_of_closure hc
  have hchar := orientedComplexRep_character S hs ha hψ hS v P T hi ht c
  refine ⟨orientedComplexRep P c, hchar, f.comp (orientedComplexEquiv P c).toLinearIsometry, ?_⟩
  intro g x
  change f (orientedComplexEquiv P c ((orientedComplexRep P c).action g x)) = _
  rw [orientedComplexEquiv_action, hf]
  cases c <;> rfl

set_option maxHeartbeats 20000 in
/-- A local Hilbert representation of the matching infinitesimal character occurs in the
adelic completion on restriction to either coordinate at a complex place. -/
theorem exists_complexFactor (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : S.realization.HasInfinitesimalCharacter ψ)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b) (v : CP) (c : Bool) :
    ∃ P : ComplexGroupRepresentation (r + 1),
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight (complexCoefficientAt wt v c)) ∧
      ∃ f : P.Space →ₗᵢ[ℂ] b.finiteForm.HilbertCompletion, ∀ g x, f (P.action g x) =
        (adelicCompletion S χ hχ hSχ b hb).action
          (AdelicGL.ofInfinite F (r + 1) (complexPlaceCoordinate v c g)) (f x) := by
  refine (S.exists_complexPlaceComponent v).elim fun W hw => ?_
  exact complexFactor_of_support S hs ha hψ hS (adelicCompletion S χ hχ hSχ b hb).action
    b.finiteForm.toHilbert v c W
    ((OperatorRealization.cuspidalHilbertPlaceRealization F r S χ hχ hSχ b hb).2 v W hw.1 hw.2)

end Langlands.Shimura.HarrisClozel
