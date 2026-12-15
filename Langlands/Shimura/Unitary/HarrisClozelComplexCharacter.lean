import Langlands.Automorphic.PlaceEnvelopingAction
import Langlands.Global.ComplexEmbeddingHighestWeight
import Langlands.Representation.RealReductive.ComplexRegularUnitaryUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.Archimedean.ComplexGenericLarge Langlands.Archimedean.ComplexStandardCentralCharacter
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open scoped Classical TensorProduct

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}
local notation "CM" => Matrix (Fin n) (Fin n) ℂ

/-- The ordered pair of highest weights at a complex place, starting with the embedding
used for the complex coordinate of the infinite adelic group. -/
def complexPlaceWeight (wt : EmbeddingIndex F → Fin n → ℤ) (v : CP) : Bool → Fin n → ℤ :=
  fun b => wt (.inr (v, b))

variable [IsTotallyComplex F]

private theorem embeddingCenter_block (v : CP) (k : Fin 2)
    (z : VermaGL.center n) :
    (complexEmbeddingCenterInclusion F n (complexEmbeddingIndex F (v, k)) z).val =
      complexPlaceEnvelopingInclusion F n v (blockEnveloping n k (z : VermaGL.glU n)) := by
  rw [complexEmbeddingCenterInclusion_val, complexEmbeddingEnvelopingInclusion_place,
    AlgHom.comp_apply]
  have h : LieEnvelopingEquiv.map
      (tensorLieEquiv.symm.toLieHom.comp (ProductLieEnveloping.lieSingle k)) =
      blockEnveloping n k := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change LieEnvelopingEquiv.map _ (UniversalEnvelopingAlgebra.ι ℂ X) =
      blockEnveloping n k (UniversalEnvelopingAlgebra.ι ℂ X)
    rw [LieEnvelopingEquiv.map_generator, blockEnveloping_ι, blockLie_apply,
      LieHom.comp_apply, LieEquiv.coe_coe, ProductLieEnveloping.lieSingle_apply]
    apply congrArg (fun Y : Fin 2 → CM => UniversalEnvelopingAlgebra.ι ℂ (tensorLieEquiv.symm Y))
    have hsingle (d₁ d₂ : DecidableEq (Fin 2)) :
        @Pi.single (Fin 2) (fun _ => CM) _ d₁ k X =
          @Pi.single (Fin 2) (fun _ => CM) _ d₂ k X :=
      congrArg (fun d => @Pi.single (Fin 2) (fun _ => CM) _ d k X) (Subsingleton.elim d₁ d₂)
    exact hsingle _ _
  rw [h]

variable (S : OperatorRealization F n)
  {wt : EmbeddingIndex F → Fin n → ℤ} {χ : EnvelopingCenter F n →ₐ[ℂ] ℂ}
  (hχ : IsHighestWeightCharacter F n (fun j i => (wt j i : ℂ)) χ)
  (hS : S.HasInfinitesimalCharacter χ)

attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

include hχ hS

/-- The global infinitesimal character determines the action of each complex-place block. -/
theorem complexPlaceWeight_block (v : CP) (b : Bool) (z : VermaGL.center n) (x : S.Space) :
    UniversalEnvelopingAlgebra.lift ℂ (S.complexPlaceLieAction v)
      (blockEnveloping n (factorIndex b) z.val) x =
      VermaShifted.upperCharacter n (fun i => (complexPlaceWeight wt v b i : ℂ)) z • x := by
  rw [← S.complexPlaceEnvelopingAction_eq_lift, OperatorRealization.complexPlaceEnvelopingAction,
    AlgHom.comp_apply, ← embeddingCenter_block, hS, isHighestWeightCharacter_block F n _ χ hχ]
  cases b <;> rfl

/-- Restrict the global central character along a Lie-equivariant embedding of the finite
vectors. The order of the two weights follows the chosen complex coordinate. -/
theorem complexPlaceWeight_infinitesimalCharacter (v : CP) (P : ComplexGroupRepresentation n)
    (T : (complexFinite n P.action).toSubmodule →ₗ[ℂ] S.Space) (hi : Function.Injective T)
    (ht : ∀ X x, T (gkLie P X x) = S.complexPlaceLieAction v X (T x))
    (a : Fin n → ℤ) (ha : StrictAnti a) (hw : complexPlaceWeight wt v = baseChangeWeight a) :
    HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight a) := by
  obtain ⟨W, _, _, ρ, _, hirr, hhw⟩ := exists_highestWeight_witness a ha
  refine hasInfinitesimalCharacterOfWeight_of_block _ _ (fun b z => ?_) W ρ hirr hhw
  apply LinearMap.ext
  intro x
  apply hi
  rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, ← hw]
  let u := blockEnveloping n (factorIndex b) z.val
  change T (UniversalEnvelopingAlgebra.lift ℂ P.lie (envEquiv u) x) = _
  rw [← lift_comp_lieEquiv]
  exact (envelopingAction_intertwine (gkLie P) (S.complexPlaceLieAction v) T ht u x).trans
    (complexPlaceWeight_block S hχ hS v b z (T x))

end Langlands.Shimura.HarrisClozel
