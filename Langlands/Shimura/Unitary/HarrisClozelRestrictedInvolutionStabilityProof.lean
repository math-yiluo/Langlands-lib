import Langlands.Shimura.Unitary.HarrisClozelRestrictedInvolutionStabilityStatement
import Langlands.Shimura.Unitary.DivisionAllPlacesUniquenessProof
import Langlands.Shimura.Unitary.HarrisClozelFiniteConstituents
import Langlands.Shimura.Unitary.HarrisClozelInfiniteConstituents
import Langlands.Shimura.Unitary.CuspidalConjugateTransposeHilbert
import Langlands.Automorphic.CuspidalBandIrreducibilityProof

/-! # Involution stability for the Harris transfer with matching at every place -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Infinite

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E] [IsCMField E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E] [CompactSpace (AdeleQuotient E)]
  [Ring A] [Algebra E A] [Algebra E₀ A] [IsScalarTower E₀ E A] [FiniteDimensional E A]
  [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

private local instance {n : ℕ} : AddCommGroup (RationalInvariantFunctions E n) := Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (ContinuousRationalFunctions E n) := Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions E n) := Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (AutomorphicForms E n) := Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (StableAutomorphicFunctions E n) := Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization E n) : AddCommGroup S.Space := Submodule.addCommGroup _

local notation "Gd" => divisionGroup (E := E) (A := A)

private theorem commonInfiniteConstituent_of_band {r : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A (r + 1))
    (S : CuspidalOperatorRealization E r) (hS : S.isoClass.IsConjugateSelfDual)
    (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : OperatorDeterminantSlice.ComputesBandInnerProduct S.realization b)
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [PseudoMetricSpace V]
    [AddCommGroup V'] [Module ℂ V'] [PseudoMetricSpace V']
    {τ : Representation ℂ (AdelicGroupPoints E Gd) V}
    {τ' : Representation ℂ (AdelicGroupPoints E Gd) V'}
    (U : Representation.Equiv (τ.comp (divisionAdelicInvolution D).toMonoidHom) τ')
    (hU : Isometry U)
    (hinf : IsInfiniteTransfer (A := A)
      (OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb).action τ) :
    CommonIsometricConstituent (τ'.comp (AdelicGroupPoints.ofInfinite E Gd).toMonoidHom)
      (τ.comp (AdelicGroupPoints.ofInfinite E Gd).toMonoidHom) := by
  let H := b.finiteForm.HilbertCompletion
  let π : AdelicGL E (r + 1) →* (H →L[ℂ] H) :=
    (OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb).action
  have hn : ∀ (g : AdelicGL E (r + 1)) (x : H), ‖π g x‖ = ‖x‖ :=
    OperatorDeterminantSlice.adelicCompletion_norm S χ hχ hSχ b hb
  have hirr : Langlands.Analysis.IsIrreducibleSubrepresentation
      (Langlands.Archimedean.linearRepresentation π) ⊤ :=
    OperatorDeterminantSlice.cuspidalBandIrreducibility E r S χ hχ hSχ b hb
  obtain ⟨L, hL⟩ := exists_isometric_infiniteConjugateTranspose S χ hχ hSχ b hb hS
  obtain ⟨K, h₁, h₂, h₃, σ, hσ, f, f', hf, hf'⟩ :=
    commonInfiniteConstituent_of_involution_equiv D π hn hirr L hL U hU hinf
  exact ⟨K, h₁, h₂, h₃, σ, hσ, f', f, hf', hf⟩

end Infinite

section Pullback

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E A] [Algebra E₀ A] [IsScalarTower E₀ E A] [FiniteDimensional E A]
  [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

local notation "G" => divisionGroup (E := E) (A := A)

private theorem isInvolutionStable_of_allPlacesUniqueness
    (hUnique : DivisionAllPlacesUniquenessStatement) {r : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A (r + 1)) (hDiv : D.IsDivision)
    (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive G)
    (T : Subrepresentation (canonicalL2RightAction E G hCST hG)) (hT : IsClosedIrreducible T)
    (hFinite : ∀ T' : Subrepresentation (canonicalL2RightAction E G hCST hG),
      Representation.Equiv (T.toRepresentation.comp (divisionAdelicInvolution D).toMonoidHom)
        T'.toRepresentation →
      ∀ p : Langlands.Global.FinitePlace E,
        ∃ (X : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints E G (.inr p)) X),
          IsFiniteConstituent T'.toRepresentation p X τ ∧
          IsFiniteConstituent T.toRepresentation p X τ)
    (hInfinite : ∀ (T' : Subrepresentation (canonicalL2RightAction E G hCST hG))
      (V : Representation.Equiv (T.toRepresentation.comp (divisionAdelicInvolution D).toMonoidHom)
        T'.toRepresentation),
      Isometry V →
      CommonIsometricConstituent (T'.toRepresentation.comp (AdelicGroupPoints.ofInfinite E G).toMonoidHom)
        (T.toRepresentation.comp (AdelicGroupPoints.ofInfinite E G).toMonoidHom)) :
    IsInvolutionStable D T.toRepresentation := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := E) (by
    rw [D.dimension]
    positivity)
  let θ := divisionAdelicInvolutionContinuous D
  have hθ : ∀ x, θ x ∈ canonicalRationalSubgroup E G ↔ x ∈ canonicalRationalSubgroup E G :=
    divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hDiv
  have hper : ∀ x, (⇑θ)^[2] x = x := fun x => divisionAdelicInvolution_involutive D x
  let U := canonicalL2Automorphism θ hθ hCST hG two_ne_zero hper
  have hU : ∀ g f, U (canonicalL2RightAction E G hCST hG (divisionAdelicInvolution D g) f) =
      canonicalL2RightAction E G hCST hG g (U f) :=
    canonicalL2Automorphism_rightAction θ hθ hCST hG two_ne_zero hper
  let T' := Subrepresentation.mapIsometry (divisionAdelicInvolution D) U hU T
  have hT' : IsClosedIrreducible T' := isClosedIrreducible_mapIsometry _ U hU hT
  let V := mapIsometryEquiv (divisionAdelicInvolution D) U hU T
  have hV : Isometry V := isometry_mapIsometryEquiv _ U hU T
  obtain ⟨W, hW⟩ := hUnique E A D.central hDiv hCST hG T' T hT' hT
    (hFinite T' V) (hInfinite T' V hV)
  exact ⟨V.trans W, hW.comp hV⟩

end Pullback

private theorem restrictedInvolutionStability_of_allPlacesUniqueness
    (hUnique : DivisionAllPlacesUniquenessStatement) :
    HarrisClozelRestrictedInvolutionStabilityStatement := by
  intro E₀ E A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D S P v χ hχ hSχ b hb
  dsimp only
  intro hCST hG _ _ hDiv _ _ _ hP _ _ _ _ hS T hT hfin hinf
  let : FiniteDimensional E A := D.finite
  exact isInvolutionStable_of_allPlacesUniqueness hUnique D hDiv hCST hG T hT
    (fun _ V => commonFiniteConstituent_of_involution_equiv D S P hS hP V v hfin)
    (fun _ V hV => commonInfiniteConstituent_of_band D S hS χ hχ hSχ b hb V hV hinf)

/-- Clozel's involution preserves each Harris transfer with matching at all places. -/
theorem harrisClozelRestrictedInvolutionStability :
    HarrisClozelRestrictedInvolutionStabilityStatement :=
  restrictedInvolutionStability_of_allPlacesUniqueness divisionAllPlacesUniqueness

end Langlands.Shimura.HarrisClozel
