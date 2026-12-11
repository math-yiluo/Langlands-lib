import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement
import Langlands.Representation.RealReductive.LanglandsDecompositionStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalParabolicCoinvariantStatement
import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalZeroLeviQuotient
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKInfinitesimalCharacter
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedRealizationFromMinimalExponentsStatement
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceProof

/-! # Extremal parabolic coinvariant maps from the minimal exponent criterion -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Archimedean

open private oppositePair from Langlands.Representation.RealReductive.LanglandsClassification

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem opposite_opposite (P : ParabolicPair R) : P.opposite.opposite = P := by
  cases P
  simp [ParabolicPair.opposite, oppositePair]

/-- The finite-dimensional ordinary minimal quotient, central-character
admissibility, and a tempered realization of the extremal zero Levi quotient
give the covariant ordinary coinvariant map for exhaustion. -/
def ExtremalParabolicCoinvariantFromExponentsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  LanglandsDecompositionStatement.{u, v} →
  CasselmanNilradicalQuotientStatement.{u, v, max v w} →
  CentralCharacterAdmissibilityStatement.{u, v, max v w} →
  (∀ P : ParabolicPair R,
    TemperedRealizationFromMinimalExponentsStatement.{u, v, w, max v w} P.zeroLevi) →
  ExtremalParabolicCoinvariantStatement.{u, v, w} R

theorem extremalParabolicCoinvariantFromExponents :
    ExtremalParabolicCoinvariantFromExponentsStatement.{u, v, w} R := by
  intro hDecomposition hCasselman hAdmissible hTempered hInner X hX hAdmX
  obtain ⟨P₀, hMin⟩ := minimalParabolicPairExistence 𝔸 G R
  obtain ⟨hFinite, hProper⟩ := hCasselman 𝔸 G R hInner P₀ hMin X hAdmX
    (X.isFinitelyGenerated_of_isIrreducible hX) hX.1
  obtain ⟨H, hH, ν, Y, S, hTrace, hY, hSurj, hIntertwiner, hSplit, hExponents⟩ :=
    X.extremalZeroLeviQuotient hX P₀ hMin hFinite hProper
  let Q := P₀.chamberPointParabolic hMin H
  let hFace := P₀.chamberPointStandardFace hMin hH
  let L := P₀.zeroLeviMinimalPair Q hMin hFace.splitPart_le
  have hInnerQ := Q.zeroLevi_isInnerType (hDecomposition 𝔸 G R Q hInner).2.2.1
  have hAdmY :=
    Y.isAdmissible_of_isIrreducible_of_centralCharacterAdmissibility hAdmissible hInnerQ hY
  obtain ⟨σ, hσ, ⟨e, he⟩, hTemp⟩ := hTempered Q hInnerQ Y hY hAdmY L
    (P₀.zeroLeviMinimalPair_isMinimal Q hMin hFace.splitPart_le) hExponents
  have hCone : ν ∈ Q.opposite.positiveConeTranslate 0 := by
    intro α hα A hA
    have hPos := hα.2
    change 0 < α (-Q.regularElement) at hPos
    have hDual := hA Q.regularElement
    change traceForm (A : 𝔸) (H : 𝔸) = α Q.regularElement at hDual
    change 0 < (ν A).re
    rw [hTrace A, traceForm_comm (H : 𝔸) (A : 𝔸), hDual]
    rw [← α.map_neg Q.regularElement]
    exact hPos
  let A := e.toLinearMap.comp S
  have hA : A ≠ 0 := by
    obtain ⟨y, hy⟩ := @exists_ne Y.Space hY.1 0
    obtain ⟨q, rfl⟩ := hSurj y
    intro hZero
    apply hy (e.injective ?_)
    change A q = e 0
    rw [hZero, LinearMap.zero_apply, map_zero]
  have hMap : Q.HasParabolicCoinvariantMap σ ν X := by
    refine ⟨A, hA, ?_, ?_, ?_⟩
    · intro k q
      exact (congrArg e (hIntertwiner.1 k q)).trans (he.1 k (S q))
    · intro Z q
      let Zc := (1 : ℂ) ⊗ₜ[ℝ] Z
      exact (congrArg e (hIntertwiner.2 Zc q)).trans (he.2 Zc (S q))
    · intro B q
      exact (congrArg e (hSplit B q)).trans (e.map_smul _ _)
  refine ⟨Q.opposite, σ, ν, ⟨⟨hσ, hTemp⟩, hCone⟩, ?_⟩
  convert hMap using 1
  apply Iff.of_eq
  congr 1
  exact opposite_opposite Q

end Langlands.RealReductive
