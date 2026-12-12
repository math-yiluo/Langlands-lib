import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeValues

/-!
# The image vector of the opposite intertwiner

For a Harish-Chandra vector `x` of normalized induction from open-chamber Langlands data, the
compact values `f_x` are continuous and covariant for `K ∩ M`, so they define a vector
`oppositeVector x` of the normalized induction from the opposite parabolic pair (the compact
picture). The map `x ↦ oppositeVector x` is linear and `K`-equivariant, its values are
`K`-finite, and, the opposite induction being admissible, they are Harish-Chandra vectors.
A smooth vector of the opposite induction whose class is `oppositeVector x` restricts to `f_x`
on `K`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}
  (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))

/-- The compact values as a continuous function on `K`. -/
def oppositeValueCM (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    C(R.maximalCompact, σ.Space) :=
  ⟨oppositeValue represent μ x, continuous_oppositeValue represent μ x⟩

open Classical in
/-- The vector of the opposite induction with compact values `f_x`. -/
def oppositeVector (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    P.opposite.normalizedInductionSpace σ ν :=
  if h : P.opposite.IsCompactCovariant σ (oppositeValueCM represent μ x) then
    P.opposite.compactPictureVector ν h else 0

theorem oppositeVector_eq (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (h : P.opposite.IsCompactCovariant σ (oppositeValueCM represent μ x)) :
    oppositeVector represent μ x = P.opposite.compactPictureVector ν h := by
  unfold oppositeVector
  split_ifs
  rfl

variable [BorelSpace (P.coverNbar (MonoidHom.id G))] [μ.IsHaarMeasure]

section Hyp

variable (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
  (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
  (hB : OppositeRadicalXiMajorantStatement R)
  (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
  (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
include hA hR hσ hB hν hK

theorem isCompactCovariant_oppositeValue
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    P.opposite.IsCompactCovariant σ (oppositeValueCM represent μ x) := by
  intro k m hk hm
  have hc : (⟨m, hm⟩ : P.zeroLeviSubgroup) ∈ P.zeroLevi.maximalCompact := by
    rw [P.zeroLevi_maximalCompact]
    exact hk
  exact oppositeValue_mul represent μ hA hR hσ hB hν hK x k ⟨⟨m, hm⟩, hc⟩

theorem coe_oppositeVector (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    (oppositeVector represent μ x : Lp σ.Space 2 R.maximalCompactHaar) =
      ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (oppositeValueCM represent μ x) := by
  rw [oppositeVector_eq represent μ x (isCompactCovariant_oppositeValue represent μ hA hR hσ hB hν hK x)]
  rfl

theorem oppositeVector_add (x x' : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    oppositeVector represent μ (x + x') =
      oppositeVector represent μ x + oppositeVector represent μ x' := by
  apply Subtype.ext
  rw [Submodule.coe_add, coe_oppositeVector represent μ hA hR hσ hB hν hK,
    coe_oppositeVector represent μ hA hR hσ hB hν hK,
    coe_oppositeVector represent μ hA hR hσ hB hν hK, ← map_add]
  congr 1
  ext k
  exact oppositeValue_add represent μ hA hR hσ hB hν hK x x' k

theorem oppositeVector_smul (t : ℂ)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    oppositeVector represent μ (t • x) = t • oppositeVector represent μ x := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_oppositeVector represent μ hA hR hσ hB hν hK,
    coe_oppositeVector represent μ hA hR hσ hB hν hK, ← map_smul]
  congr 1
  ext k
  exact oppositeValue_smul represent μ hA hR hσ hB hν hK t x k

/-- The linear map `x ↦ oppositeVector x`, into the space of the opposite induction. -/
def oppositeVectorLinear :
    harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
      (P.opposite.normalizedInduction σ ν).toFrechet.Space where
  toFun x := oppositeVector represent μ x
  map_add' x x' := by
    rw [oppositeVector_add represent μ hA hR hσ hB hν hK]
    rfl
  map_smul' t x := by
    rw [oppositeVector_smul represent μ hA hR hσ hB hν hK]
    rfl

/-- `K`-equivariance of `x ↦ oppositeVector x`. -/
theorem action_oppositeVector (k : R.maximalCompact)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    (P.opposite.normalizedInduction σ ν).action (k : G) (oppositeVector represent μ x) =
      oppositeVector represent μ (harishChandraKAction R _ k x) := by
  rw [oppositeVector_eq represent μ x (isCompactCovariant_oppositeValue represent μ hA hR hσ hB hν hK x),
    oppositeVector_eq represent μ _
      (isCompactCovariant_oppositeValue represent μ hA hR hσ hB hν hK _)]
  change P.opposite.normalizedInductionRep σ ν (k : G) _ = _
  refine (ParabolicPair.normalizedInductionRep_compactPictureVector (P := P.opposite)
    (σ := σ) (ν := ν) (k : G) _).trans ?_
  apply ParabolicPair.compactPictureVector_congr
  ext k'
  refine (ParabolicPair.compactTranslate_apply_compact (P := P.opposite) (σ := σ) (ν := ν)
    k _ k').trans ?_
  exact (oppositeValue_kAction represent μ hA hR hσ hB hν hK k x k').symm

/-- The vectors `oppositeVector x` are `K`-finite. -/
theorem oppositeVector_mem_kFiniteVectors
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    (oppositeVector represent μ x : (P.opposite.normalizedInduction σ ν).toFrechet.Space) ∈
      Langlands.Archimedean.kFiniteVectors
        (P.opposite.normalizedInduction σ ν).toFrechet.linearRepresentation R.maximalCompact := by
  show FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      (P.opposite.normalizedInduction σ ν).toFrechet.linearRepresentation (k : G)
        (oppositeVector represent μ x : (P.opposite.normalizedInduction σ ν).toFrechet.Space)))
  let L := oppositeVectorLinear represent μ hA hR hσ hB hν hK
  have hle : Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      (P.opposite.normalizedInduction σ ν).toFrechet.linearRepresentation (k : G)
        (oppositeVector represent μ x : (P.opposite.normalizedInduction σ ν).toFrechet.Space)) ≤
      (orbitSpan x).map L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨harishChandraKAction R _ k x, action_mem_orbitSpan (mem_orbitSpan_self x) k,
      (action_oppositeVector represent μ hA hR hσ hB hν hK k x).symm⟩
  have : FiniteDimensional ℂ ((orbitSpan x).map L) := inferInstance
  exact Submodule.finiteDimensional_of_le (S₂ := (orbitSpan x).map L) hle

/-- The vectors `oppositeVector x` are Harish-Chandra vectors. -/
theorem oppositeVector_mem_harishChandraSpace
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    (oppositeVector represent μ x : (P.opposite.normalizedInduction σ ν).toFrechet.Space) ∈
      harishChandraSpace R (P.opposite.normalizedInduction σ ν).toFrechet := by
  rw [harishChandraSpace_eq_kFiniteVectors R _
    ((HilbertRepresentation.isAdmissibleLC_iff _ R.maximalCompact).mpr
      (ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible (P := P.opposite) σ ν
        (isUnitary_of_tempered hσ) hσ.1))]
  exact oppositeVector_mem_kFiniteVectors represent μ hA hR hσ hB hν hK x

/-- A smooth vector of the opposite induction with class `oppositeVector x` restricts to
`f_x` on `K`. -/
theorem apply_compact_of_embed_eq
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    {F' : P.opposite.normalizedInductionSmooth σ ν}
    (h : P.opposite.normalizedInductionEmbed σ ν F' = oppositeVector represent μ x)
    (k : R.maximalCompact) :
    F'.1 k = oppositeValue represent μ x k := by
  have hL := congrArg Subtype.val h
  rw [coe_oppositeVector represent μ hA hR hσ hB hν hK] at hL
  have hC : P.opposite.normalizedInductionCompactRestriction σ ν F' =
      oppositeValueCM represent μ x :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar hL
  exact congrArg (fun f : C(R.maximalCompact, σ.Space) => f k) hC

end Hyp

end Langlands.RealReductive.TemperedOpposite
