import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningReductionStatement
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeLie

/-!
# Proof of the reduction of the open-chamber opposite intertwiner

The conjugation modulus on the opposite radical, the Harish-Chandra majorant and the
nonvanishing of one scalar integral give the opposite intertwiner with its scalar formula
(`temperedOppositeIntertwining_of_inputs`). Admissibility of the opposite induction comes
from `ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible`, so the hypothesis
`InductionBasicStatement` of `TemperedOppositeIntertwiningReductionStatement R` is not used
(`temperedOppositeIntertwiningReduction`).
-/

noncomputable section

set_option autoImplicit false

open private normalizedInductionEmbed_injective from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

namespace Langlands.RealReductive

open MeasureTheory TemperedOpposite
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The open-chamber opposite intertwiner from its analytic inputs**: the conjugation
modulus on the opposite radical, the Harish-Chandra majorant and the nonvanishing of one scalar
integral imply `TemperedOppositeIntertwiningStatement R`. -/
theorem temperedOppositeIntertwining_of_inputs (R : RealReductiveGroup 𝔸 G)
    (hA : OppositeRadicalConjugationStatement R) (hB : OppositeRadicalXiMajorantStatement R)
    (hC : TemperedOppositeNonvanishingStatement.{u, v, w} R) :
    TemperedOppositeIntertwiningStatement.{u, v, w} R := by
  intro hR P σ ν hL
  obtain ⟨hσ, hν0⟩ := hL
  have hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H →
      0 < realPart P ν H :=
    fun α hα H hH => hν0 α hα H hH
  intro P' V V' X X' N μ hμ
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  obtain ⟨represent, hE, hK, hD⟩ := normalizedInductionSmoothComparison.{u, v, w} 𝔸 G R P σ ν
  obtain ⟨represent', hE', -, hD'⟩ :=
    normalizedInductionSmoothComparison.{u, v, w} 𝔸 G R P.opposite σ ν
  refine ⟨oppositeMap represent μ hA hR hσ hB hν hK,
    ⟨fun k x => oppositeMap_kAction represent μ hA hR hσ hB hν hK k x,
      fun Z x => oppositeMap_lieAction represent μ hA hR hσ hB hν hK represent' hE' hD hD'
        Z x⟩, ?_, ?_⟩
  · intro hj
    obtain ⟨F, z, hF, hz, hne⟩ := hC hR P σ ν ⟨hσ, hν0⟩ μ hμ
    let x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet := ⟨_, hF⟩
    have hFx : represent x = F := normalizedInductionEmbed_injective P σ ν (hE x)
    have h1 := inner_represent_oppositeMap represent μ hA hR hσ hB hν hK represent' hE' x 1
      ((mem_leviFinite_iff P σ z).2 hz)
    have hjx : oppositeMap represent μ hA hR hσ hB hν hK x = 0 := by
      rw [hj]
      rfl
    rw [hjx, map_zero, hFx] at h1
    simp only [one_mul] at h1
    exact hne (h1.symm.trans (by simp))
  · intro x
    refine ⟨represent x, represent' (oppositeMap represent μ hA hR hσ hB hν hK x), hE x,
      hE' _, fun g z hz => ?_⟩
    have hz' : z ∈ leviFinite P σ := (mem_leviFinite_iff P σ z).2 hz
    exact ⟨integrable_inner_apply_mul represent hR hσ hB hν hK (mem_orbitSpan_self x) hz' μ g,
      inner_represent_oppositeMap represent μ hA hR hσ hB hν hK represent' hE' x g hz'⟩

/-- **The reduction of the open-chamber opposite intertwiner.** -/
theorem temperedOppositeIntertwiningReduction (R : RealReductiveGroup 𝔸 G) :
    TemperedOppositeIntertwiningReductionStatement.{u, v, w} R :=
  fun _ hA hB hC => temperedOppositeIntertwining_of_inputs R hA hB hC

end Langlands.RealReductive
