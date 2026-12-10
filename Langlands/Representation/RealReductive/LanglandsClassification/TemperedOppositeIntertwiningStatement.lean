import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.CompactGroupAverage
import Langlands.Representation.RealReductive.LanglandsClassification
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-!
# Open-chamber opposite intertwining

The opposite intertwiner on the Harish-Chandra modules of normalized induction
from irreducible tempered data, as in Borel–Wallach IV.4.2–4.4.
-/

noncomputable section

open private oppositePair from Langlands.Representation.RealReductive.LanglandsClassification

namespace Langlands.RealReductive

open MeasureTheory
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Reverse the regular element to exchange the two nilradicals. -/
def ParabolicPair.opposite (P : ParabolicPair R) : ParabolicPair R :=
  oppositePair P

/-- For each Haar measure on the opposite radical, the open-chamber
intertwiner is nonzero and is given by absolutely convergent scalar
integrals against compact-finite inducing vectors. -/
def TemperedOppositeIntertwiningStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let P' := P.opposite
    let V := (P.normalizedInduction σ ν).toFrechet
    let V' := (P'.normalizedInduction σ ν).toFrechet
    let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
      (isHarishChandraModuleOf_harishChandra R V)
    let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V')
      (isHarishChandraModuleOf_harishChandra R V')
    let N := P.coverNbar (MonoidHom.id G)
    letI : MeasurableSpace N := borel N
    ∀ (μ : Measure N), μ.IsHaarMeasure →
      ∃ j : X.Space →ₗ[ℂ] X'.Space, X.IsIntertwiner X' j ∧ j ≠ 0 ∧
        ∀ x : X.Space,
          ∃ (F : P.normalizedInductionSmooth σ ν) (F' : P'.normalizedInductionSmooth σ ν),
            P.normalizedInductionEmbed σ ν F = x.val ∧
            P'.normalizedInductionEmbed σ ν F' = (j x).val ∧
            ∀ (g : G) (z : σ.Space),
              Langlands.Analysis.IsOrbitFinite (σ.action.comp P.zeroLevi.maximalCompact.subtype) z →
              Integrable (fun n : N => ⟪z, F.val (g * (n : G))⟫_ℂ) μ ∧
              ⟪z, F'.val g⟫_ℂ = ∫ n : N, ⟪z, F.val (g * (n : G))⟫_ℂ ∂μ

end Langlands.RealReductive
