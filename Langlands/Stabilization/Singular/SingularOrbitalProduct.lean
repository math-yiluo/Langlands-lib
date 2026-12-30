import Langlands.TraceFormula.AdelicOrbitalProductScalar

/-! # Exact orbital factorization with noncommutative centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Singular

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

/-- The normalization on a single centralizer box of positive finite volume
fixes the scalar for all product tests. No commutativity condition is imposed. -/
def SingularOrbitalProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    {U : ∀ v, Subgroup (PlaceGroupPoints F G v)} {S T : Finset (Place F)}
    (N : AdelicHaarFactors F G U S), S ⊆ T → ∀ {n : ℕ} (d : Fin n ≃ T)
    (x : AdelicGroupPoints F G),
    (∀ v ∉ T, atPlace F G v x ∈ U v ∧
      IsTwistedCosetCondition (MonoidHom.id _) (atPlace F G v x) (U v : Set _)) →
    let D := finiteSetDecompositionFin F G T d
    let K := (awayUnitSubgroup (T := T) U : Set (awayKernel F G T))
    let J := C[(D.symm x).2]
    let I := fun i => C[atPlace F G (d i) x]
    ∀ (mJ : Measure J) [mJ.IsHaarMeasure] [mJ.IsMulRightInvariant],
    mJ (Subtype.val ⁻¹' K) = 1 →
    ∀ (m : ∀ i, Measure (I i)) [∀ i, (m i).IsHaarMeasure] [∀ i, (m i).IsMulRightInvariant]
      (ν : ∀ i, Measure (LeftQuotient (I i))),
    (∀ i, IsCompatible (I i) (N.localMeasure (d i)) (m i) (ν i)) →
    ∀ (s : ℝ≥0), 0 < s → ∀ (M : Measure C[x]) [M.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure] (Q : Measure (LeftQuotient C[x])),
    IsCompatible C[x] (s • (haar : Measure (AdelicGroupPoints F G))) M Q →
    (∃ B : ∀ i, Set (I i), (∀ i, MeasurableSet (B i)) ∧
      (∏ i, m i (B i)) ≠ 0 ∧ (∏ i, m i (B i)) ≠ ∞ ∧
      M {c | (∀ i, splitCentralizerEval D (fun _ => MonoidHom.id _) (MonoidHom.id _)
            (MonoidHom.id _) (fun _ => rfl) x c i ∈ B i) ∧ (D.symm c.val).2 ∈ K} =
        (↑(s * N.scalar) : ℝ≥0∞) * ∏ i, m i (B i)) →
    ∀ (f : ∀ v, PlaceGroupPoints F G v → ℂ) (φ : AdelicGroupPoints F G → ℂ),
      IsAdelicFactorization F T f U φ →
      orbitalIntegral x Q φ = ∏ i, orbitalIntegral (atPlace F G (d i) x) (ν i) (f (d i))

end Langlands.Stabilization.Singular
