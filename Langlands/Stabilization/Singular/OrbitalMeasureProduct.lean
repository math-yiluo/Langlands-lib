import Langlands.Stabilization.Singular.PlaceOrbitalValue
import Langlands.Global.AdelicLocalDensity

/-! # Factorization of orbital values throughout a semisimple class -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula Langlands.BaseChange
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Singular
open Elliptic

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

section
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {U : ∀ v, Subgroup (PlaceGroupPoints F G v)} {S : Finset (Place F)}

/-- Measures on the matching point loci at all completions. -/
abbrev PlaceOrbitMeasures (r : SemisimpleDatum F G) (N : AdelicHaarFactors F G U S) :=
  ∀ v : Place F, RegularOrbitalMeasures (MonoidHom.id _) (N.localMeasure v) (placeLocus r v)

/-- Agreement on the volume of a centralizer box for points whose components
outside the level are the actual reference components. -/
def CentralizerBoxNormalization (r : SemisimpleDatum F G) (x : AdelicGroupPoints F G)
    (N : AdelicHaarFactors F G U S) (s : ℝ≥0) (L : PlaceOrbitMeasures r N)
    (M : RegularOrbitalMeasures (MonoidHom.id _) (s • (haar : Measure (AdelicGroupPoints F G)))
      (adelicLocus F G r.geometricClass)) : Prop :=
  let d := S.equivFin.symm
  let D := finiteSetDecompositionFin F G S d
  let K := (awayUnitSubgroup (T := S) U : Set (awayKernel F G S))
  ∀ z : adelicLocus F G r.geometricClass,
    (∀ v ∉ S, atPlace F G v z.val = atPlace F G v x) →
    ∀ h : ∀ v, atPlace F G v z.val ∈ placeLocus r v,
    let J := C[(D.symm z.val).2]
    let I := fun i => C[atPlace F G (d i) z.val]
    let m := fun i => (L (d i)).centralizer ⟨atPlace F G (d i) z.val, h (d i)⟩
    (∃ mJ : Measure J, mJ.IsHaarMeasure ∧ mJ.IsMulRightInvariant ∧
      mJ (Subtype.val ⁻¹' K) = 1) ∧
    ∃ B : ∀ i, Set (I i), (∀ i, MeasurableSet (B i)) ∧
      (∏ i, m i (B i)) ≠ 0 ∧ (∏ i, m i (B i)) ≠ ∞ ∧
      M.centralizer z {c | (∀ i, splitCentralizerEval D (fun _ => MonoidHom.id _) (MonoidHom.id _)
            (MonoidHom.id _) (fun _ => rfl) z.val c i ∈ B i) ∧ (D.symm c.val).2 ∈ K} =
        (↑(s * N.scalar) : ℝ≥0∞) * ∏ i, m i (B i)

/-- A joint system of measures with integral conjugacy and volume normalizations. -/
structure OrbitMeasureSystem (r : SemisimpleDatum F G) where
  x : AdelicGroupPoints F G
  hx : r.InClass x
  S : Finset (Place F)
  U : ∀ v, Subgroup (PlaceGroupPoints F G v)
  N : AdelicHaarFactors F G U S
  s : ℝ≥0
  positive : 0 < s
  L : PlaceOrbitMeasures r N
  M : RegularOrbitalMeasures (MonoidHom.id _) (s • (haar : Measure (AdelicGroupPoints F G)))
    (adelicLocus F G r.geometricClass)
  localConjugate : ∀ v, CentralizerMeasuresConjugate (L v)
  conjugate : CentralizerMeasuresConjugate M
  integral : IntegralClassCondition r x S U
  unit : ∀ v ∉ S, ∀ h : atPlace F G v x ∈ placeLocus r v,
    (L v).centralizer ⟨atPlace F G v x, h⟩ (Subtype.val ⁻¹' (U v : Set (PlaceGroupPoints F G v))) = 1
  box : CentralizerBoxNormalization r x N s L M

end

/-- Every adelic representative gives the same product, with finite support on
classes and only finitely many factors different from one per class. -/
def OrbitalMeasureProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (r : SemisimpleDatum F G) (A : OrbitMeasureSystem r)
    (f : ∀ v, PlaceGroupPoints F G v → ℂ) (φ : AdelicGroupPoints F G → ℂ),
    (∀ v ∈ A.S, HasCompactSupport (f v)) →
    (∀ v ∉ A.S, f v = (A.U v : Set (PlaceGroupPoints F G v)).indicator (fun _ => 1)) →
    IsAdelicFactorization F A.S f A.U φ →
    let a : AdelicClasses F G r.geometricClass := ⟨ConjClasses.mk A.x, A.hx⟩
    let O := fun v => placeOrbitalValue r v (A.L v) (f v)
    (∀ v, (Function.support (O v)).Finite) ∧ (∀ v c, O v c ≠ 0 → MatchesAt r v c) ∧
    (∀ v ∉ A.S, O v (classAt a v) = 1 ∧ ∀ c, c ≠ classAt a v → O v c = 0) ∧
    ∀ t : AdelicRepresentatives F G r.geometricClass,
      let P := orbitalValue A.M φ ∘ adelicPoint F G r.geometricClass t
      (Function.support P).Finite ∧ ∀ b,
        (Function.mulSupport fun v => O v (classAt b v)).Finite ∧
        P b = ∏ᶠ v, O v (classAt b v)

end Langlands.Stabilization.Singular
