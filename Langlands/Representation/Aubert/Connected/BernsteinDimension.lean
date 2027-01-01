import Langlands.Representation.Aubert.Connected.BernsteinDegree
import Langlands.Representation.CuspidalSupport.BernsteinCuspidalDataVarietyStatements
import Mathlib.RingTheory.KrullDimension.Basic

/-! # Krull dimension of the coordinate ring of a Bernstein component -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENat

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme CuspidalSupport Plancherel
open Langlands.AlgebraicGeometry.PointTopology

/-- The invariant regular functions in the component chart of
`BernsteinComponentVarietyStatement` have Krull dimension equal to the support degree. -/
def RationalBernsteinDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T),
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (family : BernsteinStandardFamily i ν) (a : BernsteinCuspidalDatum.{u,v} i ν family),
      let M := bernsteinLeviScheme i ν a.roots
      let j := Standard.leviHom i ν (rootSet i ν a.roots)
      haveI : IsClosedImmersion j.hom.hom.left := Standard.isClosedSubgroup_leviHom i ν _
      haveI : IsAffine M.X.left := isAffine_of_isAffineHom j.hom.hom.left
      haveI : LocallyOfFiniteType M.X.hom := by
        change LocallyOfFiniteType (Standard.leviScheme i ν (rootSet i ν a.roots)).X.hom
        rw [← (Standard.leviHom i ν (rootSet i ν a.roots)).hom.hom.w]
        infer_instance
      letI : TopologicalSpace (rationalPoints M) := pointTopology
      let X := unramifiedCharacters (fun χ => (rationalNormCharacters M χ).toMul)
      let twist := fun ω : X => rationalUnramifiedTwist M ω a.representation
      let assoc := fun ω ω' : X => ∃ c : RationalLeviConjugacy j j,
        Nonempty (twist ω ≅ rationalIsoPullback c.iso (twist ω'))
      let regular := unramifiedRegularFunctions (fun χ => (rationalNormCharacters M χ).toMul)
      ∃ O : Subalgebra ℂ (X → ℂ),
        (O : Set (X → ℂ)) = {f | f ∈ regular ∧ ∀ ω ω', assoc ω ω' → f ω = f ω'} ∧
        ringKrullDim O = ↑(rationalBernsteinDegree T a.roots.card : ℕ∞)

end Langlands.Aubert.General.RationalPointFamily
