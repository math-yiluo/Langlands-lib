import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.Endoscopy.Weighted.RadicalTerms
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral

/-! # The unipotent orbit chart in a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w z

attribute [local instance] radicalTop radicalMeasurable

/-- Transport the exponential of a positive subspace into a twisted Levi.
The same chart gives the compatible action on the outer radical and a
closed product embedding with its transported Haar coordinate. -/
def RaoLeviStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {R : RadicalOrbit F S} [IsTopologicalGroup (rationalPoints R.G)]
    {G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G₀.X.left]
    [IsAffineHom G₀.X.hom] [Smooth G₀.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G₀)
    {α : Type} [Fintype α] (i : (α → F) →ₗ[F] RationalLie.Space G₀),
    Function.Injective i → LinearMap.range i ≤ RationalLie.weightsFrom χ 1 →
    ∀ (k : G₀ ⟶ R.G), (∀ q, rationalPoints.map k q ∈ RationalPoint.levi R.χ) →
    (∀ b q, Commute (R.a b).val (rationalPoints.map k q)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
      {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
      [IsTopologicalGroup M] {Y : Type z} [TopologicalSpace Y]
      {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)
      (f : rationalPoints G₀ ≃ₜ* M) (j : rationalPoints R.G →* G) (o : Y),
    IsClosedEmbedding j → (∀ q, P.i (f q) = j (rationalPoints.map k q)) →
    (∀ g, B.left (j g) (P.j o) = B.right (P.j o) (j g)) →
    P.U = (RationalPoint.unipotent R.χ).map j →
    ∃ (s : RationalPoint.unipotent R.χ ≃ₜ* P.U)
      (du : Measure (RationalPoint.unipotent R.χ)),
      (∀ n, (s n).val = j n.val) ∧ du.IsHaarMeasure ∧ SigmaFinite du ∧
      MeasurePreserving s du P.du ∧
      (∀ b g, Commute (P.i g) (j (R.a b).val)) ∧
      ∃ (E : (α → F) → rationalPoints G₀) (ζ : (α → F) → RationalPoint.levi R.χ),
        (∀ x, IsLieExponential G₀ (i x) (E x)) ∧
        (∀ x, (ζ x).val = rationalPoints.map k (E x)) ∧
        (∀ x, R.Compatible (ζ x)) ∧
        IsClosedEmbedding (fun p : (α → F) × RationalPoint.unipotent R.χ =>
          (ζ p.1).val * p.2.val) ∧
        let ξ := fun x => C.right o (f (E x))
        (∀ x, P.j (ξ x) = B.right (P.j o) (j (ζ x).val)) ∧
        ∀ (X₀ : RationalLie.Space G₀) (p : rationalPoints G₀),
          IsLieExponential G₀ X₀ p → ∀ (q : rationalPoints G₀) x,
            q⁻¹ • X₀ = i x → ξ x = C.conj (f q) (C.right o (f p))

end Langlands.Endoscopy.Weighted.Unramified
