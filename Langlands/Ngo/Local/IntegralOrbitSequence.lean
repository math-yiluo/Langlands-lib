import Langlands.Ngo.Local.SpringerTruncationCriterion
import Langlands.GroupScheme.Torus.AffineValues

/-! # Integral inverse orbits on a product of discs -/

universe u

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

/-- A sequence of Springer loops gives a single point over the product of
Laurent fields whose inverse orbit extends over the product of power series
rings in the prescribed invariant fibre. A bounded centralizer translate of
this point gives a bounded sequence of loop representatives. -/
def IntegralOrbitSequenceStatement : Prop :=
  ∀ {K : Type u} [Field K] {G J : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    [IsAffine G.X.left] {D : SpringerDatum (k := CommRingCat.of K) G} [IsAffine D.V.left]
    {C : Over (Spec (CommRingCat.of (PowerSeries K)))} [IsAffine C.left]
    {χ : D.V ⟶ C} (s : D.CentralizerFamily J χ),
    letI : ModObj G.X D.V := D.action
    let R := PowerSeries K
    let F := LaurentSeries K
    let A := CommAlgCat.of K K
    let W := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (ℕ → F)))
    ∀ g : ℕ → (loop (k := CommRingCat.of K) G).obj A, (∀ i, D.IntegralOrbit (g i)) →
      ∃ (x : Lie.AffinePoints G (ℕ → F))
        (z : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (ℕ → R))) ⟶ D.V),
        z ≫ χ = toUnit _ ≫ D.gamma ≫ χ ∧
        (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom ((Algebra.ofId R F).compLeft ℕ)).op ≫
          z = (x⁻¹ : W ⟶ G.X) • (toUnit W ≫ D.gamma) ∧
        ∀ t : Lie.AffinePoints J (ℕ → F),
          AffineCoordinates.values G ((t ≫ s.hom.hom.hom) * x) ⊆
            (CharacterAction.boundedSequences (Valued.v (R := F)).valuationSubring : Set (ℕ → F)) →
          ∃ j : ℕ → (loop (k := CommRingCat.of K) J).obj A,
            BoundedLoopSequence (K := K) G (fun i => s.referenceLoop A (j i) * g i)

end Langlands.GroupScheme.Loop
