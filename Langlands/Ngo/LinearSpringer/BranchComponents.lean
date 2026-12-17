import Langlands.Ngo.LinearSpringer.BLattice
import Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie
import Langlands.GroupScheme.Loop.GenericComparison
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Components of the linear local Picard group -/

universe u

open CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.FiniteFreeAlgebraUnits
open scoped TensorProduct

namespace Langlands.Ngo.LinearSpringer

/-- Normalizing the spectral order gives the component map on framed classes. Its
fibres are indexed by generic units modulo the units of the normalization. -/
def BranchComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (P : Polynomial (PowerSeries k)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    ∀ {n m : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (B P))
      (d : Module.Basis (Fin m) (CommRingCat.of (PowerSeries k)) (normalization P)),
      let J := groupScheme b
      let H := groupScheme d
      let φ := FiniteFreeAlgebraUnits.map b d (orderToNormalization P hP)
      let F := Loop.grassmannian (k := CommRingCat.of k) J
      let G := Loop.grassmannian (k := CommRingCat.of k) H
      let A := CommAlgCat.of k k
      letI : AlgebraicGeometry.Smooth J.X.hom := smooth b
      letI : AlgebraicGeometry.Smooth H.X.hom := smooth d
      (∃ p : F ⟶ G, Loop.IsLoopMap φ p) ∧
      ∃ (e : LaurentSeries k ⊗[PowerSeries k] B P ≃ₐ[LaurentSeries k] E P)
        (q : ((E P)ˣ ⧸ orderUnits P) ≃ F.obj A)
        (r : ((E P)ˣ ⧸ normalizationUnits P) ≃ G.obj A),
        (∀ a, e (1 ⊗ₜ[PowerSeries k] a) = orderMap P a) ∧
        (∀ x : (Loop.loop (k := CommRingCat.of k) J).obj A,
          q (QuotientGroup.mk (Units.map e.toMonoidHom (algebraPointsEquiv b (LaurentSeries k) x))) =
            Quotient.mk _ (Loop.ofLoop (k := CommRingCat.of k) J x)) ∧
        (∀ p : F ⟶ G, Loop.IsLoopMap φ p → ∀ x : (E P)ˣ,
          p.app A (q (QuotientGroup.mk x)) = r (QuotientGroup.mk x)) ∧
        ∀ (X : IndSchemePresentation (k := CommRingCat.of k) F)
          (Y : IndSchemePresentation (k := CommRingCat.of k) G), Y.FiniteType →
          letI := X.geometricTopology
          letI := Y.geometricTopology
          DiscreteTopology (G.obj A) ∧
          ∃ v : ConnectedComponents (F.obj A) ≃ ((E P)ˣ ⧸ normalizationUnits P),
            ∀ x : (E P)ˣ, v (ConnectedComponents.mk (q (QuotientGroup.mk x))) = QuotientGroup.mk x

end Langlands.Ngo.LinearSpringer
