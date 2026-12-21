import Langlands.AlgebraicGeometry.IndSchemePresentation.BoundedNeighborhoods
import Mathlib.Algebra.Algebra.Pi

/-! # A sequence criterion for a uniform stage bound -/

universe u v
open CategoryTheory

namespace Langlands.IndSchemePresentation

/-- Evaluation of a sequence of field elements at one index. -/
def sequenceEval (K : Type u) [Field K] (i : ℕ) :
    CommAlgCat.of K (ℕ → K) ⟶ CommAlgCat.of K K :=
  CommAlgCat.ofHom (Pi.evalAlgHom K (fun _ : ℕ => K) i)

/-- Every sequence in the set has a subsequence obtained by evaluating
one point over the product ring at its individual coordinates. -/
def Interpolates {K : Type u} [Field K] (F : CommAlgCat.{u} K ⥤ Type v)
    (T : Set (F.obj (CommAlgCat.of K K))) : Prop :=
  ∀ x : ℕ → F.obj (CommAlgCat.of K K), (∀ i, x i ∈ T) →
    ∃ (φ : ℕ → ℕ) (p : F.obj (CommAlgCat.of K (ℕ → K))),
      StrictMono φ ∧ ∀ i, F.map (sequenceEval K i) p = x (φ i)

/-- A set of rational points lies in one finite type stage precisely when it
has the interpolation property. Such a set is finite if each connected
component contains at most one of its points. -/
def StageBoundStatement : Prop :=
  ∀ {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F), P.FiniteType →
    letI := P.geometricTopology
    ∀ T : Set (F.obj (CommAlgCat.of K K)),
      ((∃ n, T ⊆ P.stageRange n) ↔ Interpolates F T) ∧
      ((∃ n, T ⊆ P.stageRange n) →
        (∀ x ∈ T, ∀ y ∈ T, y ∈ connectedComponent x → y = x) → T.Finite)

end Langlands.IndSchemePresentation
