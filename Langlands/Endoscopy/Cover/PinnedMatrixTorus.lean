import Langlands.Endoscopy.Cover.MatrixCorrection
import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # The torus and centre in a pinned matrix realization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic Parameter LocalDuality

universe u v

/-- Torus hypotheses of the matrix L-embedding from a pinned dual group.
Simple coroots are indexed by the given basis of the source lattice. -/
def PinnedMatrixTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type u) [Group W] (B : MatrixLGroup W) (D : PinnedDualGroup P b B)
    (N : Type u) [AddCommGroup N] (τ : Representation ℤ W N)
    (ρ : Representation ℤ W (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)))
    (f : τ.IntertwiningMap ρ) (e : Module.Basis b.support ℤ N),
    (∀ i : b.support, f (e i) = P.coroot i) →
    let j := D.torusEmbedding
    let U := fun (i : b.support) (r : ℂ) => D.rootEmbedding i (ofAdd r)
    ∃ hj : ∀ a, j a ∈ B.dual,
      let J := matrixTorus B hj
      Topology.IsEmbedding (fun a : AnalyticDual ρ => J (AnalyticDual.character ρ a)) ∧
      (∀ h : B.dual, h ∈ Subgroup.center B.dual ↔ ∃ a, adjointMap f a = 1 ∧ J a = h) ∧
      ∀ a i r, j a * U i r * (j a)⁻¹ = U i ((a (ofAdd (f (e i))) : ℂ) * r)

end Langlands.Endoscopy.Cover
