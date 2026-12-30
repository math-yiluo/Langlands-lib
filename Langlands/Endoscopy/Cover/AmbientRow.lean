import Langlands.Endoscopy.Cover.PinnedMatrixTorus
import Langlands.Endoscopy.Cover.CoveredLGroup

/-! # Central twists in a prescribed pinned matrix realization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic Parameter LocalDuality TransferFactor

universe u v

/-- Construct the ordinary extension and all its central twists in the
ambient matrices of a pinned splitting. -/
def AmbientRowStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T1Space Γ]
    (G : MatrixLGroup Γ) (D : PinnedDualGroup P b G)
    (N M : Type u) [AddCommGroup N] [AddCommGroup M] (τ : Representation ℤ Γ N)
    (ρ : Representation ℤ Γ (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)))
    (υ : Representation ℤ Γ M) (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap υ)
    (e : Module.Basis b.support ℤ N) (s : Γ → ComplexGL G.n)
    (hs : IsDualSplitting G.group P b D.torusEmbedding D.rootEmbedding s),
    (∀ i : b.support, f (e i) = P.coroot i) → Function.Surjective g.toLinearMap →
    LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap → Continuous s →
    (∀ w a, s w * D.torusEmbedding a * (s w)⁻¹ = D.torusEmbedding (dualAct ρ w a)) →
    ∃! A : DualExtension υ (ContinuousMonoidHom.id Γ) (matrixRow G hs.section_mem),
      (∀ w, (A.splitting w).val = (s w,w)) ∧
      (∀ z, (A.center z).val = D.torusEmbedding (adjointMap g (AnalyticDual.character υ z))) ∧
      ∀ t, CoveredLGroup.Law A t

end Langlands.Endoscopy.Cover
