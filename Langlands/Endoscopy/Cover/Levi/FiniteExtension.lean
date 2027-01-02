import Langlands.Endoscopy.Cover.PinnedMatrixTorus
import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # Ordinary dual extensions over finite splitting fields for the Levi triangle -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor Parameter Generic

universe u v

set_option maxHeartbeats 700000 in
/-- A finite splitting field model of the fundamental group, ordinary extension,
center, and Tits representatives used for either vertex of the Levi triangle. -/
def LeviFiniteExtensionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : S.toGrp ⟶ G) (hG : IsConnectedReductive G), IsMaximalTorus j →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
    letI := hG.isAffineHom
    ∀ (I : Type v) [Fintype I] (P : SplitPairing F K S I) [P.IsReduced] (b : P.Base),
    IsSplitPairingOf j P →
    let ρ := torusAction F K S
    (∃ (N : Type u) (_ : AddCommGroup N) (υ : Representation ℤ (K ≃ₐ[F] K) N)
      (l : Representation.IntertwiningMap ρ υ), Function.Surjective l ∧
        LinearMap.ker l.toLinearMap = P.corootSpan ℤ) ∧
    ∀ {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (l : Representation.IntertwiningMap ρ υ), Function.Surjective l →
    LinearMap.ker l.toLinearMap = P.corootSpan ℤ →
    ∀ (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T1Space W]
      (q : W →ₜ* (K ≃ₐ[F] K)), Function.Surjective q →
    ∀ (L : MatrixLGroup W) (D : PinnedDualGroup P b L) (s : W → ComplexGL L.n)
      (hs : IsPinnedWeilSection P b L q D s),
    let X := matrixRow L hs.mem
    IsPinnedRealization P b q L D.torusEmbedding D.rootEmbedding s ∧
    (∀ z, X.inl z = L.includeDual z) ∧ (∀ x, X.rightHom x = x.val.2) ∧
    TopologicalGroup.IsSES X.inl X.rightHom ∧
    ∃ (i : AnalyticDual ρ →ₜ* L.dual) (Y : DualExtension υ q X) (k : W → L.dual),
      Topology.IsEmbedding i ∧ (∀ z, (i z).val = D.torusEmbedding (AnalyticDual.character ρ z)) ∧
      (∀ z, Y.center z = i (analyticPull l z)) ∧ (∀ w, (Y.splitting w).val = (s w, w)) ∧
      IsPinnedLift P b q L D.torusEmbedding D.rootEmbedding s (fun w => (k w).val) ∧
      IsLocallyConstant k ∧
      ∀ w z, X.inl (k w) * Y.splitting w * X.inl (i z) =
        X.inl (i (q w • z)) * (X.inl (k w) * Y.splitting w)

end Langlands.Endoscopy.Cover
