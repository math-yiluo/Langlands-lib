import Langlands.Endoscopy.Cover.Levi.CompatibleBase
import Langlands.Endoscopy.Cover.Levi.DualInclusion
import Langlands.Endoscopy.Cover.Levi.TwistedAction

/-! # The relative section for a twisted Levi in common torus coordinates -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v r w

set_option maxHeartbeats 1200000 in
/-- The standard dual Levi, the torus and relative Tits lifts and the continuous section
    realizing the pinned Levi action, using the common maximal torus of §6.1. -/
def LeviPinnedSectionStatement : Prop :=
  LeviRootPartitionStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (m : M ⟶ G) (hm : IsTwistedLevi m)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M), IsMaximalTorus j →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
    letI := hm.levi.isAffineHom
    letI := hm.ambient.isAffineHom
    ∀ (I : Type v) (J : Type r) [Fintype I] [Fintype J]
      (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced]
      (a : P.Base) (b : R.Base), IsSplitPairingOf j P → IsSplitPairingOf (j ≫ m) R →
    IsLeviCompatibleBase P R a b →
    ∀ (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (L H : MatrixLGroup W) (D : PinnedDualGroup P a L) (B : PinnedDualGroup R b H)
      (s : W → ComplexGL L.n) (t : W → ComplexGL H.n),
    IsPinnedWeilSection P a L q D s → IsPinnedWeilSection R b H q B t →
    let ρ := torusAction F K S
    ∃ (e : SameTorusRootDatumEmbedding R P) (ν : cocharacterLattice B.pinning.torus)
      (f : D.group ⟶ B.group) (i : AnalyticDual ρ →* L.dual) (h : L.dual →ₜ* H.dual),
      (∀ α ∈ a.support, e.index α ∈ b.support) ∧
      (∀ β, B.pinning.rootDatum.root' β ν = 0 ↔ B.datum.indexEquiv β ∈ Set.range e.index) ∧
      IsClosedSubgroup f ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ B.pinning.inclusion)).IsRepresentedBy f ∧
      Function.Injective h ∧
      (∀ x, (h ⟨D.matrix x, D.matrix_mem_group x⟩).val = B.matrix (rationalPoints.map f x)) ∧
      (∀ z, (i z).val = D.torusEmbedding (AnalyticDual.character ρ z)) ∧
      (∀ z, (h (i z)).val = B.torusEmbedding (AnalyticDual.character ρ z)) ∧
      (∀ α ∈ a.support, ∀ z, ∃ hz : D.rootEmbedding α z ∈ L.dual,
        (h ⟨_, hz⟩).val = B.rootEmbedding (e.index α) z) ∧
    ∃ (E : P.weylGroup →* R.weylGroup) (u : W → P.weylGroup) (v : W → R.weylGroup)
      (k : W → L.dual) (d : W → H.dual) (n : C(W, H.group)),
      Function.Injective E ∧ (∀ y (x : splitCharacters F K S), E y • x = y • x) ∧
      (∀ y, (E y).val.toHom.coweightMap = y.val.toHom.coweightMap) ∧
      IsLocallyConstant u ∧ IsLocallyConstant v ∧ IsLocallyConstant k ∧ IsLocallyConstant d ∧
      (∀ w, IsGaloisWeylTwist L.group P a ρ q.toMonoidHom D.torusEmbedding D.rootEmbedding s
        w (u w) (k w).val) ∧
      (∀ w, IsDualTitsElement H.group R b B.torusEmbedding B.rootEmbedding (v w) (d w).val) ∧
      (∀ w, IsGaloisWeylTwist H.group R b ρ q.toMonoidHom B.torusEmbedding B.rootEmbedding t
        w (E (u w) * v w) ((h (k w)).val * (d w).val)) ∧
      (∀ w, (n w).val = ((d w).val * t w, w)) ∧
      IsPinnedLift R b q H B.torusEmbedding B.rootEmbedding t
        (fun w => (h (k w)).val * (n w).val.1 * (t w)⁻¹) ∧
      ∀ w (z : L.group), z.val = (s w, w) → ∀ l l' : L.dual,
        z * L.includeDual l = L.includeDual l' * z →
        n w * H.includeDual (h l) = H.includeDual (h l') * n w

end Langlands.Endoscopy.Cover
