import Langlands.Endoscopy.Cover.Levi.Factorization
import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.Endoscopy.Cover.Levi.ReductionDual

/-! # Simultaneous change of gauges and pinnings in the covered triangle -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor Parameter Generic CoveredLGroup

universe u v w r s

set_option maxHeartbeats 1800000 in
/-- The three comparisons for Lemma 6.4.3. The ordinary Levi splittings
may differ. The relative pinning change is specified on the dual group
and the two sections, including the splitting correction. -/
def LeviTriangleChangeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [TopologicalSpace K]
    [FiniteDimensional F K] [IsGalois F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (S T : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (a : S ⟶ T)
    (hM : IsConnectedReductive M) (hj : IsMaximalTorus j)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    let A := CoverDatum.ofRoots hM hj hs
    let ρ := torusAction F K S
    ∀ {J R Z : Type u} [Finite J] [Finite R] [Finite Z]
      (C : CoverDatum F K S J) (D : CoverDatum F K S R) (Q : CoverDatum F K T Z)
      (e : (↥(rootFinset K j) ⊕ J) ≃ R) (π : AdmissibleSet.Reduction C.toAdmissibleSet Q.toAdmissibleSet),
    A.IsPartition C D e → C.IsReduction Q a π →
    ∀ (U : A.TitsSystem) (V : D.TitsSystem) (B : Q.TitsSystem)
      (p p' : A.Gauge) (d d' : D.Gauge) (c c' : Q.Gauge),
    A.IsGaugePartition C D e p (π.pullGauge c) d → A.IsGaugePartition C D e p' (π.pullGauge c') d' →
    ∀ (I : Type v) [Fintype I] (P : SplitPairing F K S I) [P.IsReduced] (b b' : P.Base),
    IsSplitPairingOf j P → ∀ (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)), Function.Surjective q →
    ∀ (L : MatrixLGroup W) (jM jM' : SplitDual F K S →* ComplexGL L.n)
      (x x' : I → Multiplicative ℂ →* ComplexGL L.n) (σ σ' : W → ComplexGL L.n),
    IsPinnedRealization P b q L jM x σ → IsPinnedRealization P b' q L jM' x' σ' →
    RelatedPinnings P b L jM x σ b' jM' x' σ' →
    ∀ (X : GroupExtension L.dual L.group W) (_ : ∀ z, X.inl z = L.includeDual z)
      {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (f : Representation.IntertwiningMap υ (torusAction F K T)) (Y Y' : DualExtension υ q X)
      (i : AnalyticDual ρ →* L.dual), Y.center = Y'.center →
    (∀ z, Y.center (analyticPull f z) = i (analyticPull (torusLatticeHom F K a) z)) →
    let t := adjointCocycle f (B.cocycle c)
    let t' := adjointCocycle f (B.cocycle c')
    let v := V.cocycle d
    let v' := V.cocycle d'
    let change := fun w => analyticPull f (Q.gaugeChange c c' (q w))
    ∀ (uM : weilPullback (U.cocycle p) q →ₜ* L.group) (uM' : weilPullback (U.cocycle p') q →ₜ* L.group)
      (α : weilPullback v q →ₜ* CoveredLGroup Y t) (α' : weilPullback v' q →ₜ* CoveredLGroup Y' t'),
    IsCanonicalEmbedding U P b q L jM x σ p uM → IsCanonicalEmbedding U P b' q L jM' x' σ' p' uM' →
    IsTorusLeviEmbedding Y t (U.cocycle p) v uM α → IsTorusLeviEmbedding Y' t' (U.cocycle p') v' uM' α' →
    (∀ z, α (weilPoint v q z 1) = inl Y t (i z)) →
    ∃ (τ : weilPullback v q ≃ₜ* weilPullback v' q) (E : CoveredLGroup Y t ≃ₜ* CoveredLGroup Y' t') (m : L.dual),
      (∀ z w, τ (weilPoint v q z w) = weilPoint v' q (z * D.gaugeChange d d' (q w)) w) ∧
      (∀ y, (E y).val = κ Y (change (projection Y t y)) * y.val) ∧
      (∀ l, E (inl Y t l) = inl Y' t' l) ∧ (∀ y, projection Y' t' (E y) = projection Y t y) ∧
      (∀ y, α' (τ y) = inl Y' t' m * E (α y) * (inl Y' t' m)⁻¹) ∧
      (∃! k : C(W, L.dual), ∀ w, Y.splitting w = X.inl (k w) * Y'.splitting w) ∧
      ∀ {H : Type r} {G : Type s} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
        (O : GroupExtension H G W) (h h' : L.dual →ₜ* H) (n n' : C(W, G))
        (emb : CoveredLGroup Y t →ₜ* G) (emb' : CoveredLGroup Y' t' →ₜ* G),
      IsLeviEmbedding Y t O h n emb → IsLeviEmbedding Y' t' O h' n' emb' →
      ∀ (k : W → L.dual) (g : H), (∀ w, Y.splitting w = X.inl (k w) * Y'.splitting w) →
      (∀ l, h' l = g * h l * g⁻¹) →
      (∀ w, O.inl (h' (Y.center (change w) * k w)) * n' w = O.inl g * n w * (O.inl g)⁻¹) →
      (∀ y, emb' (E y) = O.inl g * emb y * (O.inl g)⁻¹) ∧
      ∀ y, emb' (α' (τ y)) = O.inl (g * h m) * emb (α y) * (O.inl (g * h m))⁻¹

end Langlands.Endoscopy.Cover
