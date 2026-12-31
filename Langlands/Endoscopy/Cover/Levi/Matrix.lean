import Langlands.Endoscopy.Cover.Levi.Factorization
import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.Endoscopy.Cover.ChiDataComparison
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # The two torus embeddings in aligned matrix realizations -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic CoveredLGroup

universe u v w r s l

set_option maxHeartbeats 900000 in
/-- Proposition 6.3.1 and Lemma 6.4.3 for two maximal torus inclusions,
given the aligned pinned data and the complementary cochain comparison. -/
def LeviMatrixStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (m : M ⟶ G)
    (hM : IsConnectedReductive M) (hG : IsConnectedReductive G)
    (hj : IsMaximalTorus j) (hm : IsMaximalTorus (j ≫ m))
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    let A := CoverDatum.ofRoots hM hj hs
    let D := CoverDatum.ofRoots hG hm hs
    let ρ := torusAction F K S
    let ρX := characterLattice.galoisRepresentation F K S
    ∀ {I : Type v} {J : Type r} [Fintype I] [Fintype J]
      (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced]
      (a : P.Base) (b : R.Base), IsSplitPairingOf j P → IsSplitPairingOf (j ≫ m) R →
    ∀ (U : A.TitsSystem) (V : D.TitsSystem) (p : A.Gauge) (d : D.Gauge),
    IsBaseGauge A P a p → IsBaseGauge D R b d →
    ∀ {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)), Function.Surjective q →
    ∀ (L H : MatrixLGroup W) (i : AnalyticDual ρ →* L.dual) (h : L.dual →ₜ* H.dual)
      (jM : SplitDual F K S →* ComplexGL L.n) (jG : SplitDual F K S →* ComplexGL H.n)
      (x : I → Multiplicative ℂ →* ComplexGL L.n) (y : J → Multiplicative ℂ →* ComplexGL H.n)
      (σ : W → ComplexGL L.n) (σG : W → ComplexGL H.n),
    IsPinnedRealization P a q L jM x σ → IsPinnedRealization R b q H jG y σG →
    (∀ z, (i z).val = jM (AnalyticDual.character ρ z)) →
    (∀ z, (h (i z)).val = jG (AnalyticDual.character ρ z)) →
    ∀ (X : GroupExtension L.dual L.group W) (O : GroupExtension H.dual H.group W),
    (∀ z, X.inl z = L.includeDual z) → (∀ z, O.inl z = H.includeDual z) →
    (∀ x, X.rightHom x = x.val.2) → (∀ y, O.rightHom y = y.val.2) →
    TopologicalGroup.IsSES O.inl O.rightHom →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {Z : Type l} [Finite Z]
      (Q : CoverDatum F K T Z) (C : Q.TitsSystem) (c : Q.Gauge)
      {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (Y : DualExtension υ q X) (f : Representation.IntertwiningMap υ (torusAction F K T))
      (k : W → L.dual) (n : C(W, H.group)),
    let t := adjointCocycle f (C.cocycle c)
    let u := U.cocycle p
    let v := V.cocycle d
    (∀ w, (Y.splitting w).val = (σ w, w)) → IsLeviSection Y t O h n →
    IsPinnedLift P a q L jM x σ (fun w => (k w).val) →
    IsPinnedLift R b q H jG y σG (fun w => (h (k w)).val * (n w).val.1 * (σG w)⁻¹) →
    ∃ (uM : weilPullback u q →ₜ* L.group) (vG : weilPullback v q →ₜ* H.group)
      (emb : CoveredLGroup Y t →ₜ* H.group) (α : weilPullback v q →ₜ* CoveredLGroup Y t),
      IsCanonicalEmbedding U P a q L jM x σ p uM ∧ IsCanonicalEmbedding V R b q H jG y σG d vG ∧
      IsLeviEmbedding Y t O h n emb ∧ IsTorusLeviEmbedding Y t u v uM α ∧
      (∀ z w, (α (weilPoint v q z w)).val = X.inl (i z * k w) * Y.splitting w) ∧
      (∀ x, emb (α x) = vG x) ∧
      ∀ (art : Subgroup W → W → Kˣ), A.IsArtinFamily q art → D.IsArtinFamily q art →
      Q.IsArtinFamily q art → ∀ (β : Z → Kˣ → ℂˣ), Q.IsChi β → Q.IsContinuous β →
      ∀ (B : Q.WeilChoice q),
      let r := fun w => Y.center (analyticPull f (B.chiParameter art c β w))
      ∃ τ : L.group ≃ₜ* CoveredLGroup Y t,
        (∀ z, (τ z).val = X.inl (r (X.rightHom z)) * z) ∧
        (∀ z w, emb (τ (X.inl z * Y.splitting w)) = O.inl (h (z * r w)) * n w) ∧
        ∀ {E : Type s} [Finite E] (D' : CoverDatum F K S E)
          (e : (↥(rootFinset K j) ⊕ E) ≃ ↥(rootFinset K (j ≫ m))) (p' : D'.Gauge),
        A.IsPartition D' D e → A.IsGaugePartition D' D e p p' d →
        ∀ (χ : splitCharacters F K S → Kˣ → ℂˣ),
        D.IsChi (χ ∘ Subtype.val) → D.IsContinuous (χ ∘ Subtype.val) →
        (∃ (B' : D'.WeilChoice q) (z : AnalyticDual ρ), ∀ w,
          r w = i (z * B'.chiParameter art p' (χ ∘ D'.label) w * (q w • z⁻¹))) →
        let internal := IsChiEmbedding L.group P a ρX ρ q.toMonoidHom (weilChi q art χ) jM x σ
        let full := IsChiEmbedding H.group R b ρX ρ q.toMonoidHom (weilChi q art χ) jG y σG
        (∃ l, internal l) ∧ (∃ g, full g) ∧
        ∀ l g, internal l → full g →
          ∃ (ξ : TorusLHom q L S) (ξ' : TorusLHom q H S) (z : AnalyticDual ρ),
            HasWeilMatrix q L jM ξ l ∧ HasWeilMatrix q H jG ξ' g ∧
            Function.Injective ξ ∧ Function.Injective ξ' ∧
            ∀ x, let a := H.includeDual (h (i z))
                 emb (τ (ξ x)) = a * ξ' x * a⁻¹

end Langlands.Endoscopy.Cover
