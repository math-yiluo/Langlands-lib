import Langlands.Endoscopy.Cover.Levi.RootFactors
import Langlands.Endoscopy.Cover.Levi.Matrix
import Langlands.Endoscopy.Cover.Levi.ConnectedCenter

/-! # Both embedding triangles for a twisted Levi in aligned coordinates -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor Parameter Generic CoveredLGroup

universe u v r w

set_option maxHeartbeats 1700000 in
/-- Lemma 6.4.3, Fact 6.4.4 and Proposition 6.3.1 with the actual orbit datum,
assuming the aligned pinning and action formulas on the two ordinary L-groups. -/
def LeviTrianglesStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (m : M ⟶ G) (hm : IsTwistedLevi m)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (a : M ⟶ T.toGrp), IsLeviAbelianization a →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp),
    letI := hm.levi.isAffineHom
    letI := hm.ambient.isAffineHom
    ∃ hg : IsMaximalTorus (j ≫ m),
    ∃ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K m j),
    let A := CoverDatum.ofRoots hm.levi hj hs
    let C := CoverDatum.ofRootSet hs hC
    let D := CoverDatum.ofRoots hm.ambient hg hs
    let ρ := torusAction F K S
    let ρX := characterLattice.galoisRepresentation F K S
    ∃ (e : (↥(rootFinset K j) ⊕ ↥(leviComplement K m j)) ≃ ↥(rootFinset K (j ≫ m)))
      (Q : CoverDatum F K T ↥(leviOrbitSet K m hj)) (π : AdmissibleSet.Reduction
        C.toAdmissibleSet Q.toAdmissibleSet), A.IsPartition C D e ∧ IsLeviOrbitReduction m hj a C Q π ∧
    ∀ (I : Type v) (J : Type r) [Fintype I] [Fintype J]
      (P : SplitPairing F K S I) (R : SplitPairing F K S J) [P.IsReduced] [R.IsReduced]
      (b : P.Base) (g : R.Base), IsSplitPairingOf j P → IsSplitPairingOf (j ≫ m) R →
    IsLeviCompatibleBase P R b g →
    ∀ {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (l : Representation.IntertwiningMap ρ υ), Function.Surjective l →
    LinearMap.ker l.toLinearMap = P.corootSpan ℤ →
    ∃ f : Representation.IntertwiningMap υ (torusAction F K T),
      Function.Surjective f ∧ LinearMap.ker f.toLinearMap = Submodule.torsion ℤ N ∧
      (∀ y, f (l y) = torusLatticeHom F K (leviTorusMap j a) y) ∧
    ∀ (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)), Function.Surjective q →
    ∀ (L H : MatrixLGroup W) (i : AnalyticDual ρ →* L.dual) (h : L.dual →ₜ* H.dual)
      (jM : SplitDual F K S →* ComplexGL L.n) (jG : SplitDual F K S →* ComplexGL H.n)
      (x : I → Multiplicative ℂ →* ComplexGL L.n) (y : J → Multiplicative ℂ →* ComplexGL H.n)
      (σ : W → ComplexGL L.n) (σG : W → ComplexGL H.n),
    IsPinnedRealization P b q L jM x σ → IsPinnedRealization R g q H jG y σG →
    (∀ z, (i z).val = jM (AnalyticDual.character ρ z)) →
    (∀ z, (h (i z)).val = jG (AnalyticDual.character ρ z)) → Function.Injective h →
    ∀ (X : GroupExtension L.dual L.group W) (O : GroupExtension H.dual H.group W),
    (∀ z, X.inl z = L.includeDual z) → (∀ z, O.inl z = H.includeDual z) →
    (∀ x, X.rightHom x = x.val.2) → (∀ y, O.rightHom y = y.val.2) →
    TopologicalGroup.IsSES O.inl O.rightHom →
    ∀ (Y : DualExtension υ q X), (∀ z, Y.center z = i (analyticPull l z)) →
    (∀ w, (Y.splitting w).val = (σ w, w)) →
    let center := Y.center.comp (analyticPull f)
    Topology.IsEmbedding center ∧ Set.range center = connectedComponentIn (Subgroup.center L.dual : Set L.dual) 1 ∧
    (∀ z, center z = i (analyticPull (torusLatticeHom F K (leviTorusMap j a)) z)) ∧
    ∀ (k : W → L.dual) (n : C(W, H.group)),
    IsPinnedLift P b q L jM x σ (fun w => (k w).val) →
    IsPinnedLift R g q H jG y σG (fun w => (h (k w)).val * (n w).val.1 * (σG w)⁻¹) →
    (∀ w, O.rightHom (n w) = w) →
    (∀ w d d', Y.splitting w * X.inl d = X.inl d' * Y.splitting w →
      n w * O.inl (h d) = O.inl (h d') * n w) →
    ∀ (U : A.TitsSystem) (V : D.TitsSystem) (B : Q.TitsSystem),
    ∃ (p : A.Gauge) (d : D.Gauge) (c : Q.Gauge),
    A.IsGaugePartition C D e p (π.pullGauge c) d ∧
    let t := adjointCocycle f (B.cocycle c)
    let u := U.cocycle p
    let v := V.cocycle d
    IsLeviSection Y t O h n ∧
    (∀ w x, i (factor q v w x) = i (factor q u w x) * Y.center (factor q t w x)) ∧
    ∃ (uM : weilPullback u q →ₜ* L.group) (vG : weilPullback v q →ₜ* H.group)
      (emb : CoveredLGroup Y t →ₜ* H.group) (torusEmb : weilPullback v q →ₜ* CoveredLGroup Y t),
      IsCanonicalEmbedding U P b q L jM x σ p uM ∧ IsCanonicalEmbedding V R g q H jG y σG d vG ∧
      IsLeviEmbedding Y t O h n emb ∧ IsTorusLeviEmbedding Y t u v uM torusEmb ∧
      (∀ z w, (torusEmb (weilPoint v q z w)).val = X.inl (i z * k w) * Y.splitting w) ∧
      (∀ x, emb (torusEmb x) = vG x) ∧
      ∀ α β, A.IsChi α → A.IsContinuous α → Q.IsChi β → Q.IsContinuous β →
      ∃ χ : splitCharacters F K S → Kˣ → ℂˣ,
        χ ∘ A.label = α ∧ χ ∘ C.label = π.inflate β ∧ D.IsChi (χ ∘ D.label) ∧ D.IsContinuous (χ ∘ D.label) ∧
        ∀ art : Subgroup W → W → Kˣ, A.IsArtinFamily q art → C.IsArtinFamily q art →
        D.IsArtinFamily q art → Q.IsArtinFamily q art → IsStabilizerNorm q art →
        ∀ Hχ : Q.WeilChoice q,
        let r := fun w => center (Hχ.chiParameter art c β w)
        ∃ τ : L.group ≃ₜ* CoveredLGroup Y t,
          (∀ z, (τ z).val = X.inl (r (X.rightHom z)) * z) ∧
          (∀ z w, emb (τ (X.inl z * Y.splitting w)) = O.inl (h (z * r w)) * n w) ∧
          let internal := IsChiEmbedding L.group P b ρX ρ q.toMonoidHom (weilChi q art χ) jM x σ
          let full := IsChiEmbedding H.group R g ρX ρ q.toMonoidHom (weilChi q art χ) jG y σG
          (∃ u', internal u') ∧ (∃ v', full v') ∧
          ∀ u' v', internal u' → full v' →
            ∃ (ξ : TorusLHom q L S) (ξ' : TorusLHom q H S) (z : AnalyticDual ρ),
              HasWeilMatrix q L jM ξ u' ∧ HasWeilMatrix q H jG ξ' v' ∧
              Function.Injective ξ ∧ Function.Injective ξ' ∧
              ∀ x, let a' := H.includeDual (h (i z))
                   emb (τ (ξ x)) = a' * ξ' x * a'⁻¹

end Langlands.Endoscopy.Cover
