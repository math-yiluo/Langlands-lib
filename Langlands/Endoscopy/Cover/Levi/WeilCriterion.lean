import Langlands.Endoscopy.Cover.Levi.Factorization
import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.Endoscopy.Cover.GenuineCorrespondence
import Langlands.Endoscopy.Cover.TorusSplitting
import Langlands.GroupTheory.ExtensionPullback

/-! # The character product detected by the two Weil embeddings -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality GroupTheory CoveredLGroup
open scoped Classical _root_.CategoryTheory.MonObj

universe u v r s l w d h x y

set_option maxHeartbeats 600000 in
/-- A joint form of the covered and classical factorizations for a signed
partition, using the normalized character and cochain comparisons on
the complementary part. The conjugator in the converse lies in the torus. -/
def LeviWeilCriterionStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (S T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus S.toGrp → IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
    IsTorus T.toGrp → IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp →
    ∀ {I : Type r} {J : Type s} {R : Type v} {Z : Type l}
      [Finite I] [Finite J] [Finite R] [Finite Z]
      (A : CoverDatum F K S I) (B : CoverDatum F K S J)
      (D : CoverDatum F K S R) (Q : CoverDatum F K T Z)
      (e : (I ⊕ J) ≃ R), A.IsPartition B D e →
    ∀ (m : Pullback A.projection B.projection →ₜ* D.DoubleCover)
      (g : B.DoubleCover →ₜ* Q.DoubleCover), Function.Surjective m →
    (∀ y, D.projection (m y) = A.projection y.val.1) →
    ∀ (χ : R → Kˣ → ℂˣ) (χ' : Z → Kˣ → ℂˣ), D.IsChi χ → D.IsContinuous χ →
    Q.IsChi χ' → Q.IsContinuous χ' →
    let prod := fun (β : GenuineCharacter Q.inl) (δ : GenuineCharacter A.inl)
      (θ : GenuineCharacter D.inl) => ∀ y, θ.val (m y) = δ.val y.val.1 * β.val (g y.val.2)
    (∀ β δ θ, Q.HasChiCharacter χ' β → A.HasChiCharacter (fun i => χ (e (.inl i))) δ →
      D.HasChiCharacter χ θ → prod β δ θ) →
    ∀ (U : A.TitsSystem) (P : D.TitsSystem) (C : Q.TitsSystem)
      (a : A.Gauge) (b : B.Gauge) (p : D.Gauge) (c : Q.Gauge), A.IsGaugePartition B D e a b p →
    ∀ {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ), Function.Surjective q →
    A.IsArtinFamily q art → D.IsArtinFamily q art → Q.IsArtinFamily q art →
    ∀ L, IsOrdinaryTorusLLC (torusAction F K S) q L →
      A.IsInductionCompatible q art L → D.IsInductionCompatible q art L →
    ∀ {M : Type d} {E : Type h} [Group M] [Group E] [TopologicalSpace M] [TopologicalSpace E]
      [IsTopologicalGroup M] [IsTopologicalGroup E] {X : GroupExtension M E W}
      {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (Y : DualExtension υ q X) (f : Representation.IntertwiningMap υ (torusAction F K T))
      (i : AnalyticDual (torusAction F K S) →* M) (H : Q.WeilChoice q) (H' : B.WeilChoice q),
    let r := fun w => Y.center (analyticPull f (H.chiParameter art c χ' w))
    let t := adjointCocycle f (C.cocycle c)
    let u := U.cocycle a
    let v := P.cocycle p
    (∃ z : AnalyticDual (torusAction F K S), ∀ w,
      r w = i (z * H'.chiParameter art b (fun j => χ (e (.inr j))) w * (q w • z⁻¹))) →
    ∀ {G : Type x} {F' : Type y} [Group G] [Group F'] [TopologicalSpace G] [TopologicalSpace F']
      [IsTopologicalGroup G] [IsTopologicalGroup F'] (O : GroupExtension G F' W)
      (j : M →ₜ* G) (n : C(W, F')), TopologicalGroup.IsSES O.inl O.rightHom →
    IsLeviSection Y t O j n →
    ∀ (k : W → M) (V : weilPullback u q →ₜ* E) (V' : weilPullback v q →ₜ* F'),
    k 1 = 1 → Function.Injective V' →
    (∀ z w, V (weilPoint u q z w) = X.inl (i z * k w) * Y.splitting w) →
    (∀ z w, V' (weilPoint v q z w) = O.inl (j (i z * k w)) * n w) →
    ∃ (β : GenuineCharacter Q.inl) (C₁ : ∀ a, GenuineCharacter A.inl ≃ ParameterClasses (U.cocycle a) q)
      (C₂ : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q)
      (emb : CoveredLGroup Y t →ₜ* F') (α : weilPullback v q →ₜ* CoveredLGroup Y t)
      (τ : E ≃ₜ* CoveredLGroup Y t),
      Q.HasChiCharacter χ' β ∧ U.IsCorrespondence q art L C₁ ∧ P.IsCorrespondence q art L C₂ ∧
      IsLeviEmbedding Y t O j n emb ∧ IsTorusLeviEmbedding Y t u v V α ∧
      (∀ y, emb (α y) = V' y) ∧ (∀ x, (τ x).val = X.inl (r (X.rightHom x)) * x) ∧
      (∀ d w, emb (τ (X.inl d * Y.splitting w)) = O.inl (j (d * r w)) * n w) ∧
      (∀ δ, ∃! θ, prod β δ θ) ∧
      ∀ δ θ (φ : ParameterLift u q) (ψ : ParameterLift v q),
        C₁ a δ = Quot.mk _ φ → C₂ p θ = Quot.mk _ ψ →
        (∃! l, ParameterTwist u q φ l) ∧ (∃! l', ParameterTwist v q ψ l') ∧
        (prod β δ θ ↔ ∃ z : AnalyticDual (torusAction F K S), ∀ w,
          r w * i (φ.val w).left = i (z * (ψ.val w).left * (q w • z⁻¹))) ∧
        ∀ l l', ParameterTwist u q φ l → ParameterTwist v q ψ l' →
          (prod β δ θ ↔ ∃ z : AnalyticDual (torusAction F K S), ∀ x,
            let d := inl Y t (i z)
            τ (V (l x)) = d * α (l' x) * d⁻¹) ∧
          (prod β δ θ ↔ ∃ z : AnalyticDual (torusAction F K S), ∀ x,
            let h := O.inl (j (i z))
            emb (τ (V (l x))) = h * V' (l' x) * h⁻¹)

end Langlands.Endoscopy.Cover
