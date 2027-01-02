import Langlands.Endoscopy.Cover.Levi.RootSum
import Langlands.Endoscopy.Cover.Levi.WeightCovers
import Langlands.Endoscopy.Cover.ChiDataComparison

/-! # The unramified internal factor in the character and parameter calculation -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open LocalDuality TransferFactor Parameter Generic GroupTheory

universe u v w

set_option maxHeartbeats 1800000 in
/-- The composition calculation of Fintzen–Kaletha §4.7, with central χ-data,
the internal splitting and a normalized ordinary correspondence on the torus. -/
def LeviUnramifiedCompositionStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (z : Z.toGrp ⟶ M), IsLargestCentralSubtorus z →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (a : M ⟶ T.toGrp), IsLeviAbelianization a →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M) (hj : IsMaximalTorus j)
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp)
      (t : Z ⟶ S), CommGroupScheme.groupHom t ≫ j = z →
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    ∃ hg : IsMaximalTorus (j ≫ i),
    ∃ hC : IsGaloisRootSet (characterLattice.galoisRepresentation F K S) (leviComplement K i j),
    let A := CoverDatum.ofRoots hi.levi hj hs
    let C := CoverDatum.ofRootSet hs hC
    let D := CoverDatum.ofRoots hi.ambient hg hs
    let X := Pullback A.projection C.projection
    (∀ r, A.Symmetric r → ∃ ϖ, A.SharedUniformizer r ϖ) →
    ∃ (m : X →ₜ* D.DoubleCover) (α : ↥(rootFinset K j) → Kˣ → ℂˣ) (δ : GenuineCharacter A.inl)
      (s : Lie.AffinePoints S.toGrp F →ₜ* A.DoubleCover) (e : C.DoubleCover ≃ₜ* D.DoubleCover),
      IsOpenQuotientMap m ∧ (∀ x, D.projection (m x) = A.projection x.val.1) ∧
      (∀ x, m x = 1 ↔ ∃ ε, x.val = (A.inl ε, C.inl ε)) ∧
      A.IsUnramifiedChi α ∧ A.HasChiCharacter α δ ∧ (∀ u, A.projection (s u) = u ∧ δ.val (s u) = 1) ∧
      (∀ x : X, x.val.1 = s (C.projection x.val.2) → e x.val.2 = m x) ∧
      (∀ y, D.projection (e y) = C.projection y) ∧ (∀ ε, e (C.inl ε) = D.inl ε) ∧
      (∃ E : CoverDatum F K T ↥(rootFinset K (z ≫ i)), IsLeviWeightDatum i z a E) ∧
      ∀ E : CoverDatum F K T ↥(rootFinset K (z ≫ i)), IsLeviWeightDatum i z a E →
      ∃ (π : AdmissibleSet.Reduction C.toAdmissibleSet E.toAdmissibleSet)
        (g : C.DoubleCover →ₜ* E.DoubleCover) (l : C.DoubleCover →ₜ* E.LeviCover a),
        (∀ r, (π r).val = characterLattice.baseChangePullback F K t r.val) ∧
        C.IsReduction E (leviTorusMap j a) π ∧ C.IsReductionLift E (leviTorusMap j a) π g ∧
        (∀ y, (l y).val = (g y, leviInclusion j (C.projection y))) ∧
        (∀ ε, l (C.inl ε) = E.leviInl a ε) ∧
        (∃ β, E.IsChi β ∧ E.IsContinuous β) ∧
        ∀ β, E.IsChi β → E.IsContinuous β →
        ∃ (χ : splitCharacters F K S → Kˣ → ℂˣ) (θ₀ : GenuineCharacter E.inl)
          (θM : GenuineCharacter (E.leviInl a)) (θχ : GenuineCharacter D.inl),
          χ ∘ A.label = α ∧ χ ∘ C.label = π.inflate β ∧ D.IsChi (χ ∘ D.label) ∧ D.IsContinuous (χ ∘ D.label) ∧
          E.HasChiCharacter β θ₀ ∧ (∀ x, θM.val x = θ₀.val (E.leviToTorus a x)) ∧
          D.HasChiCharacter (χ ∘ D.label) θχ ∧
          (∀ x, θχ.val (m x) = δ.val x.val.1 * θM.val (l x.val.2)) ∧ (∀ y, θχ.val (e y) = θM.val (l y)) ∧
          ∀ (I : Type v) [Fintype I] (P : SplitPairing F K S I) [P.IsReduced] (b : P.Base),
          IsSplitPairingOf (j ≫ i) P →
          ∀ (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
            (q : W →ₜ* (K ≃ₐ[F] K)), Function.Surjective q →
          ∀ art : Subgroup W → W → Kˣ, D.IsArtinFamily q art →
          let ρ := torusAction F K S
          ∀ L₀ : ordinaryCocycles ρ q →* (Lie.AffinePoints S.toGrp F →ₜ* ℂˣ),
          IsOrdinaryTorusLLC ρ q L₀ → D.IsInductionCompatible q art L₀ →
          ∀ (L : MatrixLGroup W) (jG : SplitDual F K S →* ComplexGL L.n)
            (u : I → Multiplicative ℂ →* ComplexGL L.n) (σ : W → ComplexGL L.n),
          IsPinnedRealization P b q L jG u σ → ∀ V : D.TitsSystem,
          let classicalMap := IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K S)
            ρ q.toMonoidHom (weilChi q art χ) jG u σ
          ∃ H p f, V.IsCorrespondence q art L₀ H ∧ IsCanonicalEmbedding V P b q L jG u σ p f ∧
            (∃ c, classicalMap c) ∧ ∀ c, classicalMap c →
            ∃ ξ : TorusLHom q L S, HasWeilMatrix q L jG ξ c ∧ Function.Injective ξ ∧
              ∀ θ' : Lie.AffinePoints S.toGrp F →ₜ* ℂˣ,
              (∃ r, L₀ r = θ') ∧ ∀ r, L₀ r = θ' →
              ∃ (θ : GenuineCharacter D.inl) (ψ : ParameterLift (V.cocycle p) q),
                (∀ y, θ.val y = θχ.val y * θ' (D.projection y)) ∧
                (∀ y, θ.val (e y) = θM.val (l y) * θ' (C.projection y)) ∧
                H p θ = Quot.mk _ ψ ∧ ∀ w,
                  ξ (weilPoint 1 q (r.val w) w) = f (weilPoint (V.cocycle p) q (ψ.val w).left w)

end Langlands.Endoscopy.Cover
