import Langlands.Endoscopy.Cover.ChiDataComparison

/-! # Canonical embeddings and twists for maximal tori in arbitrary characteristic -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- The factor set for the pinned lifts of the relative Weyl elements. -/
def PinnedTitsProductAnyCharStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (I : Type v) [Fintype I] (P : SplitPairing F K T I) [P.IsReduced]
    (_ : IsSplitPairingOf i P) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
    (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n),
    IsPinnedRealization P b q L j x s → PinnedProductLaw P b q L j x s (CoverDatum.ofRoots hG hi hT)

/-- The canonical embedding, its twists and changes of pinning. -/
def CanonicalEmbeddingAnyCharStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (I : Type v) [Fintype I] (P : SplitPairing F K T I) [P.IsReduced]
    (_ : IsSplitPairingOf i P) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
    (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n),
    IsPinnedRealization P b q L j x s → ∀ C : (CoverDatum.ofRoots hG hi hT).TitsSystem,
      CanonicalEmbeddingLaw C P b q L j x s

/-- The twist by χ-data and its change by ζ-data in arbitrary characteristic. -/
def ChiDataComparisonAnyCharStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i) (_ : IsTorus T.toGrp)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (I : Type v) [Fintype I] (P : SplitPairing F K T I) [P.IsReduced]
    (_ : IsSplitPairingOf i P) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q) (art : Subgroup W → W → Kˣ)
    (L : MatrixLGroup W) (j : SplitDual F K T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n),
    let D := CoverDatum.ofRoots hG hi hT
    D.IsArtinFamily q art → IsPinnedRealization P b q L j x s → ∀ C : D.TitsSystem,
      (∃ p f, IsCanonicalEmbedding C P b q L j x s p f) ∧
      ∀ p f, IsCanonicalEmbedding C P b q L j x s p f → ChiComparisonLaw C P b q art L j x s p f

/-- Canonical embeddings and twists for maximal tori in arbitrary characteristic. -/
def SignedEmbeddingInputsStatement : Prop :=
  PinnedTitsProductAnyCharStatement.{u,v,w} ∧
  CanonicalEmbeddingAnyCharStatement.{u,v,w} ∧
  ChiDataComparisonAnyCharStatement.{u,v,w}

end Langlands.Endoscopy.Cover
