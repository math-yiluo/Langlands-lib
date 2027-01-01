import Langlands.Endoscopy.Cover.GenuineCorrespondence

/-! # Signed covers and genuine characters over local fields of arbitrary characteristic -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor

universe u v w

/-- The signed quotient is a topological double cover in arbitrary characteristic. -/
def DoubleCoverAnyCharStatement : Prop :=
  ∀ (k L : Type u) [NontriviallyNormedField k] [LocallyCompactSpace k]
    [NormedField L] [NormedAlgebra k L] [FiniteDimensional k L] [IsGalois k L]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (_ : IsTorus S.toGrp)
    (_ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj S).toGrp)
    (A : Type v) [Finite A] (B : CoverDatum k L S A), B.IsDoubleCover

/-- Descent and twisting of characters in arbitrary characteristic. -/
def AdmissibleCharacterAnyCharStatement : Prop :=
  ∀ (k L : Type u) [NontriviallyNormedField k] [LocallyCompactSpace k]
    [NormedField L] [NormedAlgebra k L] [FiniteDimensional k L] [IsGalois k L]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (_ : IsTorus S.toGrp)
    (_ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj S).toGrp)
    (A : Type v) [Finite A] (B : CoverDatum k L S A), B.CharacterFormulas

/-- Existence of χ-data and the genuine correspondence under the ordinary normalizations. -/
def GenuineCorrespondenceAnyCharStatement : Prop :=
  ∀ (F K : Type u) [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
    (_ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (R : Type v) [Finite R] (D : CoverDatum F K T R),
    (∃ χ, D.IsChi χ ∧ D.IsContinuous χ) ∧
    ∀ (W : Type w) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
      (art : Subgroup W → W → Kˣ) (_ : D.IsArtinFamily q art)
      (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (_ : IsOrdinaryTorusLLC (torusAction F K T) q L) (_ : D.IsInductionCompatible q art L),
      D.ZetaCompatibility q art L ∧ ∀ P : D.TitsSystem,
        ∃! E, P.IsCorrespondence q art L E

/-- Signed covers and genuine characters over local fields of arbitrary characteristic. -/
def SignedLocalInputsStatement : Prop :=
  DoubleCoverAnyCharStatement.{u,v} ∧
  AdmissibleCharacterAnyCharStatement.{u,v} ∧
  GenuineCorrespondenceAnyCharStatement.{u,v,w}

end Langlands.Endoscopy.Cover
