import Langlands.Endoscopy.Cover.Levi.StabilizerArtin

/-! # Stabilizer norms and quadratic transfer from orbit evaluations -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Abelianization in the fixed units, with the kernel taken in the Weil subgroup. -/
structure IsStabilizerAbelianization {F K : Type u} [Field F] [Field K] [Algebra F K]
    [TopologicalSpace K] {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ) : Prop where
  surjective : IsStabilizerSurjective q art
  fixed : ∀ (H : Subgroup Gal(K/F)) v, v ∈ H.comap q.toMonoidHom →
    ∀ s ∈ H, s (art (H.comap q.toMonoidHom) v : K) = art (H.comap q.toMonoidHom) v
  abelianization : ∀ H : Subgroup Gal(K/F), let A := H.comap q.toMonoidHom
    ∃ r : A →ₜ* Kˣ, (∀ v : A, r v = art A v) ∧
      r.toMonoidHom.ker = (commutator A).topologicalClosure

/-- On a common splitting field, evaluation on cocharacters forces the Artin
conditions and the field norm formula for every subgroup inclusion. -/
def StabilizerRelationsStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F] [NormedField K]
    [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ) (L : SplittingCorrespondence q),
    (∀ x y : Kˣ, (∀ χ : Kˣ →ₜ* ℂˣ, χ x = χ y) → x = y) →
    Function.Surjective q → IsStabilizerAbelianization q art →
    IsSplittingCorrespondence q L → IsOrbitNormalized q art L →
    IsStabilizerNorm q art ∧ ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))}
      {R : Type v} [Finite R] (D : CoverDatum F K T R), D.IsArtinFamily q art

end Langlands.Endoscopy.Cover
