import Langlands.Correspondence.Laumon.ArtinSchreierTraceBaseChange
import Langlands.Correspondence.Laumon.FourierFiniteBaseChange

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local irreducible] condensedArtinSchreierSheaf

namespace Langlands.Henniart.Laumon

private def transportPullbackIso
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    {E : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj R Y)}
    {F : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj R X)}
    (e : (CondensedRing.upperStar R f).obj E ≅ F) :
    (CondensedRing.upperStar R g).obj E ≅ F :=
  (CondensedRing.upperStarEqToIso R h.symm).app E ≪≫ e

/-- Finite extension of constants commutes with the arithmetic Fourier transform after
composition of the character with the field trace. -/
theorem fourierCommutesWithFiniteBaseChange : FourierCommutesWithFiniteBaseChangeStatement.{u} := by
  intro k k₁ _ _ _ _ _ ℓ _ _ _ ψ
  refine ⟨fourierFiniteBaseChangeOfArtinSchreierIso k k₁ ℓ ψ
    (ψ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom) ?_⟩
  refine transportPullbackIso (Profinite.padicAlgClRingObj.{u} ℓ)
    (f := AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁)))) ?_
    (artinSchreierTraceBaseChangeIso k k₁ ℓ ψ)
  rfl

end Langlands.Henniart.Laumon
