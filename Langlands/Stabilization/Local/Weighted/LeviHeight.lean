import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel

/-! # Projection of realized twisted heights from a Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M} (L : LeviCoordinates θ τ)

/-- Restriction respects the twist because inner automorphisms fix characters. -/
def leviFixedCharacter (χ : FixedCharacter θ) : FixedCharacter τ :=
  ⟨characterRestrict (L.levi ≫ L.incl) χ.val, by
    have hχ : θ.hom ≫ χ.val.toMul = χ.val.toMul := congrArg Additive.toMul χ.property
    apply Additive.toMul.injective
    rw [characterRestrict_apply, characterRestrict_apply, ← Category.assoc, L.twist]
    simp only [adjointAt, Iso.trans_hom, Category.assoc, rationalCharacters.comp_innerIso_hom, hχ]⟩

/-- Linear part of the map on height torsors. Its image is in the group of
realized ambient heights by applying the Levi homomorphism on rational points. -/
def leviHeightLinear : HeightImage τ →+ HeightImage θ where
  toFun a := ⟨fun χ => a.val (leviFixedCharacter L χ), by
    obtain ⟨m, hm⟩ := a.property
    refine ⟨Additive.ofMul (L.chart.i m.toMul), ?_⟩
    rw [← hm, L.points]
    funext χ
    exact (localHeight_restrict (L.levi ≫ L.incl) m.toMul χ.val).symm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The affine projection includes the height of the image of the Levi origin. -/
def leviHeight (a : HeightImage τ) : HeightImage θ :=
  leviHeightLinear L a + (twistedHeight θ).height L.z

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.leviHeight
