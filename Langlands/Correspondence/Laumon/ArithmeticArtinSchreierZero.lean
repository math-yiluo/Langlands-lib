import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Henniart.Laumon

local notation "Specₖ[" k "]" => Spec (CommRingCat.of k)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] (k : Type u) [Field k] [Fintype k]

local notation "A" => AffineSpace PUnit (Spec (CommRingCat.of k))
local notation "AS" => AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)

private theorem artinSchreierCoverTrivialization
    [Invertible (Fintype.card k : MonObj.Γ Λ)] (ψ : AddChar k (MonObj.Γ Λ)) :
    Nonempty ((CondensedRing.upperStar Λ AS).obj (condensedArtinSchreierSheaf Λ k ψ) ≅
      Mod.regular (condensedRingObj Λ A)) := by
  exact ⟨@asIso _ _ _ _ _ (condensedArtinSchreierProjector_evaluation Λ k ψ)⟩

private theorem pullbackRegularOfFactor
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hh : h = f ≫ g)
    (M : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z))
    (e : (CondensedRing.upperStar Λ g).obj M ≅ Mod.regular (condensedRingObj Λ Y)) :
    Nonempty ((CondensedRing.upperStar Λ h).obj M ≅ Mod.regular (condensedRingObj Λ X)) := by
  subst h
  exact ⟨(CondensedRing.upperStarComp Λ f g).app M ≪≫
    (CondensedRing.upperStar Λ f).mapIso e ≪≫
    (Functor.Monoidal.εIso (CondensedRing.upperStar Λ f)).symm⟩

private theorem artinSchreierZeroFactor {X : Scheme.{u}} (π : X ⟶ Specₖ[k]) :
    AffineSpace.homOfVector π (fun _ : PUnit ↦ (0 : Γ(X, ⊤))) =
      (π ≫ AffineSpace.zeroSection PUnit Specₖ[k]) ≫ AS := by
  rw [Category.assoc, Etale.zeroSection_comp_artinSchreierMap,
    AffineSpace.zeroSection, AffineSpace.comp_homOfVector, Category.comp_id]
  congr 1
  ext
  simp

/-- The Artin–Schreier eigensheaf of the zero function is trivial over the base field.
The zero section lifts through the Artin–Schreier covering, and evaluation on that lift
identifies the character summand with the regular module. -/
theorem nonempty_iso_condensedArtinSchreierSheafOf_zero
    [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (X : Scheme.{u}) [X.Over Specₖ[k]] (ψ : AddChar k (MonObj.Γ Λ)) :
    Nonempty (condensedArtinSchreierSheafOf Λ k X ψ 0 ≅
      Mod.regular (condensedRingObj Λ X)) := by
  obtain ⟨e⟩ := artinSchreierCoverTrivialization Λ k ψ
  exact pullbackRegularOfFactor Λ _ AS _ (artinSchreierZeroFactor k (X ↘ Specₖ[k]))
    (condensedArtinSchreierSheaf Λ k ψ) e

end Langlands.Henniart.Laumon
