import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts

/-!
# The Artin–Schreier sheaf of the zero function

For a finite field `k`, a commutative condensed ring object `Λ` in which `card k` is invertible,
a character `ψ : k → Γ(Λ)` and a scheme `X` over `k`, the condensed Artin–Schreier sheaf
`Lψ(0)` of the zero function on `X` (weil-conjectures' `condensedArtinSchreierSheafOf`) is
isomorphic to the monoidal unit. This is the rigidification of the Artin–Schreier sheaf at the
origin (Laumon 1987, (1.1.3.1), p. 139): the zero section of `𝔸¹_k` lifts along the Lang
covering `u ↦ u^q − u`, and the pullback of `Lψ` to the covering is trivial.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k]

/-- The zero section of `𝔸¹_X` followed by the Artin–Schreier map `u ↦ u^q − u` of `𝔸¹_k`,
`q = card k`, is the zero section: `0^q − 0 = 0`. -/
theorem homOfVector_zero_comp_artinSchreierMap {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    AffineSpace.homOfVector f (fun _ : PUnit.{u + 1} ↦ 0) ≫
        AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) (Fintype.card k) =
      AffineSpace.homOfVector f (fun _ ↦ 0) := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · simp
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.artinSchreierMap_appTop_coord, map_sub, map_pow,
      AffineSpace.homOfVector_appTop_coord, zero_pow Fintype.card_ne_zero, sub_zero]

/-- The pullback of the condensed Artin–Schreier sheaf `Lψ` along the Artin–Schreier map
`u ↦ u^q − u` of `𝔸¹_k` is the unit: the counit comparison of weil-conjectures'
`condensedArtinSchreierProjector_evaluation` is an isomorphism onto the regular module, which
is the unit. -/
def condensedArtinSchreierSheafPullbackIso [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (MonObj.Γ Λ)) :
    (CondensedRing.upperStar Λ
        (AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) (Fintype.card k))).obj
        (condensedArtinSchreierSheaf Λ k ψ) ≅ 𝟙_ _ :=
  @asIso _ _ _ _ _ (condensedArtinSchreierProjector_evaluation Λ k ψ)

/-- The Artin–Schreier sheaf of the zero function on `X` is the pullback of `Lψ` along the zero
section of `𝔸¹_X` followed by the Artin–Schreier map, by
`homOfVector_zero_comp_artinSchreierMap`. -/
def condensedArtinSchreierSheafOfZeroEqIso (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (ψ : AddChar k (MonObj.Γ Λ)) :
    condensedArtinSchreierSheafOf Λ k X ψ 0 ≅
      (CondensedRing.upperStar Λ (AffineSpace.homOfVector (X ↘ Spec (.of k))
          (fun _ : PUnit.{u + 1} ↦ (0 : Γ(X, ⊤))) ≫
        AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) (Fintype.card k))).obj
        (condensedArtinSchreierSheaf Λ k ψ) :=
  eqToIso (congrArg (fun t ↦ (CondensedRing.upperStar Λ t).obj
      (condensedArtinSchreierSheaf Λ k ψ)) (homOfVector_zero_comp_artinSchreierMap k _).symm)

/-- **Rigidification of the Artin–Schreier sheaf at the origin** (Laumon (1.1.3.1), p. 139):
for every scheme `X` over the finite field `k`, the condensed Artin–Schreier sheaf `Lψ(0)` of the
zero function on `X` is isomorphic to the monoidal unit. -/
def condensedArtinSchreierSheafOfZeroIso [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (ψ : AddChar k (MonObj.Γ Λ)) :
    condensedArtinSchreierSheafOf Λ k X ψ 0 ≅ 𝟙_ _ :=
  condensedArtinSchreierSheafOfZeroEqIso Λ k X ψ ≪≫
    (CondensedRing.upperStarComp Λ _ _).app _ ≪≫
    (CondensedRing.upperStar Λ _).mapIso (condensedArtinSchreierSheafPullbackIso Λ k ψ) ≪≫
    (Functor.Monoidal.εIso (CondensedRing.upperStar Λ _)).symm

end Langlands.Henniart.Laumon
