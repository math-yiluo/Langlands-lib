import Langlands.AbelianScheme.ArtinianHodgeExact
import Langlands.AbelianScheme.ArtinianHodgeMorphismLifting
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarClosedForms
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Scalar extension of degree-one de Rham cohomology of Artinian abelian schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left) [Finite U.I₀]
  (T : Type u) [CommRing T] [Algebra R T] [IsLocalRing T] [IsArtinianRing T]

private abbrev scalarB := (baseChange (scalarBaseMap (R := R) T)).obj B
local notation "f'" => scalarStructure B.X.hom T
local notation "U'" => scalarAffineCover B.X.hom T U

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [IsLocalRing T] [IsArtinianRing T] in
private lemma scalarHodge_left_commutes :
    (scalarDeRhamH1Map B.X.hom T U).comp ((closedFormClass B.X.hom U).baseChange T) =
      (closedFormClass f' U').comp (scalarClosedFormsMap B.X.hom T U) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul t z => simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      scalarDeRhamH1Map_tmul, scalarClosedFormsMap_tmul, map_smul, scalarPullbackH1_closedFormClass]
  | add z w hz hw => simp only [map_add] at *; rw [hz, hw]

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [IsLocalRing T] [IsArtinianRing T] in
private lemma scalarHodge_right_commutes :
    (toStructureH1 f' U').comp (scalarDeRhamH1Map B.X.hom T U) =
      (scalarStructureH1Map B.X.hom T U).comp ((toStructureH1 B.X.hom U).baseChange T) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul t z => simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      scalarDeRhamH1Map_tmul, scalarStructureH1Map_tmul, map_smul, scalarPullbackH1_toStructure]
  | add z w hz hw => simp only [map_add] at *; rw [hz, hw]

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private lemma artinianHodge_function_exact :
    Function.Exact (closedFormClass B.X.hom U) (toStructureH1 B.X.hom U) := by
  rw [LinearMap.exact_iff, ker_toStructureH1]
  rfl

/-- The degree-one scalar comparison for an abelian scheme on a finite
inversion-compatible affine cover is bijective. -/
theorem scalarDeRhamH1Map_bijective_of_inversion_cover
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
    (hInv : Function.Involutive β) : Function.Bijective (scalarDeRhamH1Map B.X.hom T U) := by
  let B' := scalarB B T
  let V := U'
  let : Algebra ℚ T := ((algebraMap R T).comp (algebraMap ℚ R)).toAlgebra
  let : IsIso B.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  let : IsIso (scalarStructure B.X.hom T).appTop :=
    Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ _
      (show Smooth B'.X.hom from inferInstance) (show IsProper B'.X.hom from inferInstance)
      (show GeometricallyConnected B'.X.hom from inferInstance) ⊤
  obtain ⟨κ, hκ, frame, hframe⟩ := exists_hodgeFrame_closed B U
  let := hκ
  let C := closedFormBasisOfFrame B.X.hom U frame hframe
  let l := scalarClosedFormsMap B.X.hom T U
  let r := scalarStructureH1Map B.X.hom T U
  let m := scalarDeRhamH1Map B.X.hom T U
  have hl : Function.Bijective l := by
    rw [show l = scalarClosedFormsMap B.X.hom T U from rfl, ← closedFormsScalarEquiv_toLinearMap _ _ _ C]
    exact (closedFormsScalarEquiv B.X.hom T U C).bijective
  have hr : Function.Bijective r := by
    let e := structureH1ScalarEquivOnInversionCover (B := B) (U := U) (T := T)
      (β := β) (hβ := hβ) (hInv := hInv)
    have he : e.toLinearMap = r := structureH1ScalarEquivOnInversionCover_toLinearMap
      (B := B) (U := U) (T := T) (β := β) (hβ := hβ) (hInv := hInv)
    rw [← he]
    exact e.bijective
  let i := (closedFormClass B.X.hom U).baseChange T
  let p := (toStructureH1 B.X.hom U).baseChange T
  let j := closedFormClass B'.X.hom V
  let q := toStructureH1 B'.X.hom V
  have hex : Function.Exact i p := lTensor_exact T (artinianHodge_function_exact B U)
    (artinianHodgeExact R B U).2.1
  have hp : Function.Surjective p := LinearMap.baseChange_surjective T (artinianHodgeExact R B U).2.1
  have hex' : Function.Exact j q := artinianHodge_function_exact B' V
  have hj : Function.Injective j := (artinianHodgeExact T B' V).1
  have hleft (z) : m (i z) = j (l z) := LinearMap.congr_fun (scalarHodge_left_commutes B U T) z
  have hright (z) : q (m z) = r (p z) := LinearMap.congr_fun (scalarHodge_right_commutes B U T) z
  refine ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun z hz => ?_) bot_le
    have hmz : m z = 0 := hz
    have hpz : p z = 0 := hr.1 (by rw [← hright, hmz, map_zero, map_zero])
    obtain ⟨w, rfl⟩ := (hex z).mp hpz
    have hw : w = 0 := hl.1 (by
      apply hj
      rw [← hleft, hmz, map_zero, map_zero])
    change i w = 0
    rw [hw, map_zero]
  · intro y
    obtain ⟨w, hw⟩ := hr.2 (q y)
    obtain ⟨z, hz⟩ := hp w
    have hq : q (y - m z) = 0 := by rw [map_sub, hright, hz, hw, sub_self]
    obtain ⟨v, hv⟩ := (hex' (y - m z)).mp hq
    obtain ⟨u, hu⟩ := hl.2 v
    refine ⟨i u + z, ?_⟩
    change m (i u + z) = y
    rw [map_add, hleft, hu, hv, sub_add_cancel]

/-- The identified base change on degree-one de Rham cohomology. Its linear
map is the scalar comparison defined on the actual cocycles. -/
def deRhamH1ScalarEquivOfInversionCover
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
    (hInv : Function.Involutive β) : T ⊗[R] H1 B.X.hom U ≃ₗ[T] H1 f' U' :=
  LinearEquiv.ofBijective _ (scalarDeRhamH1Map_bijective_of_inversion_cover B U T β hβ hInv)

end Langlands.AbelianScheme
