import Langlands.AbelianScheme.ArtinianDeRhamQuotient
import Langlands.AbelianScheme.ArtinianDeRhamRationalPullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamReductionNaturality

/-! # Preservation of the reduced Hodge step -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option autoImplicit false

namespace Langlands.AbelianScheme

private lemma deRhamRefinement_reflectsHodge
    {S : Type u} [CommRing S] (A : AbelianScheme (Spec (CommRingCat.of S)))
    (U V : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀] [Finite V.I₀]
    (α : U.I₀ → V.I₀) (hα : ∀ i, coverOpens U i ≤ (𝟙 A.X.left) ⁻¹ᵁ coverOpens V (α i))
    (z : H1 A.X.hom V)
    (hz : schemePullbackH1 (𝟙 A.X.left) (Category.id_comp A.X.hom) α hα z ∈ hodgeF1 A.X.hom U) :
    z ∈ hodgeF1 A.X.hom V := by
  rw [← ker_toStructureH1] at hz ⊢
  have h := deRhamRefinement_structure A U V α hα z
  change toStructureH1 A.X.hom U _ = 0 at hz
  change toStructureH1 A.X.hom V z = 0
  rw [hz, map_zero] at h
  exact (structureH1Equiv A.X.hom V).injective (h.symm.trans (map_zero _).symm)

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥) {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "T" => R ⧸ I
local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
local notation "U₀" => scalarAffineCover A.X.hom T U
local notation "V₀" => scalarAffineCover B.X.hom T V

variable (a : quotientBaseChange I A ⟶ quotientBaseChange I B)

set_option maxHeartbeats 2000000 in
omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private lemma scalarPullbackH1_compatible (E : CompatibleDeRhamCharts a U V) (z : H1 B.X.hom V) :
    scalarPullbackH1 A.X.hom T U (E.pullbackH1 hI z) =
      schemePullbackH1 (U := U₀) (V := V₀) (hom a) (groupHom a).hom.hom.w E.index
        (quotientCovers_compatible (f := A.X.hom) (g := B.X.hom) (U := U) (V := V)
          I (hom a) E.index E.le_preimage)
        (scalarPullbackH1 B.X.hom T V z) :=
  scalarPullbackH1_reducedSchemePullbackH1 (f := A.X.hom) (g := B.X.hom) (U := U) (V := V) I hI
    (hom a) (groupHom a).hom.hom.w E.index E.le_preimage z

set_option maxHeartbeats 1800000 in
/-- If a class reduces into the Hodge step on the target, its corrected
pullback by any reduced abelian homomorphism reduces into the Hodge step on the source. -/
theorem deRhamPullbackH1_maps_reducedHodge (z : H1 B.X.hom V)
    (hz : scalarPullbackH1 B.X.hom T V z ∈ hodgeF1 (scalarStructure B.X.hom T) V₀) :
    scalarPullbackH1 A.X.hom T U (deRhamPullbackH1 (A := A) (B := B) hI U V a z) ∈ hodgeF1 (scalarStructure A.X.hom T) U₀ := by
  let : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  let E := Classical.choice (nonempty_reducedChartRefinement A.X.hom I hI
    (hom a ≫ quotientReductionMap B.X.hom I) U V)
  let s := CompatibleDeRhamCharts.ofRefinement (A := A) (U := E.cover) (V := U) (I := I)
    E.sourceIndex E.sourceLE
  let t : CompatibleDeRhamCharts a E.cover V := ⟨E.targetIndex, E.targetLE⟩
  have hp : s.pullbackH1 hI (deRhamPullbackH1 (A := A) (B := B) hI U V a z) = t.pullbackH1 hI z :=
    DFunLike.congr_fun (deRhamPullbackH1_on_refinement (A := A) (B := B) (I := I) hI U V a E) z
  have ht := scalarPullbackH1_compatible (A := A) (B := B) hI E.cover V a t z
  have hs := scalarPullbackH1_compatible (A := A) (B := A) hI E.cover U (𝟙 A₀) s (deRhamPullbackH1 (A := A) (B := B) hI U V a z)
  rw [hp] at hs
  have hm : scalarPullbackH1 A.X.hom T E.cover (t.pullbackH1 hI z) ∈
      hodgeF1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T E.cover) := by
    rw [ht]
    exact schemePullbackH1_maps_hodgeF1 _ _ _ _ hz
  have hn : schemePullbackH1 (U := scalarAffineCover A.X.hom T E.cover) (V := U₀)
      (hom (𝟙 A₀)) (groupHom (𝟙 A₀)).hom.hom.w s.index
      (quotientCovers_compatible (f := A.X.hom) (g := A.X.hom) (U := E.cover) (V := U)
        I (hom (𝟙 A₀)) s.index s.le_preimage)
      (scalarPullbackH1 A.X.hom T U (deRhamPullbackH1 (A := A) (B := B) hI U V a z)) ∈
        hodgeF1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T E.cover) := hs.symm ▸ hm
  have reflect (m : (A₀).X.left ⟶ (A₀).X.left) (hm : m = 𝟙 (A₀).X.left) (hw : m ≫ (scalarStructure A.X.hom T) = (scalarStructure A.X.hom T))
      (hd : ∀ i, coverOpens (scalarAffineCover A.X.hom T E.cover) i ≤ m ⁻¹ᵁ coverOpens U₀ (s.index i))
      (x : H1 (scalarStructure A.X.hom T) U₀)
      (hx : schemePullbackH1 (U := scalarAffineCover A.X.hom T E.cover) (V := U₀) m hw s.index hd x ∈
        hodgeF1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T E.cover)) : x ∈ hodgeF1 (scalarStructure A.X.hom T) U₀ := by
    subst m
    exact deRhamRefinement_reflectsHodge A₀ (scalarAffineCover A.X.hom T E.cover) U₀ s.index hd x hx
  exact reflect _ (hom_id A₀) _ _ _ hn

/-- The rational corrected pullback preserves the reduced Hodge step. -/
theorem deRhamRationalPullback_maps_reducedHodge (a : Hom0 A₀ B₀) (z : H1 B.X.hom V)
    (hz : scalarPullbackH1 B.X.hom T V z ∈ hodgeF1 (scalarStructure B.X.hom T) V₀) :
    scalarPullbackH1 A.X.hom T U (deRhamRationalPullback hI U V a z) ∈
      hodgeF1 (scalarStructure A.X.hom T) U₀ := by
  let F := hodgeF1 (scalarStructure A.X.hom T) U₀
  induction a using TensorProduct.inductionOn with
  | tmul q a =>
    have ha := deRhamPullbackH1_maps_reducedHodge (A := A) (B := B) hI U V a z hz
    rw [deRhamRationalPullback_tmul, LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul R q, map_smulₛₗ]
    exact F.smul_mem _ ha
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact F.add_mem ha hb

variable (βA : U.I₀ → U.I₀)
  (hβA : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (βA i))
  (hInvA : Function.Involutive βA)
  (βB : V.I₀ → V.I₀)
  (hβB : ∀ i, coverOpens V i ≤ ι[B.X].left ⁻¹ᵁ coverOpens V (βB i))
  (hInvB : Function.Involutive βB)

include hβA hInvA hβB hInvB in
/-- The corrected rational pullback preserves the preimages of the two
reduced Hodge steps on inversion-compatible covers. -/
theorem deRhamRationalPullback_maps_hodge_sup (a : Hom0 A₀ B₀) (z : H1 B.X.hom V)
    (hz : z ∈ hodgeF1 B.X.hom V ⊔ I • (⊤ : Submodule R (H1 B.X.hom V))) :
    deRhamRationalPullback hI U V a z ∈ hodgeF1 A.X.hom U ⊔ I • (⊤ : Submodule R (H1 A.X.hom U)) := by
  have hb := (quotientPullbackH1_mem_hodge_iff B V I hI βB hβB hInvB z).mpr hz
  exact (quotientPullbackH1_mem_hodge_iff A U I hI βA hβA hInvA _).mp
    (deRhamRationalPullback_maps_reducedHodge hI U V a z hb)

end Langlands.AbelianScheme
