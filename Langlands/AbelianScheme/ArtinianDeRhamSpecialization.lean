import Langlands.AbelianScheme.ArtinianDeRhamPullback
import Langlands.AbelianScheme.ArtinianDeRhamQuotient
import Langlands.AlgebraicGeometry.AffineCechDeRhamReductionNaturality

/-! # Specialization of degree-one pullback on finite affine covers -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]
  (a : quotientBaseChange I A ⟶ quotientBaseChange I B)

local notation "T" => R ⧸ I
local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
local notation "U₀" => scalarAffineCover A.X.hom T U
local notation "V₀" => scalarAffineCover B.X.hom T V

private abbrev AffineRefinement :=
  ReducedChartRefinement A.X.hom I (hom a ≫ quotientReductionMap B.X.hom I) U V

variable (E : AffineRefinement U V a)

private abbrev sourceCharts : CompatibleDeRhamCharts (𝟙 A₀) E.cover U :=
  CompatibleDeRhamCharts.ofRefinement E.sourceIndex E.sourceLE

private abbrev targetCharts : CompatibleDeRhamCharts a E.cover V :=
  ⟨E.targetIndex, E.targetLE⟩

private abbrev sourceRestrict : H1 (scalarStructure A.X.hom T) U₀ →ₗ[T]
    H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T E.cover) :=
  schemePullbackH1 (hom (𝟙 A₀)) (groupHom (𝟙 A₀)).hom.hom.w E.sourceIndex
    (quotientCovers_compatible (f := A.X.hom) (g := A.X.hom) (U := E.cover) (V := U)
      I (hom (𝟙 A₀)) E.sourceIndex (sourceCharts U V a E).le_preimage)

private abbrev targetPullback : H1 (scalarStructure B.X.hom T) V₀ →ₗ[T]
    H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T E.cover) :=
  schemePullbackH1 (hom a) (groupHom a).hom.hom.w E.targetIndex
    (quotientCovers_compatible (f := A.X.hom) (g := B.X.hom) (U := E.cover) (V := V)
      I (hom a) E.targetIndex E.targetLE)

omit [IsLocalRing R] [Finite V.I₀] in
private lemma sourceRestrict_bijective : Function.Bijective (sourceRestrict U V a E) := by
  have aux (m : (A₀).X.left ⟶ (A₀).X.left) (hm : m = 𝟙 (A₀).X.left) (hw : m ≫ (A₀).X.hom = (A₀).X.hom)
      (hc : ∀ i, coverOpens (scalarAffineCover A.X.hom T E.cover) i ≤ m ⁻¹ᵁ coverOpens U₀ (E.sourceIndex i)) :
      Function.Bijective (schemePullbackH1 (U := scalarAffineCover A.X.hom T E.cover) (V := U₀)
        m hw E.sourceIndex hc) := by
    subst m
    exact deRhamRefinement_bijective A₀ (scalarAffineCover A.X.hom T E.cover) U₀ E.sourceIndex hc
  exact aux _ (hom_id A₀) _ _

private def sourceEquiv : H1 (scalarStructure A.X.hom T) U₀ ≃ₗ[T]
    H1 (scalarStructure A.X.hom T) (scalarAffineCover A.X.hom T E.cover) :=
  LinearEquiv.ofBijective (sourceRestrict U V a E) (sourceRestrict_bijective U V a E)

private def affineRefinement : AffineRefinement U V a := by
  let : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  exact Classical.choice (nonempty_reducedChartRefinement A.X.hom I hI _ U V)

/-- On the actual quotient schemes, pull back along the reduced morphism on a
compatible affine refinement and use the inverse source refinement map. -/
def specializedDeRhamPullbackH1 : H1 (scalarStructure B.X.hom T) V₀ →ₗ[T]
    H1 (scalarStructure A.X.hom T) U₀ :=
  let E := affineRefinement hI U V a
  (sourceEquiv U V a E).symm.toLinearMap.comp (targetPullback U V a E)

/-- Specialization of the corrected map on arbitrary finite covers is the ordinary
pullback on the quotient schemes, computed on a compatible refinement. -/
theorem scalarPullbackH1_deRhamPullbackH1 (z : H1 B.X.hom V) :
    scalarPullbackH1 A.X.hom T U (deRhamPullbackH1 hI U V a z) =
      specializedDeRhamPullbackH1 hI U V a (scalarPullbackH1 B.X.hom T V z) := by
  let E := affineRefinement hI U V a
  let s := sourceCharts U V a E
  let t := targetCharts U V a E
  let p := deRhamPullbackH1 hI U V a
  have hp : s.pullbackH1 hI (p z) = t.pullbackH1 hI z :=
    LinearMap.congr_fun (deRhamPullbackH1_on_refinement hI U V a E) z
  have hs : scalarPullbackH1 A.X.hom T E.cover (s.pullbackH1 hI (p z)) =
      sourceRestrict U V a E (scalarPullbackH1 A.X.hom T U (p z)) :=
    scalarPullbackH1_reducedSchemePullbackH1 (f := A.X.hom) (g := A.X.hom) (U := E.cover) (V := U)
      I hI (hom (𝟙 A₀)) (groupHom (𝟙 A₀)).hom.hom.w s.index s.le_preimage (p z)
  have ht : scalarPullbackH1 A.X.hom T E.cover (t.pullbackH1 hI z) =
      targetPullback U V a E (scalarPullbackH1 B.X.hom T V z) :=
    scalarPullbackH1_reducedSchemePullbackH1 (f := A.X.hom) (g := B.X.hom) (U := E.cover) (V := V)
      I hI (hom a) (groupHom a).hom.hom.w t.index t.le_preimage z
  apply (sourceEquiv U V a E).injective
  change sourceRestrict U V a E (scalarPullbackH1 A.X.hom T U (p z)) =
    sourceEquiv U V a E ((sourceEquiv U V a E).symm
      (targetPullback U V a E (scalarPullbackH1 B.X.hom T V z)))
  rw [LinearEquiv.apply_symm_apply, ← hs, hp, ht]

variable (A) in
include hI in
/-- The scalar comparison on any finite affine cover for a square-zero
quotient is bijective. The original cover refines its doubling by inversion. -/
theorem scalarDeRhamH1Map_bijective_of_squareZero :
    Function.Bijective (scalarDeRhamH1Map A.X.hom T U) := by
  let W := inversionCover A U
  let α := inversionOriginalChart A U
  have hα (i : U.I₀) : coverOpens U i ≤ coverOpens W (α i) := le_rfl
  let s : CompatibleDeRhamCharts (𝟙 A₀) U W := CompatibleDeRhamCharts.ofRefinement α hα
  let E : AffineRefinement W W (𝟙 A₀) := ⟨U, α, hα, α, s.le_preimage⟩
  let r := LinearEquiv.ofBijective (s.pullbackH1 hI)
    (CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective hI α hα)
  let r₀ := sourceEquiv W W (𝟙 A₀) E
  let e := deRhamH1ScalarEquivOfInversionCover A W T (swapChart U ι[A.X].left)
    (doubledCover_le_preimage U _ (inversion_left_sq A)) (swapChart_swapChart U _)
  let rT := r.baseChange R T
  have ht (z : T ⊗[R] H1 A.X.hom W) :
      scalarDeRhamH1Map A.X.hom T U (rT z) = r₀ (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul t z =>
      change scalarDeRhamH1Map A.X.hom T U (t ⊗ₜ[R] s.pullbackH1 hI z) =
        r₀ (scalarDeRhamH1Map A.X.hom T W (t ⊗ₜ[R] z))
      rw [scalarDeRhamH1Map_tmul, scalarDeRhamH1Map_tmul, map_smul]
      congr 1
      exact scalarPullbackH1_reducedSchemePullbackH1 (f := A.X.hom) (g := A.X.hom)
        (U := U) (V := W) I hI (hom (𝟙 A₀)) (groupHom (𝟙 A₀)).hom.hom.w α s.le_preimage z
    | add z w hz hw => simp only [map_add, hz, hw]
  let c := rT.symm.trans (e.trans r₀)
  have hc : scalarDeRhamH1Map A.X.hom T U = c.toLinearMap := by
    apply LinearMap.ext
    intro z
    change scalarDeRhamH1Map A.X.hom T U z = r₀ (e (rT.symm z))
    rw [← ht, LinearEquiv.apply_symm_apply]
  exact hc.symm ▸ c.bijective

variable (A) in
/-- Extension of scalars to the square-zero quotient identifies the actual
degree-one modules of the two covers. -/
def deRhamH1QuotientEquiv : T ⊗[R] H1 A.X.hom U ≃ₗ[T] H1 (scalarStructure A.X.hom T) U₀ :=
  LinearEquiv.ofBijective (scalarDeRhamH1Map A.X.hom T U)
    (scalarDeRhamH1Map_bijective_of_squareZero hI A U)

variable (A) in
@[simp]
theorem deRhamH1QuotientEquiv_one_tmul (z : H1 A.X.hom U) :
    deRhamH1QuotientEquiv hI A U ((1 : T) ⊗ₜ[R] z) = scalarPullbackH1 A.X.hom T U z := by
  change scalarDeRhamH1Map A.X.hom T U ((1 : T) ⊗ₜ[R] z) = _
  rw [scalarDeRhamH1Map_tmul, one_smul]

variable (A) in
include hI in
/-- Every quotient de Rham class has a preimage on the thicker scheme. -/
theorem scalarPullbackH1_surjective_of_squareZero : Function.Surjective (scalarPullbackH1 A.X.hom T U) := by
  intro y
  obtain ⟨x, hx⟩ := (deRhamH1QuotientEquiv hI A U).surjective y
  obtain ⟨z, rfl⟩ := Langlands.Algebra.IdealTensorRelation.exists_eq_one_tmul I x
  exact ⟨z, (deRhamH1QuotientEquiv_one_tmul hI A U z).symm.trans hx⟩

end Langlands.AbelianScheme
