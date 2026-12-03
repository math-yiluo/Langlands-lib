import Langlands.AbelianScheme.ArtinianDeRhamRationalPullback
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarLocalLifts

/-! # Scalar naturality of corrected pullback on finite affine covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2800000

namespace Langlands.AbelianScheme

open ConnectedEtaleRationalHomDescent (hom_baseChangeSquareIso_fst hom_baseChange_map_fst)

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {I : Ideal R} {J : Ideal T} (hIJ : I ≤ J.comap (algebraMap R T))

local notation "s" => scalarBaseMap (R := R) T
local notation "q" => quotientBaseMap I
local notation "q'" => quotientBaseMap J

/-- The base map on spectra of quotients induced by the scalar map. -/
abbrev scalarQuotientBaseMap := Spec.map (CommRingCat.ofHom (Ideal.quotientMap J (algebraMap R T) hIJ))

local notation "μ" => scalarQuotientBaseMap hIJ

theorem scalarQuotient_comm : q' ≫ s = μ ≫ q := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

variable {A B : AbelianScheme (Spec (CommRingCat.of R))}

local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
set_option quotPrecheck false in
local notation "A'" => (baseChange s).obj A
set_option quotPrecheck false in
local notation "B'" => (baseChange s).obj B
local notation "A₀'" => quotientBaseChange J A'
local notation "B₀'" => quotientBaseChange J B'

/-- The comparison of reducing after scalar extension with scalar extension
of the reduction. -/
def scalarQuotientIso (X : AbelianScheme (Spec (CommRingCat.of R))) :
    quotientBaseChange J ((baseChange s).obj X) ≅ (baseChange μ).obj (quotientBaseChange I X) :=
  baseChangeSquareIso s q q' μ (scalarQuotient_comm hIJ) X

/-- Transport the pulled-back reduced abelian homomorphism to the reductions
of the scalar-extended schemes. -/
def scalarQuotientHom (a : A₀ ⟶ B₀) : A₀' ⟶ B₀' :=
  (scalarQuotientIso hIJ A).hom ≫ (baseChange μ).map a ≫ (scalarQuotientIso hIJ B).inv

/-- The same transport on rational Hom. -/
def scalarQuotientHom0 : Hom0 A₀ B₀ →ₗ[ℚ] Hom0 A₀' B₀' :=
  ((comp0 _ _ _).flip (homToHom0 (scalarQuotientIso hIJ B).inv)).comp
    ((comp0 _ _ _ (homToHom0 (scalarQuotientIso hIJ A).hom)).comp (rationalBaseChangeHom μ))

@[simp]
theorem scalarQuotientHom0_ofHom (a : A₀ ⟶ B₀) :
    scalarQuotientHom0 hIJ (homToHom0 a) = homToHom0 (scalarQuotientHom hIJ a) := by
  have ha : rationalBaseChangeHom μ (homToHom0 a) = homToHom0 ((baseChange μ).map a) :=
    rationalBaseChangeHom_ofHom μ a
  unfold scalarQuotientHom0 scalarQuotientHom
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, ha, comp0_homToHom0, Category.assoc]

private abbrev quotientProjection (X : AbelianScheme (Spec (CommRingCat.of R))) :
    quotientReduction (scalarStructure X.X.hom T) J ⟶ quotientReduction X.X.hom I :=
  hom (scalarQuotientIso hIJ X).hom ≫ pullback.fst (quotientBaseChange I X).X.hom μ

private theorem quotientProjection_comp (X : AbelianScheme (Spec (CommRingCat.of R))) :
    quotientReductionMap (scalarStructure X.X.hom T) J ≫ scalarProjection X.X.hom T =
      quotientProjection hIJ X ≫ quotientReductionMap X.X.hom I := by
  unfold quotientProjection scalarQuotientIso
  rw [Category.assoc]
  exact (hom_baseChangeSquareIso_fst s q q' μ (scalarQuotient_comm hIJ) X).symm

private theorem scalarQuotientHom_projection (a : A₀ ⟶ B₀) :
    hom (scalarQuotientHom hIJ a) ≫ quotientProjection hIJ B = quotientProjection hIJ A ≫ hom a := by
  let e := scalarQuotientIso hIJ A
  let f := scalarQuotientIso hIJ B
  change hom (e.hom ≫ (baseChange μ).map a ≫ f.inv) ≫
    (hom f.hom ≫ pullback.fst (B₀).X.hom μ) = (hom e.hom ≫ pullback.fst (A₀).X.hom μ) ≫ hom a
  rw [hom_comp, hom_comp, Category.assoc, Category.assoc, ← Category.assoc (hom f.inv),
    ← hom_comp, f.inv_hom_id, hom_id, Category.id_comp,
    hom_baseChange_map_fst, Category.assoc]

variable [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  [IsLocalRing T] [IsArtinianRing T] [Algebra ℚ T]
  (hI : I * I = ⊥) (hJ : J * J = ⊥)
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "U'" => scalarAffineCover A.X.hom T U
local notation "V'" => scalarAffineCover B.X.hom T V

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private theorem reduced_map_over (a : A₀ ⟶ B₀) :
    (hom a ≫ quotientReductionMap B.X.hom I) ≫ B.X.hom = quotientReductionMap A.X.hom I ≫ A.X.hom := by
  have hw : hom a ≫ pullback.snd B.X.hom q = pullback.snd A.X.hom q := (groupHom a).hom.hom.w
  rw [Category.assoc, pullback.condition, ← Category.assoc, hw, ← pullback.condition]

private def scalar_compatible_covers (a : A₀ ⟶ B₀) (a' : A₀' ⟶ B₀')
    (c : quotientReduction (scalarStructure A.X.hom T) J ⟶ quotientReduction A.X.hom I)
    (hc : quotientReductionMap (scalarStructure A.X.hom T) J ≫ scalarProjection A.X.hom T =
      c ≫ quotientReductionMap A.X.hom I)
    (ha : (hom a' ≫ quotientReductionMap (scalarStructure B.X.hom T) J) ≫ scalarProjection B.X.hom T =
      c ≫ (hom a ≫ quotientReductionMap B.X.hom I))
    (E : CompatibleDeRhamCharts a U V) :
    CompatibleDeRhamCharts a' U' V' := by
  refine ⟨E.index, fun i => ?_⟩
  change quotientReductionMap (scalarStructure A.X.hom T) J ⁻¹ᵁ coverOpens U' i ≤
      (hom a' ≫ quotientReductionMap (scalarStructure B.X.hom T) J) ⁻¹ᵁ coverOpens V' (E.index i)
  rw [coverOpens_scalarAffineCover, coverOpens_scalarAffineCover,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hc, ha,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  exact c.preimage_mono (E.le_preimage i)

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  [IsLocalRing T] [IsArtinianRing T] [Algebra ℚ T] in
private theorem scalar_compatible_pullback (a : A₀ ⟶ B₀) (a' : A₀' ⟶ B₀')
    (c : quotientReduction (scalarStructure A.X.hom T) J ⟶ quotientReduction A.X.hom I)
    (hc : quotientReductionMap (scalarStructure A.X.hom T) J ≫ scalarProjection A.X.hom T =
      c ≫ quotientReductionMap A.X.hom I)
    (ha : (hom a' ≫ quotientReductionMap (scalarStructure B.X.hom T) J) ≫ scalarProjection B.X.hom T =
      c ≫ (hom a ≫ quotientReductionMap B.X.hom I))
    (E : CompatibleDeRhamCharts a U V) (E' : CompatibleDeRhamCharts a' U' V') (hE : E'.index = E.index)
    (z : H1 B.X.hom V) :
    scalarPullbackH1 A.X.hom T U (E.pullbackH1 hI z) =
      E'.pullbackH1 hJ (scalarPullbackH1 B.X.hom T V z) := by
  obtain ⟨β, hβ⟩ := E
  obtain ⟨β', hβ'⟩ := E'
  change β' = β at hE
  subst β'
  exact scalarPullbackH1_reductionPullbackH1_across T I J hI hJ _ (reduced_map_over a)
    _ (reduced_map_over a') c hc ha β hβ hβ' z

set_option maxHeartbeats 6000000 in
/-- Corrected pullback on arbitrary finite affine covers commutes with the
scalar extension of the reduced homomorphism. -/
theorem scalarPullbackH1_deRhamPullbackH1_across (a : A₀ ⟶ B₀) (z : H1 B.X.hom V) :
    scalarPullbackH1 A.X.hom T U (deRhamPullbackH1 hI U V a z) =
      deRhamPullbackH1 (A := A') (B := B') hJ U' V' (scalarQuotientHom hIJ a)
        (scalarPullbackH1 B.X.hom T V z) := by
  let a' := scalarQuotientHom hIJ a
  let c := quotientProjection hIJ A
  have hc := quotientProjection_comp hIJ A
  have ha : (hom a' ≫ quotientReductionMap (scalarStructure B.X.hom T) J) ≫ scalarProjection B.X.hom T =
      c ≫ (hom a ≫ quotientReductionMap B.X.hom I) := by
    rw [Category.assoc, quotientProjection_comp hIJ B, ← Category.assoc,
      scalarQuotientHom_projection hIJ a, Category.assoc]
  let : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  obtain ⟨E⟩ := nonempty_reducedChartRefinement A.X.hom I hI (hom a ≫ quotientReductionMap B.X.hom I) U V
  let C := E.cover
  let C' := scalarAffineCover A.X.hom T C
  let α := E.sourceIndex
  have hα (i : C'.I₀) : coverOpens C' i ≤ coverOpens U' (α i) := by
    rw [coverOpens_scalarAffineCover, coverOpens_scalarAffineCover]
    exact (scalarProjection A.X.hom T).preimage_mono (E.sourceLE i)
  let t : CompatibleDeRhamCharts a C V := ⟨E.targetIndex, E.targetLE⟩
  let t' := scalar_compatible_covers C V a a' c hc ha t
  let r := CompatibleDeRhamCharts.ofRefinement (A := A) (I := I) α E.sourceLE
  let r' := CompatibleDeRhamCharts.ofRefinement (A := A') (I := J) (U := C') (V := U') α hα
  let E' : ReducedChartRefinement (A').X.hom J
      (hom a' ≫ quotientReductionMap (B').X.hom J) U' V' :=
    ⟨C', α, hα, t'.index, t'.le_preimage⟩
  have he : r.pullbackH1 hI (deRhamPullbackH1 hI U V a z) = t.pullbackH1 hI z :=
    LinearMap.congr_fun (deRhamPullbackH1_on_refinement hI U V a E) z
  have he' : r'.pullbackH1 hJ (deRhamPullbackH1 (A := A') (B := B') hJ U' V' a'
      (scalarPullbackH1 B.X.hom T V z)) =
      t'.pullbackH1 hJ (scalarPullbackH1 B.X.hom T V z) :=
    LinearMap.congr_fun (deRhamPullbackH1_on_refinement (A := A') (B := B') hJ U' V' a' E') _
  have hrs : (hom (𝟙 A₀') ≫ quotientReductionMap (scalarStructure A.X.hom T) J) ≫ scalarProjection A.X.hom T =
      c ≫ (hom (𝟙 A₀) ≫ quotientReductionMap A.X.hom I) := by
    simp only [hom_id, Category.id_comp]
    exact hc
  have hr := scalar_compatible_pullback (A := A) (B := A) hI hJ C U (𝟙 A₀) (𝟙 A₀') c hc hrs r r' rfl
    (deRhamPullbackH1 hI U V a z)
  have ht := scalar_compatible_pullback hI hJ C V a a' c hc ha t t' rfl z
  apply (CompatibleDeRhamCharts.pullbackH1_ofRefinement_bijective (A := A') (I := J)
    (U := C') (V := U') hJ α hα).1
  change r'.pullbackH1 hJ (scalarPullbackH1 A.X.hom T U (deRhamPullbackH1 hI U V a z)) = _
  exact hr.symm.trans ((congrArg (scalarPullbackH1 A.X.hom T C) he).trans (ht.trans he'.symm))

variable [IsScalarTower ℚ R T]

/-- Scalar compatibility also holds for arbitrary rational homomorphisms. -/
theorem scalarPullbackH1_deRhamRationalPullback (a : Hom0 A₀ B₀) (z : H1 B.X.hom V) :
    scalarPullbackH1 A.X.hom T U (deRhamRationalPullback hI U V a z) =
      deRhamRationalPullback (A := A') (B := B') hJ U' V' (scalarQuotientHom0 hIJ a)
        (scalarPullbackH1 B.X.hom T V z) := by
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
    have he : r ⊗ₜ[ℤ] a = r • homToHom0 a := by rw [homToHom0_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      ← IsScalarTower.algebraMap_smul R r, map_smulₛₗ, ← IsScalarTower.algebraMap_apply ℚ R T,
      scalarQuotientHom0_ofHom, deRhamRationalPullback_ofHom, deRhamRationalPullback_ofHom,
      scalarPullbackH1_deRhamPullbackH1_across hIJ hI hJ U V a]
    rfl
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end Langlands.AbelianScheme
