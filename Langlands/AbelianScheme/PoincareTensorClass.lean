import Langlands.AbelianScheme.PoincareProductOddness
import Langlands.AbelianScheme.ArtinianDeRhamTensorInversion
import Langlands.AlgebraicGeometry.AffineDeRhamProductPullbackH2
import Langlands.Cohomology.Bicosimplicial.AlexanderWhitneyLowDegree
import Langlands.AbelianScheme.CrossCupInjective

/-! # The Poincaré class in the negative part of the tensor cohomology -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HomologicalComplex
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.Cohomology.ModuleComplex
open Langlands.Algebra

section Generic

variable {R : Type u} [CommRing R]
  {K L : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ)}

/-- A bicomplex map tensored with the identity is the first-factor
endomorphism of the tensor of the totals. -/
lemma tensorOfTotalsMap_id_right (φ : K ⟶ K) :
    tensorOfTotalsMap φ (𝟙 L) =
      tensorFirstEnd _ _ (HomologicalComplex₂.total.map φ (ComplexShape.up ℕ)) := by
  unfold tensorOfTotalsMap
  rw [HomologicalComplex₂.total.map_id]
  rfl

/-- The identity tensored with a bicomplex map is the second-factor
endomorphism of the tensor of the totals. -/
lemma tensorOfTotalsMap_id_left (φ : L ⟶ L) :
    tensorOfTotalsMap (𝟙 K) φ =
      tensorSecondEnd _ _ (HomologicalComplex₂.total.map φ (ComplexShape.up ℕ)) := by
  unfold tensorOfTotalsMap
  rw [HomologicalComplex₂.total.map_id]
  rfl

end Generic

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
variable {R : Type u} [CommRing R] [IsLocalRing R] (A : AbelianScheme (Spec (CommRingCat.of R)))
variable (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
variable (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (evaluationA : Langlands.Scheme.Modules.tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
  structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (stability : PicardZeroPullbackStatement.{u})
variable (composition : PullbackTensorCompositionStatement.{u})
variable (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
variable (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
variable (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
variable (symmetry : PullbackTensorSymmetryStatement.{u})

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry

variable (U : Scheme.AffineOpenCover.{u} A.X.left)
  (V : Scheme.AffineOpenCover.{u} (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA evaluationA stability composition unitCoherence associativity comparison symmetry).X.left)
  [Finite U.I₀] [Finite V.I₀]
  (α : U.I₀ → U.I₀) (hα : ∀ i, coverOpens U i ≤ (GrpObj.inv (X := A.X)).left ⁻¹ᵁ coverOpens U (α i))
  (β : V.I₀ → V.I₀)
  (hβ : ∀ i, coverOpens V i ≤ (GrpObj.inv (X := (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA evaluationA stability composition unitCoherence associativity comparison symmetry).X)).left ⁻¹ᵁ coverOpens V (β i))
  (ha : Function.Involutive α) (hb : Function.Involutive β)

local notation "hP" => abelianProductIsPullback A (DA)
local notation "W" => productAffineCover (hP) U V
set_option quotPrecheck false in
local notation "σA" => (firstFactorInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry).left
set_option quotPrecheck false in
local notation "σD" => (dualFactorInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry).left
set_option quotPrecheck false in
local notation "πPr" => (A.X ⊗ (DA).X).hom
set_option quotPrecheck false in
local notation "hAW" => Langlands.Cohomology.Bicosimplicial.alexanderWhitneyLowDegreeQuasiIso
set_option quotPrecheck false in
local notation "ψ" => productTensorH2Iso (πP := πPr) rfl (hP) U V (hAW)

omit [IsLocalRing R] in
/-- An element whose image under an isomorphism of modules is `-c` is the
negative of the preimage of `c`. -/
lemma eq_neg_inv_of_hom_eq_neg {M N : ModuleCat.{u} R} (I : M ≅ N) (c : N) (y : M)
    (h : I.hom y = -c) : y = -(I.inv c) := by
  apply (ModuleCat.mono_iff_injective I.hom).1 inferInstance
  rw [h, map_neg, Iso.inv_hom_id_apply]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
omit [IsLocalRing R] in
/-- If a degree-two class on the product cover is negated by pullback along the
inversion of the first factor, its preimage in the cohomology of the tensor of
the two exterior Čech–de Rham totals is negated by the tensor of the two
factor pullbacks. -/
theorem homologyMap_firstPullback_productTensorH2Iso_inv (c : H2 (πPr) (W))
    (hc : exteriorCechH2Pullback (U := W) (V := W) (σA) (Over.w _) (Prod.map α id)
        (firstFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα) c = -c) :
    homologyMap (tensorOfTotalsMap
        (exteriorCechBicomplexPullback (GrpObj.inv (X := A.X)).left (Over.w _) α hα)
        (exteriorCechBicomplexPullback (𝟙 _) (Category.id_comp _) (id : V.I₀ → V.I₀)
          (fun _ => le_rfl))) 2 ((ψ).inv c) = -((ψ).inv c) := by
  have h := productTensorH2Iso_pullback (πP := πPr) (πP' := πPr) rfl (hP) rfl (hP) U V U V
    (GrpObj.inv (X := A.X)).left (Over.w _) α hα (𝟙 _) (Category.id_comp _) id (fun _ => le_rfl)
    (σA) (Over.w _) (congrArg (fun φ => φ.left) (firstFactorInversion_fst preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry))
    ((congrArg (fun φ => φ.left) (firstFactorInversion_snd preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)).trans
      (Category.comp_id _).symm) (hAW) ((ψ).inv c)
  rw [Iso.inv_hom_id_apply] at h
  exact eq_neg_inv_of_hom_eq_neg (ψ) c _ (h.trans hc)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
omit [IsLocalRing R] in
/-- The analogue for the inversion of the dual factor. -/
theorem homologyMap_secondPullback_productTensorH2Iso_inv (c : H2 (πPr) (W))
    (hc : exteriorCechH2Pullback (U := W) (V := W) (σD) (Over.w _) (Prod.map id β)
        (dualFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) c = -c) :
    homologyMap (tensorOfTotalsMap
        (exteriorCechBicomplexPullback (𝟙 _) (Category.id_comp _) (id : U.I₀ → U.I₀)
          (fun _ => le_rfl))
        (exteriorCechBicomplexPullback (GrpObj.inv (X := (DA).X)).left (Over.w _) β hβ)) 2
        ((ψ).inv c) = -((ψ).inv c) := by
  have h := productTensorH2Iso_pullback (πP := πPr) (πP' := πPr) rfl (hP) rfl (hP) U V U V
    (𝟙 _) (Category.id_comp _) id (fun _ => le_rfl) (GrpObj.inv (X := (DA).X)).left (Over.w _) β hβ
    (σD) (Over.w _)
    ((congrArg (fun φ => φ.left) (dualFactorInversion_fst preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)).trans
      (Category.comp_id _).symm)
    (congrArg (fun φ => φ.left) (dualFactorInversion_snd preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)) (hAW) ((ψ).inv c)
  rw [Iso.inv_hom_id_apply] at h
  exact eq_neg_inv_of_hom_eq_neg (ψ) c _ (h.trans hc)

omit [IsLocalRing R] [Finite U.I₀] [Finite V.I₀] in
/-- Pullback along the inversion of the first factor and the identity of the
second is the first-factor inversion on the tensor of the two totals. -/
lemma tensorOfTotalsMap_firstInversion :
    tensorOfTotalsMap
        (exteriorCechBicomplexPullback (GrpObj.inv (X := A.X)).left (Over.w _) α hα)
        (exteriorCechBicomplexPullback (𝟙 _) (Category.id_comp (DA).X.hom) (id : V.I₀ → V.I₀)
          (fun _ => le_rfl)) =
      tensorFirstEnd _ _ (deRhamInversion A U α hα) :=
  (congrArg (tensorOfTotalsMap
      (exteriorCechBicomplexPullback (GrpObj.inv (X := A.X)).left (Over.w _) α hα))
    (exteriorCechBicomplexPullback_eq_id (U := V) (a := 𝟙 _) (α := (id : V.I₀ → V.I₀))
      (Category.id_comp _) (fun _ => le_rfl) rfl rfl)).trans
    (tensorOfTotalsMap_id_right _)

omit [IsLocalRing R] [Finite U.I₀] [Finite V.I₀] in
/-- Pullback along the identity of the first factor and the inversion of the
second is the second-factor inversion on the tensor of the two totals. -/
lemma tensorOfTotalsMap_secondInversion :
    tensorOfTotalsMap
        (exteriorCechBicomplexPullback (𝟙 _) (Category.id_comp A.X.hom) (id : U.I₀ → U.I₀)
          (fun _ => le_rfl))
        (exteriorCechBicomplexPullback (GrpObj.inv (X := (DA).X)).left (Over.w _) β hβ) =
      tensorSecondEnd _ _ (deRhamInversion (DA) V β hβ) :=
  (congrArg (fun φ => tensorOfTotalsMap φ
      (exteriorCechBicomplexPullback (GrpObj.inv (X := (DA).X)).left (Over.w _) β hβ))
    (exteriorCechBicomplexPullback_eq_id (U := U) (a := 𝟙 _) (α := (id : U.I₀ → U.I₀))
      (Category.id_comp _) (fun _ => le_rfl) rfl rfl)).trans
    (tensorOfTotalsMap_id_left _)

omit [IsLocalRing R] in
/-- Composing an isomorphism onto a submodule with the inclusion and a second
isomorphism reaches every element whose preimage lies in the submodule. -/
lemma exists_iso_submodule_preimage {T M N : ModuleCat.{u} R} {S : Submodule R M}
    (I : T ≅ ModuleCat.of R S) (J : M ≅ N) (c : N) (hm : J.inv c ∈ S) :
    ∃ t : T, J.hom (I.hom t).val = c := by
  refine ⟨I.inv ⟨J.inv c, hm⟩, ?_⟩
  rw [Iso.inv_hom_id_apply]
  exact Iso.inv_hom_id_apply J c

omit [IsLocalRing R] in
/-- A cohomology class negated by a cochain endomorphism lies in the `-1`
part of any equal endomorphism. -/
lemma mem_involutionPart_neg_of_homologyMap {K : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.up ℕ)}
    (F G : K ⟶ K) (hFG : F = G) (n : ℕ) (w : K.homology n) (h : homologyMap F n w = -w) :
    w ∈ involutionPart (homologyMap G n).hom (-1) := by
  subst hFG
  rw [mem_involutionPart, neg_one_smul]
  exact h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
omit [IsLocalRing R] in
/-- A degree-two class on the product cover that is odd under both factor
inversions comes from the negative part of the tensor cohomology. -/
theorem productTensorH2Iso_inv_mem_involutionPart (c : H2 (πPr) (W))
    (hc₁ : exteriorCechH2Pullback (U := W) (V := W) (σA) (Over.w _) (Prod.map α id)
        (firstFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα) c = -c)
    (hc₂ : exteriorCechH2Pullback (U := W) (V := W) (σD) (Over.w _) (Prod.map id β)
        (dualFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) c = -c) :
    (ψ).inv c ∈ tensorHomologyInvolutionPart (deRhamInversion A U α hα)
      (deRhamInversion (DA) V β hβ) (-1) 2 :=
  ⟨mem_involutionPart_neg_of_homologyMap _ _ (tensorOfTotalsMap_firstInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα) 2 _
      (homologyMap_firstPullback_productTensorH2Iso_inv preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα c hc₁),
    mem_involutionPart_neg_of_homologyMap _ _ (tensorOfTotalsMap_secondInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) 2 _
      (homologyMap_secondPullback_productTensorH2Iso_inv preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ c hc₂)⟩

section Artinian

variable [IsArtinianRing R] [Algebra ℚ R]

include ha hb in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- A degree-two class on the product cover that is odd under both factor
inversions is the image of a tensor of two first de Rham classes under the
negative-part isomorphism followed by the product comparison. -/
theorem exists_tensor_productTensorH2Iso (c : H2 (πPr) (W))
    (hc₁ : exteriorCechH2Pullback (U := W) (V := W) (σA) (Over.w _) (Prod.map α id)
        (firstFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα) c = -c)
    (hc₂ : exteriorCechH2Pullback (U := W) (V := W) (σD) (Over.w _) (Prod.map id β)
        (dualFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) c = -c) :
    ∃ t : (ModuleCat.of R (H1 A.X.hom U) ⊗ ModuleCat.of R (H1 (DA).X.hom V) : ModuleCat.{u} R),
      (ψ).hom ((deRhamH1TensorIso_negativeInversions A (DA) U V α hα β hβ ha hb).hom t).val = c :=
  exists_iso_submodule_preimage (deRhamH1TensorIso_negativeInversions A (DA) U V α hα β hβ ha hb)
    (ψ) c (productTensorH2Iso_inv_mem_involutionPart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα β hβ c hc₁ hc₂)

set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πPr) rfl (hP) U V

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
include ha hb in
/-- A degree-two class on the product cover that is odd under both factor
inversions is the cross cup product of a tensor of first de Rham classes. -/
theorem exists_crossCupH1_eq (c : H2 (πPr) (W))
    (hc₁ : exteriorCechH2Pullback (U := W) (V := W) (σA) (Over.w _) (Prod.map α id)
        (firstFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα) c = -c)
    (hc₂ : exteriorCechH2Pullback (U := W) (V := W) (σD) (Over.w _) (Prod.map id β)
        (dualFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) c = -c) :
    ∃ t, κ t = c := by
  obtain ⟨t, ht⟩ := exists_tensor_productTensorH2Iso preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα β hβ ha hb c hc₁ hc₂
  exact ⟨t, ((crossCupH1_eq_negativeInversions_and_injective A (DA) U V α hα β hβ ha hb).1 t).symm.trans ht⟩

set_option quotPrecheck false in
local notation "𝒫" => poincareOnProduct preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry

set_option maxHeartbeats 1000000 in
include hα hβ ha hb in
/-- On covers with involutive inversion chart assignments, the first Chern
class of the Poincaré bundle is, after refinement to a trivializing cover, the
cross cup product of a tensor of first de Rham classes of the abelian scheme
and its dual. -/
theorem exists_crossCupH1_poincareFirstChernClass :
    ∃ (t : H1 A.X.hom U ⊗[R] H1 (DA).X.hom V)
      (V' : Scheme.AffineOpenCover.{u} (A.X ⊗ (DA).X).left) (_ : Finite V'.I₀)
      (ρ : V'.I₀ → (W).I₀) (hρ : ∀ i, coverOpens V' i ≤ coverOpens (W) (ρ i))
      (e : CoverTrivialization V' (𝒫)),
      refinementH2 (πPr) (W) V' ρ hρ (κ t) = firstChernClass (πPr) V' (𝒫) e := by
  obtain ⟨c, V', hV', ρ, hρ, e, hce, hc₁, hc₂⟩ :=
    exists_odd_poincareFirstChernClass preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα β hβ ha hb
  obtain ⟨t, ht⟩ := exists_crossCupH1_eq preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα β hβ ha hb c hc₁ hc₂
  exact ⟨t, V', hV', ρ, hρ, e, (congrArg (refinementH2 (πPr) (W) V' ρ hρ) ht).trans hce⟩

end Artinian

end Langlands.AbelianScheme
