import Langlands.AbelianScheme.ArtinianDeRhamReductionNaturality
import Langlands.AbelianScheme.BaseChangeSurjectiveRigidity
import Langlands.CategoryTheory.RationalizationDenominators

/-! # The Hodge criterion for lifting rational homomorphisms -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "q" => quotientBaseMap I
local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private theorem refinement_reflects_hodge (W : Scheme.AffineOpenCover.{u} A.X.left) [Finite W.I₀]
    (α : W.I₀ → U.I₀) (hα : ∀ i, coverOpens W i ≤ coverOpens U (α i)) (x : H1 A.X.hom U)
    (h : (CompatibleDeRhamCharts.ofRefinement (I := I) α hα).pullbackH1 hI x ∈ hodgeF1 A.X.hom W) :
    x ∈ hodgeF1 A.X.hom U := by
  rw [CompatibleDeRhamCharts.pullbackH1_ofRefinement hI, ← ker_toStructureH1] at h
  have hw := deRhamRefinement_structure A W U α (fun i => Scheme.Hom.id_preimage _ ▸ hα i) x
  change toStructureH1 A.X.hom W _ = 0 at h
  rw [h, map_zero] at hw
  rw [← ker_toStructureH1]
  exact (structureH1Equiv A.X.hom U).injective (hw.symm.trans (map_zero _).symm)

/-- The corrected pullback of a homomorphism admitting an actual lift
preserves the Hodge step on any finite affine covers. -/
theorem deRhamPullbackH1_maps_hodgeF1_of_map (f : A ⟶ B) (x : H1 B.X.hom V)
    (hx : x ∈ hodgeF1 B.X.hom V) :
    deRhamPullbackH1 hI U V ((baseChange q).map f) x ∈ hodgeF1 A.X.hom U := by
  let a := (baseChange q).map f
  let m := hom a ≫ quotientReductionMap B.X.hom I
  let : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  let E := Classical.choice (nonempty_reducedChartRefinement A.X.hom I hI m U V)
  let s := CompatibleDeRhamCharts.ofRefinement (A := A) (I := I) E.sourceIndex E.sourceLE
  let t : CompatibleDeRhamCharts a E.cover V := ⟨E.targetIndex, E.targetLE⟩
  have he : s.pullbackH1 hI (deRhamPullbackH1 hI U V a x) = t.pullbackH1 hI x :=
    LinearMap.congr_fun (deRhamPullbackH1_on_refinement hI U V a E) x
  have hm : quotientReductionMap A.X.hom I ≫ hom f = m := by
    change _ = ((Over.pullback q).map (groupHom f).hom.hom).left ≫ pullback.fst B.X.hom q
    simp only [Over.pullback_map_left, pullback.lift_fst]
  apply refinement_reflects_hodge hI U E.cover E.sourceIndex E.sourceLE
  change s.pullbackH1 hI (deRhamPullbackH1 hI U V a x) ∈ hodgeF1 A.X.hom E.cover
  rw [he]
  exact reductionPullbackH1_maps_hodgeF1_of_lift A.X.hom I hI m _ t.index t.le_preimage
    (hom f) (groupHom f).hom.hom.w hm hx

/-- A rational homomorphism on the thickening induces a filtered corrected
pullback through its reduction. -/
theorem deRhamRationalPullback_maps_hodgeF1_of_map (f : Hom0 A B) (x : H1 B.X.hom V)
    (hx : x ∈ hodgeF1 B.X.hom V) :
    deRhamRationalPullback hI U V (rationalBaseChangeHom q f) x ∈ hodgeF1 A.X.hom U := by
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    rw [rationalBaseChangeHom_tmul, deRhamRationalPullback_tmul, LinearMap.smul_apply,
      ← IsScalarTower.algebraMap_smul R r]
    exact Submodule.smul_mem _ _ (deRhamPullbackH1_maps_hodgeF1_of_map hI U V f x hx)
  | add f g hf hg =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hf hg

/-- Clearing a denominator and applying the integral lifting criterion gives
the rational lifting criterion for the corrected pullback. -/
theorem exists_rationalLift_of_deRhamPreservation (a : Hom0 A₀ B₀)
    (ha : ∀ x ∈ hodgeF1 B.X.hom V, deRhamRationalPullback hI U V a x ∈ hodgeF1 A.X.hom U) :
    ∃ f : Hom0 A B, rationalBaseChangeHom q f = a := by
  obtain ⟨n, hn, f, hf⟩ := Rationalization.exists_integral_multiple a
  have hf' : homToHom0 f = n • a := hf
  obtain ⟨g, hg⟩ := exists_lift_of_deRhamPullbackH1_preserves hI U V f (by
    intro x hx
    rw [← deRhamRationalPullback_ofHom, hf', map_zsmul]
    change n • (deRhamRationalPullback hI U V a x) ∈ hodgeF1 A.X.hom U
    rw [← Int.cast_smul_eq_zsmul R]
    exact Submodule.smul_mem _ _ (ha x hx))
  refine ⟨(n : ℚ)⁻¹ • homToHom0 g, ?_⟩
  have hg' : rationalBaseChangeHom q (homToHom0 g) = homToHom0 f :=
    (rationalBaseChangeHom_ofHom q g).trans (congrArg homToHom0 hg)
  rw [map_smul, hg', hf', ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]

/-- Corrected pullback along a reduced rational isomorphism is invertible. -/
def deRhamRationalPullbackEquiv (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    H1 B.X.hom V ≃ₗ[R] H1 A.X.hom U :=
  LinearEquiv.ofLinearMap (deRhamRationalPullback hI U V e.hom) (deRhamRationalPullback hI V U e.inv)
    (by
      rw [← deRhamRationalPullback_comp hI U V U e.hom e.inv]
      change deRhamRationalPullback hI U U (e.hom ≫ e.inv) = _
      rw [e.hom_inv_id]
      exact deRhamRationalPullback_id hI U)
    (by
      rw [← deRhamRationalPullback_comp hI V U V e.inv e.hom]
      change deRhamRationalPullback hI V V (e.inv ≫ e.hom) = _
      rw [e.inv_hom_id]
      exact deRhamRationalPullback_id hI V)

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
include hI in
private theorem quotient_surjective : Surjective q := by
  have hrad : I ≤ nilradical R := by
    intro a ha
    refine ⟨2, ?_⟩
    have haa := Ideal.mul_mem_mul ha ha
    rwa [hI, Ideal.mem_bot, ← pow_two] at haa
  exact ⟨(PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hrad).2⟩

/-- The Hodge step of a marked lift transported to the chosen reference
cohomology by the corrected rational pullback. -/
def markedHodgeF1 (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    Submodule R (H1 B.X.hom V) :=
  (hodgeF1 A.X.hom U).comap (deRhamRationalPullback hI U V e.hom)

theorem markedHodgeF1_baseChangeIso (f : Rationalization.of A ≅ Rationalization.of B) :
    markedHodgeF1 hI U V (rationalBaseChangeIso q f) = hodgeF1 B.X.hom V := by
  let F := deRhamRationalPullbackEquiv hI U V (rationalBaseChangeIso q f)
  ext x
  change F x ∈ hodgeF1 A.X.hom U ↔ x ∈ hodgeF1 B.X.hom V
  constructor
  · intro hx
    have hy := deRhamRationalPullback_maps_hodgeF1_of_map hI V U f.inv (F x) hx
    change F.symm (F x) ∈ hodgeF1 B.X.hom V at hy
    rwa [LinearEquiv.symm_apply_apply] at hy
  · exact deRhamRationalPullback_maps_hodgeF1_of_map hI U V f.hom x

/-- A reduced rational isomorphism lifts precisely when its corrected
pullback identifies the Hodge steps, with invertibility of the lift following
from rigidity under surjective base change. -/
theorem exists_rationalIso_iff_markedHodgeF1 (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    (∃ f : Rationalization.of A ≅ Rationalization.of B, rationalBaseChangeIso q f = e) ↔
    markedHodgeF1 hI U V e = hodgeF1 B.X.hom V := by
  let F := deRhamRationalPullbackEquiv hI U V e
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact markedHodgeF1_baseChangeIso hI U V f
  · intro h
    have he (x : H1 B.X.hom V) : F x ∈ hodgeF1 A.X.hom U ↔ x ∈ hodgeF1 B.X.hom V := by
      change x ∈ markedHodgeF1 hI U V e ↔ _
      rw [h]
    obtain ⟨f, hf⟩ := exists_rationalLift_of_deRhamPreservation hI U V e.hom (fun x hx => (he x).2 hx)
    obtain ⟨g, hg⟩ := exists_rationalLift_of_deRhamPreservation hI V U e.inv (by
      intro x hx
      change F.symm x ∈ hodgeF1 B.X.hom V
      apply (he (F.symm x)).1
      rwa [LinearEquiv.apply_symm_apply])
    let : Surjective q := quotient_surjective hI
    let f' : Rationalization.of A ≅ Rationalization.of B :=
      { hom := f
        inv := g
        hom_inv_id := by
          apply rationalBaseChangeIsFaithful_of_surjective q A A
          change (rationalBaseChange q).map (f ≫ g) = (rationalBaseChange q).map (𝟙 _)
          rw [Functor.map_comp, (rationalBaseChange q).map_id, rationalBaseChange_map, rationalBaseChange_map,
            hf, hg, e.hom_inv_id]
          rfl
        inv_hom_id := by
          apply rationalBaseChangeIsFaithful_of_surjective q B B
          change (rationalBaseChange q).map (g ≫ f) = (rationalBaseChange q).map (𝟙 _)
          rw [Functor.map_comp, (rationalBaseChange q).map_id, rationalBaseChange_map, rationalBaseChange_map,
            hf, hg, e.inv_hom_id]
          rfl }
    exact ⟨f', Iso.ext hf⟩

end Langlands.AbelianScheme
