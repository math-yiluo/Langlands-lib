import Langlands.Representation.RealReductive.CompactEnvelopingIwasawaCoordinates
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Coordinates on the nilradical coinvariants of compact induction -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open UniversalEnvelopingAlgebra
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean.HarishChandraPair
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R)

namespace ParabolicPair

/-- The nilradical viewed inside the complex Iwasawa subalgebra. -/
def iwasawaNilradical : LieSubalgebra ℂ P.complexSplitNilradical :=
  P.complexNilradical.comap P.complexSplitNilradical.incl

/-- The split part viewed inside the complex Iwasawa subalgebra. -/
def iwasawaSplit : LieSubalgebra ℂ P.complexSplitNilradical :=
  P.complexSplitAlgebra.comap P.complexSplitNilradical.incl

theorem iwasawaNilradical_isCompl :
    IsCompl P.iwasawaNilradical.toSubmodule P.iwasawaSplit.toSubmodule := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    apply Subtype.ext
    exact Submodule.disjoint_def.mp P.complexSplitAlgebra_disjoint_complexNilradical.symm
      x.val hx hy
  · rw [codisjoint_iff]
    apply top_le_iff.mp
    intro x _
    have hx : x.val ∈ P.complexSplitAlgebra.toSubmodule ⊔ P.complexNilradical.toSubmodule :=
      P.complexSplitNilradical_toSubmodule ▸ x.property
    obtain ⟨a, ha, n, hn, h⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr
      ⟨⟨n, P.complexNilradical_le_complexSplitNilradical hn⟩, hn,
        ⟨a, P.complexSplitAlgebra_le_complexSplitNilradical ha⟩, ha,
        Subtype.ext ((add_comm n a).trans h)⟩

end ParabolicPair

namespace CompactEnvelopingInduction

variable (hP : P.IsMinimal) (E : ModuleRep.{v, u, w} R.compactPair)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Q" => P.complexSplitNilradical
local notation "N" => P.iwasawaNilradical
local notation "A" => P.iwasawaSplit
local notation "jQ" => LieEnvelopingEquiv.map P.complexSplitNilradical.incl
local notation "jN" => LieEnvelopingEquiv.map P.iwasawaNilradical.incl
local notation "jA" => LieEnvelopingEquiv.map P.iwasawaSplit.incl

/-- The augmentation sending every Lie generator of the nilradical to zero. -/
def iwasawaNilradicalAugmentation : U N →ₐ[ℂ] ℂ :=
  lift ℂ (0 : N →ₗ⁅ℂ⁆ ℂ)

@[simp]
theorem iwasawaNilradicalAugmentation_generator (x : N) :
    iwasawaNilradicalAugmentation P (ι x) = 0 :=
  lift_ι_apply ℂ _ x

private def splitCoordinates : Space E ≃ₗ[ℂ] U N ⊗[ℂ] (U A ⊗[ℂ] E.Space) :=
  (iwasawaCoordinates P hP E).trans
    (((complementaryMulEquiv P.iwasawaNilradical_isCompl).symm.rTensor E.Space).trans
      (TensorProduct.assoc ℂ (U N) (U A) E.Space))

private theorem splitCoordinates_symm_tmul (a : U N) (b : U A) (e : E.Space) :
    (splitCoordinates P hP E).symm (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] e)) =
      tensor E (jQ (jN a * jA b)) e := by
  simp only [splitCoordinates, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.assoc_symm_tmul, LinearEquiv.symm_rTensor, LinearEquiv.symm_symm,
    LinearEquiv.rTensor_tmul, complementaryMulEquiv_tmul, iwasawaCoordinates_symm_tmul]

/-- Apply augmentation in the leftmost factor of Iwasawa PBW coordinates. -/
def nilradicalProjection : Space E →ₗ[ℂ] U A ⊗[ℂ] E.Space :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
    TensorProduct.map (iwasawaNilradicalAugmentation P).toLinearMap LinearMap.id ∘ₗ
    (splitCoordinates P hP E).toLinearMap

private theorem projection_symm_tmul {a : U N} {t : U A ⊗[ℂ] E.Space} :
    nilradicalProjection P hP E ((splitCoordinates P hP E).symm (a ⊗ₜ[ℂ] t)) =
      iwasawaNilradicalAugmentation P a • t := by
  simp [nilradicalProjection]

theorem nilradicalProjection_tensor_mul (a : U N) (b : U A) (e : E.Space) :
    nilradicalProjection P hP E (tensor E (jQ (jN a * jA b)) e) =
      iwasawaNilradicalAugmentation P a • (b ⊗ₜ[ℂ] e) := by
  rw [← splitCoordinates_symm_tmul P hP E, projection_symm_tmul]

theorem nilradicalProjection_tensor_mul_compact (a : U N) (b : U A) (c : U R.kAlgebra)
    (e : E.Space) :
    nilradicalProjection P hP E
        (tensor E (jQ (jN a * jA b) * compactInclusion R c) e) =
      iwasawaNilradicalAugmentation P a • (b ⊗ₜ[ℂ] (coefficientAction E c e)) := by
  have h : tensor E (jQ (jN a * jA b) * compactInclusion R c) e =
      tensor E (jQ (jN a * jA b)) (coefficientAction E c e) :=
    InducedAlgebraModule.balance (compactInclusion R) (coefficientAction E)
      (jQ (jN a * jA b)) c e
  rw [h, nilradicalProjection_tensor_mul]

theorem nilradicalProjection_tensor_split (b : U A) (e : E.Space) :
    nilradicalProjection P hP E (tensor E (jQ (jA b)) e) = b ⊗ₜ[ℂ] e := by
  simpa only [map_one, one_mul, one_smul] using
    nilradicalProjection_tensor_mul P hP E 1 b e

theorem nilradicalProjection_surjective :
    Function.Surjective (nilradicalProjection P hP E) := by
  intro t
  refine ⟨(splitCoordinates P hP E).symm ((1 : U N) ⊗ₜ[ℂ] t), ?_⟩
  rw [projection_symm_tmul, map_one, one_smul]

/-- The subspace spanned by the images of the complex nilradical operators. -/
def nilradicalImage : Submodule ℂ (Space E) :=
  Submodule.span ℂ {x | ∃ (Y : P.complexNilradical) (y : Space E), x = lieAction E Y y}

theorem nilradicalProjection_lieAction (Y : P.complexNilradical) (x : Space E) :
    nilradicalProjection P hP E (lieAction E Y x) = 0 := by
  let Z : N := ⟨⟨Y.val, P.complexNilradical_le_complexSplitNilradical Y.property⟩, Y.property⟩
  obtain ⟨s, rfl⟩ := (splitCoordinates P hP E).symm.surjective x
  induction s using TensorProduct.inductionOn with
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | tmul b e =>
      rw [splitCoordinates_symm_tmul, lieAction_tensor]
      have hY : jQ (jN (ι Z)) = ι (Y : R.complexLieAlgebra) := by
        rw [LieEnvelopingEquiv.map_generator, LieEnvelopingEquiv.map_generator]
        rfl
      rw [← hY, ← map_mul, ← mul_assoc, ← map_mul, nilradicalProjection_tensor_mul,
        map_mul, iwasawaNilradicalAugmentation_generator, zero_mul, zero_smul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy, add_zero]
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]

private theorem mkQ_envelopingAction (a : U N) (x : Space E) :
    (nilradicalImage P E).mkQ (envelopingAction E (jQ (jN a)) x) =
      iwasawaNilradicalAugmentation P a • (nilradicalImage P E).mkQ x := by
  induction a using envInduction generalizing x with
  | algebraMap c =>
    simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Module.algebraMap_end_apply, map_smul]
  | «ι» Y =>
    rw [iwasawaNilradicalAugmentation_generator, zero_smul, LieEnvelopingEquiv.map_generator,
      LieEnvelopingEquiv.map_generator]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨⟨Y.val.val, Y.property⟩, x, rfl⟩)
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb, mul_smul]

private def sectionMap : U A ⊗[ℂ] E.Space →ₗ[ℂ] Space E :=
  (splitCoordinates P hP E).symm.toLinearMap ∘ₗ
    (TensorProduct.mk ℂ (U N) (U A ⊗[ℂ] E.Space)) 1

private theorem sectionMap_tmul (b : U A) (e : E.Space) :
    sectionMap P hP E (b ⊗ₜ[ℂ] e) = tensor E (jQ (jA b)) e := by
  change (splitCoordinates P hP E).symm ((1 : U N) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] e)) = _
  rw [splitCoordinates_symm_tmul, map_one, one_mul]

private theorem mkQ_sectionMap_projection (x : Space E) :
    (nilradicalImage P E).mkQ (sectionMap P hP E (nilradicalProjection P hP E x)) =
      (nilradicalImage P E).mkQ x := by
  obtain ⟨s, rfl⟩ := (splitCoordinates P hP E).symm.surjective x
  induction s using TensorProduct.inductionOn with
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | tmul b e =>
      simp only [projection_symm_tmul, map_smul, sectionMap_tmul]
      rw [splitCoordinates_symm_tmul P hP E a b e, map_mul jQ (jN a) (jA b),
        ← envelopingAction_tensor E (jQ (jN a)) (jQ (jA b)) e]
      exact (mkQ_envelopingAction P E a (tensor E (jQ (jA b)) e)).symm
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
  | add s t hs ht => simp only [map_add, hs, ht]

theorem ker_nilradicalProjection :
    LinearMap.ker (nilradicalProjection P hP E) = nilradicalImage P E := by
  apply le_antisymm
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (nilradicalImage P E).mkQ x = 0
    rw [← mkQ_sectionMap_projection P hP E, LinearMap.mem_ker.mp hx, map_zero, map_zero]
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y, x, rfl⟩
    exact LinearMap.mem_ker.mpr (nilradicalProjection_lieAction P hP E Y x)

/-- The nilradical coinvariants have the split enveloping algebra as their PBW factor. -/
def nilradicalCoordinates : (Space E ⧸ nilradicalImage P E) ≃ₗ[ℂ] U A ⊗[ℂ] E.Space :=
  (Submodule.quotEquivOfEq _ _ (ker_nilradicalProjection P hP E).symm).trans
    ((nilradicalProjection P hP E).quotKerEquivOfSurjective
      (nilradicalProjection_surjective P hP E))

@[simp]
theorem nilradicalCoordinates_mkQ (x : Space E) :
    nilradicalCoordinates P hP E ((nilradicalImage P E).mkQ x) =
      nilradicalProjection P hP E x := by
  change (nilradicalProjection P hP E).quotKerEquivOfSurjective
    (nilradicalProjection_surjective P hP E) (Submodule.Quotient.mk x) = _
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

end CompactEnvelopingInduction

end Langlands.RealReductive
