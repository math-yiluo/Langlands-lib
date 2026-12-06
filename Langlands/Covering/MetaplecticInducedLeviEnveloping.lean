import Langlands.Algebra.EnvelopingMapInjective
import Langlands.Algebra.FiniteProductEnveloping
import Langlands.Algebra.LieCasimir
import Langlands.Automorphic.BlockShapeComplexLieCoordinates
import Langlands.Covering.MetaplecticInducedSliceDifferential

/-! # Block spans in the Levi enveloping algebra -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.LieEnvelopingEquiv
open Langlands.Archimedean.Kostant Langlands.Automorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.ArchimedeanGL NumberField
open scoped Classical LieAlgebra.Pi TensorProduct

universe u

namespace Langlands.Covering.GenuineAutomorphic

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K] [NumberField K] {r : ℕ} (B : BlockShape r)

local notation "L" => (fun i : Fin B.length => ComplexLieAlgebra K (B.size i))
local notation "P" => ComplexLieMatrixPlace K

private def blockLieMatrixCoordinates : (∀ i, L i) →ₗ⁅ℂ⁆ GLProd ℂ (blockRanks B P) where
  toFun X a := complexLieProductMatrixCoordinates K (B.size a.2) (X a.2) a.1
  map_add' X Y := by
    funext a
    exact congrFun (map_add (complexLieProductMatrixCoordinates K (B.size a.2)) (X a.2) (Y a.2)) a.1
  map_smul' c X := by
    funext a
    exact congrFun (map_smul (complexLieProductMatrixCoordinates K (B.size a.2)) c (X a.2)) a.1
  map_lie' := by
    intro X Y
    funext a
    exact congrFun ((complexLieProductMatrixCoordinates K (B.size a.2)).map_lie (X a.2) (Y a.2)) a.1

private def leviLieInclusion : (∀ i, L i) →ₗ⁅ℂ⁆ ComplexLieAlgebra K r :=
  (complexLieProductMatrixCoordinates K r).symm.toLieHom.comp
    ((blockMatrixInclusion B).toLieHom.comp (blockLieMatrixCoordinates K B))

private theorem leviLieInclusion_injective : Function.Injective (leviLieInclusion K B) := by
  intro X Y h
  have hM : blockMatrixInclusion B (blockLieMatrixCoordinates K B X) =
      blockMatrixInclusion B (blockLieMatrixCoordinates K B Y) :=
    (complexLieProductMatrixCoordinates K r).symm.injective h
  funext i
  apply (complexLieProductMatrixCoordinates K (B.size i)).injective
  funext p
  apply Matrix.ext
  intro a b
  change blockLieMatrixCoordinates K B X (p, i) a b =
    blockLieMatrixCoordinates K B Y (p, i) a b
  simpa only [blockMatrixInclusion_apply_index] using
    congrArg (fun M => M p (B.index i a) (B.index i b)) hM

set_option maxHeartbeats 800000 in
private theorem leviLieInclusion_comp_coordinate (i : Fin B.length) :
    (leviLieInclusion K B).comp (dependentCoordinateLieInclusion ℂ L i) =
      blockShapeComplexLieInclusion K B i := by
  apply LieHom.ext
  intro X
  apply (complexLieProductMatrixCoordinates K r).injective
  change complexLieProductMatrixCoordinates K r
    ((complexLieProductMatrixCoordinates K r).symm
      (blockMatrixInclusion B (blockLieMatrixCoordinates K B (Pi.single i X)))) =
    complexLieProductMatrixCoordinates K r (blockShapeComplexLieInclusion K B i X)
  rw [LieEquiv.apply_symm_apply, complexLieProductMatrixCoordinates_blockShapeInclusion]
  apply congrArg (blockMatrixInclusion B)
  funext ⟨p, j⟩
  change complexLieProductMatrixCoordinates K (B.size j) ((Pi.single i X : ∀ l, L l) j) p =
    (Pi.single i (complexLieProductMatrixCoordinates K (B.size i) X p) :
      ∀ l, Matrix (Fin (B.size l)) (Fin (B.size l)) ℂ) j
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
    rfl

private theorem leviLieInclusion_apply (X : ∀ i, L i) :
    leviLieInclusion K B X = ∑ i, blockShapeComplexLieInclusion K B i (X i) := by
  conv_lhs => rw [← Finset.univ_sum_single X]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    DFunLike.congr_fun (leviLieInclusion_comp_coordinate K B i) (X i)

private theorem orderedEnvelopingProduct_image (D : ∀ i, EnvelopingAlgebra K (B.size i)) :
    map (leviLieInclusion K B) (orderedEnvelopingProduct ℂ L D) = orderedBlockEnveloping B D := by
  rw [orderedEnvelopingProduct, map_list_prod, List.map_ofFn, orderedBlockEnveloping]
  congr 1
  apply congrArg List.ofFn
  funext i
  change ((map (leviLieInclusion K B)).comp (map (dependentCoordinateLieInclusion ℂ L i))) (D i) =
    blockShapeEnvelopingInclusion K B i (D i)
  rw [map_comp, leviLieInclusion_comp_coordinate]
  rfl

private def diagonalBlock (X : ArchimedeanMatrix K r) (i : Fin B.length) :
    RealLieAlgebra K (B.size i) :=
  (realLieAlgebraToMatrix K (B.size i)).symm (X.submatrix (B.index i) (B.index i))

omit [NumberField K] in
private theorem sum_blockShapeRealLieInclusion (X : leviMatrices K B) :
    (∑ i, blockShapeRealLieInclusion K B i (diagonalBlock K B X.val i)) =
      (realLieAlgebraToMatrix K r).symm X.val := by
  apply (realLieAlgebraToMatrix K r).injective
  rw [map_sum, LinearEquiv.apply_symm_apply]
  simp only [blockShapeRealLieInclusion_matrix, diagonalBlock, LinearEquiv.apply_symm_apply]
  let A : (∀ i, ArchimedeanMatrix K (B.size i)) →ₗ[ℝ] ArchimedeanMatrix K r :=
    (Matrix.reindexLinearEquiv ℝ (mixedEmbedding.mixedSpace K) B.indexEquiv B.indexEquiv).toLinearMap
      ∘ₗ { toFun := Matrix.blockDiagonal'
           map_add' := Matrix.blockDiagonal'_add
           map_smul' := Matrix.blockDiagonal'_smul }
  change (∑ i, A (Pi.single i (X.val.submatrix (B.index i) (B.index i)))) = X.val
  rw [← map_sum, Finset.univ_sum_single]
  apply Matrix.ext
  intro a b
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective b
  change Matrix.blockDiagonal' (fun l => X.val.submatrix (B.index l) (B.index l))
    (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)) (B.indexEquiv.symm (B.indexEquiv ⟨j, b⟩)) = _
  simp only [Equiv.symm_apply_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    exact (X.property _ _ (by simpa only [BlockShape.coordinateBlock, Equiv.symm_apply_apply]
      using hij)).symm

omit [NumberField K] in
private theorem blockShapeRealLieInclusion_mem (i : Fin B.length) (Y : RealLieAlgebra K (B.size i)) :
    realLieAlgebraToMatrix K r (blockShapeRealLieInclusion K B i Y) ∈ leviMatrices K B := by
  rw [blockShapeRealLieInclusion_matrix]
  intro a b hab
  obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective b
  change Matrix.blockDiagonal' (Pi.single i (realLieAlgebraToMatrix K (B.size i) Y))
    (B.indexEquiv.symm (B.indexEquiv ⟨j, a⟩)) (B.indexEquiv.symm (B.indexEquiv ⟨l, b⟩)) = 0
  simp only [BlockShape.coordinateBlock, Equiv.symm_apply_apply] at hab ⊢
  exact Matrix.blockDiagonal'_apply_ne _ _ _ hab

omit [NumberField K] in
private theorem block_generator_mem (i : Fin B.length) (X : L i) :
    envelopingGenerator K r (blockShapeComplexLieInclusion K B i X) ∈
      leviEnvelopingSubalgebra K B := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    simpa only [map_add] using (leviEnvelopingSubalgebra K B).add_mem hX hY
  | tmul z Y =>
    have hX : envelopingGenerator K r (complexify K r (blockShapeRealLieInclusion K B i Y)) ∈
        leviEnvelopingSubalgebra K B := by
      apply Algebra.subset_adjoin
      exact ⟨⟨_, blockShapeRealLieInclusion_mem K B i Y⟩, by
        simp only [LinearEquiv.symm_apply_apply]⟩
    rw [show (z ⊗ₜ[ℝ] Y : L i) = z • complexify K (B.size i) Y by
      rw [complexify_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    rw [map_smul, map_smul, blockShapeComplexLieInclusion_complexify]
    exact Subalgebra.smul_mem _ hX z

private theorem leviEnveloping_range :
    (map (leviLieInclusion K B)).range = leviEnvelopingSubalgebra K B := by
  apply le_antisymm
  · rw [← Algebra.map_top, ← LieCasimir.enveloping_adjoin_range, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
    rw [map_generator, leviLieInclusion_apply]
    change envelopingGenerator K r (∑ i, blockShapeComplexLieInclusion K B i (X i)) ∈ _
    rw [map_sum]
    exact Subalgebra.sum_mem _ fun i _ => block_generator_mem K B i (X i)
  · apply Algebra.adjoin_le
    rintro _ ⟨X, rfl⟩
    let Y (i : Fin B.length) := complexify K (B.size i) (diagonalBlock K B X.val i)
    refine ⟨UniversalEnvelopingAlgebra.ι ℂ Y, ?_⟩
    change map (leviLieInclusion K B) (UniversalEnvelopingAlgebra.ι ℂ Y) =
      envelopingGenerator K r (complexify K r ((realLieAlgebraToMatrix K r).symm X.val))
    rw [map_generator, leviLieInclusion_apply]
    change envelopingGenerator K r (∑ i, blockShapeComplexLieInclusion K B i (Y i)) = _
    simp only [Y, blockShapeComplexLieInclusion_complexify, ← map_sum,
      sum_blockShapeRealLieInclusion]

private theorem leviEnveloping_injective : Function.Injective (map (leviLieInclusion K B)) := by
  have finiteRank (n : ℕ) : FiniteDimensional ℂ (ComplexLieAlgebra K n) :=
    FiniteDimensional.of_injective
      (complexLieProductMatrixCoordinates K n).toLinearEquiv.toLinearMap
      (complexLieProductMatrixCoordinates K n).injective
  let : ∀ i : Fin B.length, FiniteDimensional ℂ (L i) := fun i => finiteRank (B.size i)
  let := finiteRank r
  exact UniversalEnveloping.lift_comp_injective (leviLieInclusion K B)
    (leviLieInclusion_injective K B)

/-- The product of operators from the diagonal blocks belongs to the Levi enveloping algebra. -/
theorem orderedBlockEnveloping_mem (D : ∀ i, EnvelopingAlgebra K (B.size i)) :
    orderedBlockEnveloping B D ∈ leviEnvelopingSubalgebra K B := by
  rw [← leviEnveloping_range, ← orderedEnvelopingProduct_image K B]
  exact ⟨_, rfl⟩

/-- Every Levi enveloping operator is a linear combination of ordered block products. -/
theorem mem_span_orderedBlockEnveloping {D : EnvelopingAlgebra K r}
    (hD : D ∈ leviEnvelopingSubalgebra K B) :
    D ∈ Submodule.span ℂ (Set.range (orderedBlockEnveloping (K := K) B)) := by
  rw [← leviEnveloping_range] at hD
  obtain ⟨D', rfl⟩ := hD
  change map (leviLieInclusion K B) D' ∈ _
  have h := Submodule.mem_map_of_mem (f := (map (leviLieInclusion K B)).toLinearMap)
    (mem_span_orderedEnvelopingProduct ℂ L D')
  rw [Submodule.map_span, ← Set.range_comp'] at h
  simpa only [AlgHom.toLinearMap_apply, orderedEnvelopingProduct_image] using h

/-- Every central Levi operator is a linear combination of ordered products of block-central
operators. -/
theorem leviCenterInclusion_mem_span_orderedBlockEnveloping (z : LeviEnvelopingCenter K B) :
    leviCenterInclusion K B z ∈ Submodule.span ℂ (Set.range fun D :
      ∀ i, Subalgebra.center ℂ (EnvelopingAlgebra K (B.size i)) =>
        orderedBlockEnveloping B (fun i => (D i).val)) := by
  let E := (AlgEquiv.ofInjective (map (leviLieInclusion K B)) (leviEnveloping_injective K B)).trans
    (Subalgebra.equivOfEq _ _ (leviEnveloping_range K B))
  obtain ⟨z', hz⟩ := (center E).surjective z
  have hz' : map (leviLieInclusion K B) z'.val = leviCenterInclusion K B z :=
    congrArg (leviCenterInclusion K B) hz
  have h := Submodule.mem_map_of_mem (f := (map (leviLieInclusion K B)).toLinearMap)
    (center_val_mem_span_orderedEnvelopingProduct ℂ L z')
  rw [Submodule.map_span, ← Set.range_comp'] at h
  simpa only [AlgHom.toLinearMap_apply, orderedEnvelopingProduct_image, hz'] using h

end Langlands.Covering.GenuineAutomorphic
