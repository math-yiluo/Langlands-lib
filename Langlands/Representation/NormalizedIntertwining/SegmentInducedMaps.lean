import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Parabolic.InducedMapSurjectivity
import Langlands.Representation.Classification.IrreducibleProductEmbedding

/-!
# Inducing the blockwise image factorizations

An intertwining map on each original block induces a map on the product
with any common list of source and target twists. The compact restriction is
the pointwise application of the tensor product of the original block maps.
This is the algebraic image factorization used for the reversal of segments.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π J π' : Blocks.{uF, uV} T B}

/-- First twist each block map by its block parameter and then induce the tensor product. -/
def inducedBlockMap
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (s : Fin B.length → ℂ) : InducedMap T B π s π' s :=
  letI := T.topology
  T.normalizedProductInducedMap B (fun i =>
    twistIntertwining (T.determinantComplexPower (B.size i) (s i)) (a i))

/-- Apply the tensor product of the block maps to the compact restrictions. -/
def compactBlockMap
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation) :
    CompactChart T B π →ₗ[ℂ] CompactChart T B π' where
  toFun f k := PiTensorProduct.map (fun i => (a i).toLinearMap) (f k)
  map_add' f g := funext fun _ => map_add _ _ _
  map_smul' c f := by
    funext k
    exact (PiTensorProduct.map (fun i => (a i).toLinearMap)).map_smul c (f k)

theorem inducedEval_inducedBlockMap
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval (inducedBlockMap a s f) g =
      PiTensorProduct.map (fun i => (a i).toLinearMap) (inducedEval f g) :=
  rfl

theorem compactRestriction_inducedBlockMap
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (s : Fin B.length → ℂ) (f : induced T B π s) :
    compactRestriction (inducedBlockMap a s f) = compactBlockMap a (compactRestriction f) :=
  rfl

theorem inducedBlockMap_surjective
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (ha : ∀ i, letI := T.topology; Function.Surjective (a i)) (s : Fin B.length → ℂ) :
    Function.Surjective (inducedBlockMap a s) := by
  let := T.topology
  exact Classification.normalizedProductMap_surjective F T B
    (twistedBlocks T B π s) (twistedBlocks T B π' s) _ ha

theorem inducedBlockMap_injective
    (a : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π' i).representation)
    (ha : ∀ i, letI := T.topology; Function.Injective (a i)) (s : Fin B.length → ℂ) :
    Function.Injective (inducedBlockMap a s) := by
  let := T.topology
  exact T.normalizedParabolicInducedMap_injective B _
    (FiniteTensor.externalMap_injective
      (fun i => twistIntertwining (T.determinantComplexPower (B.size i) (s i)) (a i)) ha)

theorem compactBlockMap_comp
    (d : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (J i).representation)
    (e : ∀ i, letI := T.topology; (J i).representation.IntertwiningMap (π' i).representation) :
    letI := T.topology
    compactBlockMap (π := π) (π' := π') (fun i => (e i).comp (d i)) =
      (compactBlockMap e).comp (compactBlockMap d) := by
  let := T.topology
  apply LinearMap.ext
  intro f
  funext k
  let dL := fun i => (d i).toLinearMap
  let eL := fun i => (e i).toLinearMap
  exact DFunLike.congr_fun (PiTensorProduct.map_comp (f := dL) (g := eL)) (f k)

section Image

variable {H : Type*} [Group H] {X Y Z : Type uV}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  {ρ : Representation ℂ H X} {τ : Representation ℂ H Y} {υ : Representation ℂ H Z}

/-- A specified equivalence from the image to a block representation yields an
actual surjection to that block and an actual injection into the target. -/
theorem exists_imageFactorization (A : ρ.IntertwiningMap τ) (E : A.range.toRepresentation.Equiv υ) :
    ∃ (d : ρ.IntertwiningMap υ) (e : υ.IntertwiningMap τ),
      Function.Surjective d ∧ Function.Injective e ∧ e.comp d = A := by
  let q : ρ.IntertwiningMap A.range.toRepresentation :=
    { toLinearMap := A.toLinearMap.rangeRestrict
      isIntertwining' := by
        intro g
        ext x
        exact Representation.IntertwiningMap.isIntertwining ρ τ A g x }
  let j : A.range.toRepresentation.IntertwiningMap τ :=
    { toLinearMap := A.range.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  refine ⟨E.toIntertwiningMap.comp q, j.comp E.symm.toIntertwiningMap, ?_, ?_, ?_⟩
  · exact E.surjective.comp (LinearMap.surjective_rangeRestrict _)
  · exact Subtype.val_injective.comp E.symm.injective
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change (E.symm (E (q x))).val = A x
    rw [E.symm_apply_apply]
    rfl

end Image

end Langlands.NormalizedIntertwining
