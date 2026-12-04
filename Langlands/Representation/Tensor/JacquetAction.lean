import Langlands.Representation.Parabolic.RefinedOppositeJacquetTensor
import Langlands.Representation.Jacquet.SmoothTwist

/-! # The Jacquet action of a product of normalizing subgroups -/

noncomputable section

namespace Langlands.FiniteTensor

universe uR uI uG uV

variable {R : Type uR} [CommRing R] {ι : Type uI} [Fintype ι]
  {G : ι → Type uG} [∀ i, Group (G i)] {V : ι → Type uV}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  (ρ : ∀ i, Representation R (G i) (V i)) (U M : ∀ i, Subgroup (G i))
  (hM : ∀ i, M i ≤ Subgroup.normalizer (U i))
  (χ : ∀ i, M i →* Rˣ)

/-- In the actual product subgroup, take each of the subgroup coordinates. -/
def productSubgroupCoordinates : (Subgroup.pi Set.univ M) →* ∀ i, M i where
  toFun m i := ⟨m.val i, m.property i (Set.mem_univ i)⟩
  map_one' := funext (fun _ => rfl)
  map_mul' _ _ := funext (fun _ => rfl)

omit [Fintype ι] in
include hM in
/-- A product of normalizing subgroups normalizes the product of the
subgroups used to form coinvariants. -/
theorem productSubgroup_le_normalizer :
    Subgroup.pi Set.univ M ≤ Subgroup.normalizer (Subgroup.pi Set.univ U) := by
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx i hi
    exact (Subgroup.mem_normalizer_iff.mp (hM i (hm i hi)) (x i)).mp (hx i hi)
  · intro hx i hi
    exact (Subgroup.mem_normalizer_iff.mp (hM i (hm i hi)) (x i)).mpr (hx i hi)

open Jacquet in
/-- The coinvariant comparison for an external tensor product intertwines
the product-normalized action with the external tensor of the normalized
factor actions. The normalizing characters may be supplied independently
on each block. -/
def productJacquetActionEquiv :
    Representation.Equiv
      (characterTwistedAction (external ρ) (Subgroup.pi Set.univ U)
        (Subgroup.pi Set.univ M) (productSubgroup_le_normalizer U M hM) (productCharacter M χ))
      ((external (fun i => characterTwistedAction (ρ i) (U i) (M i) (hM i) (χ i))).comp
        (productSubgroupCoordinates M)) := by
  let e := RefinedOppositeJacquetTensor.coinvariantsEquiv ρ U
  refine Representation.Equiv.mk e fun m => ?_
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := mk_surjective (external ρ) (Subgroup.pi Set.univ U) x
  let q := mk (external ρ) (Subgroup.pi Set.univ U)
  let α := characterTwistedAction (external ρ) (Subgroup.pi Set.univ U)
    (Subgroup.pi Set.univ M) (productSubgroup_le_normalizer U M hM) (productCharacter M χ)
  let β := external (fun i => characterTwistedAction (ρ i) (U i) (M i) (hM i) (χ i))
  let m' := productSubgroupCoordinates M m
  change e (α m (q v)) = β m' (e (q v))
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul]
    congr 1
    change e (characterTwistedAction _ _ _ _ _ m (mk _ _ (PiTensorProduct.tprod R v))) = _
    rw [characterTwistedAction_mk, map_smul, external_tprod]
    change (productCharacter M χ m : R) •
        RefinedOppositeJacquetTensor.coinvariantsEquiv ρ U
          (q (PiTensorProduct.tprod R (fun i => ρ i (m.val i) (v i)))) =
      β m' (RefinedOppositeJacquetTensor.coinvariantsEquiv ρ U (q (PiTensorProduct.tprod R v)))
    simp only [q, β, RefinedOppositeJacquetTensor.coinvariantsEquiv_mk_tprod, external_tprod,
      characterTwistedAction_mk, MultilinearMap.map_smul_univ, coe_productCharacter]
    rfl
  | add v w hv hw =>
    simp only [map_add, hv, hw]

end Langlands.FiniteTensor
