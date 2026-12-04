import Langlands.Representation.Parabolic.RefinedOppositeJacquetTensor
import Langlands.Representation.Tensor.JacquetAction
import Langlands.Representation.Twist.Definitions

/-! # Normalized coinvariants of an external tensor product -/

noncomputable section

namespace Langlands.FiniteTensor

open RefinedOppositeJacquetTensor (coinvariantsEquiv coinvariantsEquiv_mk_tprod)

universe uR uI uG uV

variable {R : Type uR} [CommRing R] {ι : Type uI} [Fintype ι]
  {G : ι → Type uG} [∀ i, Group (G i)] {V : ι → Type uV}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

variable (U M : ∀ i, Subgroup (G i)) (h : ∀ i, M i ≤ Subgroup.normalizer (U i))

variable (ρ : ∀ i, Representation R (G i) (V i)) (δ : ∀ i, M i →* Rˣ)

/-- The coinvariant comparison intertwines the normalizing actions when their scalar twists
multiply across the blocks. -/
def normalizedExternalCoinvariantsEquiv :
    (twist (productCharacter M δ)
      (Jacquet.action (external ρ) (Subgroup.pi Set.univ U) (Subgroup.pi Set.univ M)
        (productSubgroup_le_normalizer U M h))).Equiv
      ((external fun i => twist (δ i) (Jacquet.action (ρ i) (U i) (M i) (h i))).comp
        (productSubgroupCoordinates M)) :=
  productJacquetActionEquiv ρ U M h δ

@[simp]
theorem normalizedExternalCoinvariantsEquiv_mk_tprod (v : ∀ i, V i) :
    normalizedExternalCoinvariantsEquiv U M h ρ δ
      (Jacquet.mk (external ρ) (Subgroup.pi Set.univ U) (PiTensorProduct.tprod R v)) =
        PiTensorProduct.tprod R (fun i => Jacquet.mk (ρ i) (U i) (v i)) :=
  coinvariantsEquiv_mk_tprod ρ U v

end Langlands.FiniteTensor
