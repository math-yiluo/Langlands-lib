import Langlands.Geometry.FormalGroup.PrimitiveExpansion
import Langlands.Geometry.FormalGroup.PrimitiveBaseChangeTensor
import Langlands.Geometry.FormalGroup.DieudonneCovectorCoordinateRecursion

noncomputable section
open scoped TensorProduct
namespace Langlands.DieudonneCovectors
open WittCovector

universe u
variable (p : ℕ) [Fact p.Prime] (k K : Type u)
    [Field k] [CharP k p] [PerfectRing k p] [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
    (A : Type u) [CommRing A] [Bialgebra k A] [CharP A p] [Module.Finite k A] [Coalgebra.IsCocomm k A]
    (B : Type u) [CommRing B] [Bialgebra K B] [CharP B p]
local notation "W" => WittVector p
local instance comparisonScalar : Algebra (W k) (W K) := (WittVector.map (algebraMap k K)).toAlgebra

/-- A comparison on primitives given by extension of coordinates is bijective
when the original primitives have bounded `p`-power exponent. -/
theorem primitiveExpansion_bijective (e : (K ⊗[k] A) ≃ₐc[K] B)
    (f : W K ⊗[W k] ↥(primitives p k A) →ₗ[W K] ↥(primitives p K B))
    (hf : ∀ (x : primitives p k A) (j : ℕ),
      (f (1 ⊗ₜ[W k] x)).val.coeff j = e (1 ⊗ₜ[k] x.val.coeff j))
    (n : ℕ) (hn : ∀ x : primitives p k A, p ^ n • x = 0) : Function.Bijective f := by
  let : CharP (K ⊗[k] A) p := bialgebraCharP p K _
  let t := map p K e.symm.toBialgHom
  let g := (primitives p K (K ⊗[k] A)).subtype.comp t
  let L := g.comp f
  have hL (x : primitives p k A) : L (1 ⊗ₜ[W k] x) =
      Full.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) x.val := by
    ext j
    change e.symm ((f (1 ⊗ₜ[W k] x)).val.coeff j) = 1 ⊗ₜ[k] x.val.coeff j
    rw [hf, e.symm_apply_apply]
  refine ⟨fun x y h => primitiveExpansion_injective p k K A L hL n hn (congrArg g h), ?_⟩
  intro y
  have hz (x : primitives p k A) (hx : x.val.coeff 0 = 0) : x = 0 :=
    coeff_zero_injective p k hx
  obtain ⟨z,hz'⟩ := primitiveExpansion_preimage p k K A L hL hz (t y).val
    ((mem_primitives_tensor_iff p k K A).mp (t y).property)
  exact ⟨z, map_injective p K e.symm.toBialgHom e.symm.injective (Subtype.ext hz')⟩

end Langlands.DieudonneCovectors
