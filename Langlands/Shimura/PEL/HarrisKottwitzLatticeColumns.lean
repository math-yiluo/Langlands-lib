import Langlands.Shimura.PEL.HarrisKottwitzRightImage
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Reduction of integral columns in a spanning matrix representation -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module
open scoped Matrix
variable {O k Λ I V : Type*} [CommRing O] [Field k] [AddCommGroup Λ] [Module O Λ]
  [Fintype I] [AddCommGroup V] [Module k V]

/-- Generators of a lattice whose reductions have the right cardinality to
be a basis of the target over the residue field. -/
structure LatticeColumns (ρ : O →+* k) (v : I → Λ) (q : Λ →+ V) : Prop where
  smul : ∀ a x, q (a • x) = ρ a • q x
  span : Submodule.span k (Set.range q) = ⊤
  card : Fintype.card I = finrank k V
  expand : ∀ x, ∃ c : I → O, ∑ i, c i • v i = x

namespace LatticeColumns
variable {ρ : O →+* k} {v : I → Λ} {q : Λ →+ V} (h : LatticeColumns ρ v q)
include h in
theorem span_of_surjective (g : Λ →+ Λ) (hg : Function.Surjective g)
    (hs : ∀ a : O, ∃ b : O, ∀ x, g (a • x) = b • g x) :
    Submodule.span k (Set.range (fun i => q (g (v i)))) = ⊤ := by
  apply top_unique
  rw [← h.span, Submodule.span_le]
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := hg y
  obtain ⟨c,rfl⟩ := h.expand x
  rw [map_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨b,hb⟩ := hs (c i)
  rw [hb, h.smul]
  exact Submodule.smul_mem _ (ρ b) (Submodule.subset_span (Set.mem_range_self i))

/-- The basis of reduced columns. -/
def basis (h : LatticeColumns ρ v q) : Basis I k V :=
  basisOfTopLeSpanOfCardEqFinrank (fun i => q (v i))
    (h.span_of_surjective (AddMonoidHom.id Λ) Function.surjective_id
      (fun a => ⟨a, fun _ => rfl⟩)).ge h.card

@[simp] theorem basis_apply (i : I) : h.basis i = q (v i) := by
  rw [basis, coe_basisOfTopLeSpanOfCardEqFinrank]

include h in
theorem combine (c : I → O) :
    h.basis.equivFun.symm (fun i => ρ (c i)) = q (∑ i, c i • v i) := by
  simp only [Basis.equivFun_symm_apply, basis_apply, map_sum, h.smul]

end LatticeColumns

namespace LatticeColumns
variable {S : Type*} {n : ℕ}
  {ρ : O →+* k} {v : I → Λ} {q : Λ →+ (S → Matrix (Fin n) (Fin n) k)} (h : LatticeColumns ρ v q)
  {X : Type*} [AddCommGroup X] [Module k X]
local notation "P" => (S → Matrix (Fin n) (Fin n) k)

/-- If the reduced columns are right multiples of a spanning family, the
resulting image in the matrix product is the full principal left ideal. -/
theorem image (d : X →ₗ[k] (I → k)) (N : Matrix I I k)
    (hd : LinearMap.range d = Submodule.span k (Set.range N.col))
    (m : P) (y : I → P) (hy : Submodule.span k (Set.range y) = ⊤)
    (hN : ∀ i, h.basis.equivFun.symm (N.col i) = y i * m) :
    LinearMap.range (h.basis.equivFun.symm.toLinearMap.comp d) =
      LinearMap.range (LinearMap.mulRight k m) := by
  rw [LinearMap.range_comp, hd, Submodule.map_span, ← Set.range_comp]
  have he : h.basis.equivFun.symm.toLinearMap ∘ N.col = (LinearMap.mulRight k m) ∘ y := funext hN
  rw [he, Set.range_comp, ← Submodule.map_span, hy, Submodule.map_top]

theorem intertwine [DecidableEq I] (N : Matrix I I k) (z : P)
    (hN : ∀ i, h.basis.equivFun.symm (N.col i) = z * q (v i)) (x : I → k) :
    h.basis.equivFun.symm (N *ᵥ x) = z * h.basis.equivFun.symm x := by
  have he : h.basis.equivFun.symm.toLinearMap.comp N.mulVecLin =
      (LinearMap.mulLeft k z).comp h.basis.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun k I).ext
    intro i
    change h.basis.equivFun.symm (N *ᵥ Pi.basisFun k I i) = z * h.basis.equivFun.symm (Pi.basisFun k I i)
    rw [Pi.basisFun_apply, Matrix.mulVec_single_one, hN]
    simp [Basis.equivFun_symm_apply, Pi.single_apply]
  exact DFunLike.congr_fun he x

/-- Build the equivariant inclusion from equivariance on a spanning family. -/
def rightImage {Z : Type*} (a : P →ₐ[k] Module.End k X) (m : P) (d : X →ₗ[k] (I → k))
    (hi : Function.Injective d)
    (hr : LinearMap.range (h.basis.equivFun.symm.toLinearMap.comp d) =
      LinearMap.range (LinearMap.mulRight k m))
    (f : Z → P) (hf : Submodule.span k (Set.range f) = ⊤)
    (ht : ∀ z x, h.basis.equivFun.symm (d (a (f z) x)) = f z * h.basis.equivFun.symm (d x)) :
    RightImage a m where
  incl := h.basis.equivFun.symm.toLinearMap.comp d
  inj := h.basis.equivFun.symm.injective.comp hi
  image := hr
  equivariant z x := by
    change h.basis.equivFun.symm (d (a z x)) = z * h.basis.equivFun.symm (d x)
    have hz : z ∈ Submodule.span k (Set.range f) := by rw [hf]; trivial
    induction hz using Submodule.span_induction with
    | mem y hy => obtain ⟨w,rfl⟩ := hy; exact ht w x
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, add_mul]
    | smul c y _ hy => simp only [map_smul, LinearMap.smul_apply, hy, smul_mul_assoc]

end LatticeColumns
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
