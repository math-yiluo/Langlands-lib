import Langlands.Global.HermitianPlaneCompact
import Langlands.Global.HermitianPlaneMatch
import Langlands.Global.HermitianWeightedPlane

/-! # Fitting a weighted matrix lattice to a plane level -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Module NumberField Set
open scoped TensorProduct
namespace Langlands.Global.WeilSiegel
open RationalLattice

variable {B D ι : Type} [Ring B] [Algebra ℚ B] [DivisionRing D] [Algebra ℚ D]
    [Module.Finite ℚ B] [Fintype ι] [DecidableEq ι]
    (e : B ≃ₐ[ℚ] Matrix ι ι D) (k : ι → Dˣ)
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "E" => Af ⊗[ℚ] B
local notation "W" => (ι → ι → F)

/-- Weighted matrices of the scaled completed order. -/
def planeGramLattice (Γ : Subring B) (M : ℕ) : AddSubgroup W :=
  (adelicFrameOrder Γ M).map (gramRows e k Af).toAddMonoidHom

theorem mem_planeGramLattice (Γ : Subring B) (M : ℕ) (x : E) :
    gramRows e k Af x ∈ planeGramLattice e k Γ M ↔ x ∈ adelicFrameOrder Γ M := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact (gramRows_injective e k Af h : y = x) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

omit [Module.Finite ℚ B] in
theorem gramRows_surjective : Function.Surjective (gramRows e k Af) := by
  intro x
  let z : Matrix ι ι F := Matrix.of (fun i j => ((1:Af) ⊗ₜ[ℚ] (↑(k i)⁻¹:D)) * x i j)
  refine ⟨(tensorMatrixChart e Af).symm z,?_⟩
  funext i j
  rw [gramRows_apply,AlgEquiv.apply_symm_apply]
  change ((1:Af) ⊗ₜ[ℚ] (k i:D)) * (((1:Af) ⊗ₜ[ℚ] (↑(k i)⁻¹:D)) * x i j) = _
  rw [← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,one_mul,Units.mul_inv,
    Algebra.TensorProduct.one_def.symm,one_mul]

variable [Module.Finite ℚ D] {σ : AlgebraInvolution ℚ B}
    {θ : AlgebraInvolution ℚ D} {Γ : Subring B} {Λ : Subring D}
private local instance {R : Type} [Ring R] [Algebra ℚ R] : TopologicalSpace (Af ⊗[ℚ] R) :=
  moduleTopology Af _
private local instance {R : Type} [Ring R] [Algebra ℚ R] : IsModuleTopology Af (Af ⊗[ℚ] R) := ⟨rfl⟩
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing Af E

theorem compact_open_planeGramLattice (hΓ : σ.IsStableOrder Γ) {M : ℕ} (hM : M ≠ 0) :
    IsCompact (planeGramLattice e k Γ M : Set W) ∧ IsOpen (planeGramLattice e k Γ M : Set W) := by
  let l := LinearEquiv.ofBijective (gramRows e k Af) ⟨gramRows_injective e k Af,gramRows_surjective e k⟩
  let f : E ≃ₜ W := ⟨l.toEquiv, IsModuleTopology.continuous_of_linearMap l.toLinearMap,
    IsModuleTopology.continuous_of_linearMap l.symm.toLinearMap⟩
  obtain ⟨hc,ho⟩ := adelicFrameOrder_compact_open hΓ hM
  exact ⟨hc.image f.continuous,f.isOpenMap _ ho⟩

/-- The image of the order can be fitted between the two entrywise
bounds by adjusting the scalar level by a fixed factor. -/
theorem exists_planeGramLattice_bounds (hΓ : σ.IsStableOrder Γ) (hΛ : θ.IsStableOrder Λ) :
    ∃ l m : ℕ, l ≠ 0 ∧ 0 < m ∧ ∀ n : ℕ, m ∣ n →
      (∀ {A}, A ∈ planeGramLattice e k Γ (n*l) → ∀ i j, A i j ∈ adelicFrameOrder Λ n) ∧
      (∀ {A : W}, (∀ i j, A i j ∈ adelicFrameOrder Λ (n*n)) → A ∈ planeGramLattice e k Γ (n*l)) := by
  let O := finiteAdelicOrder Λ
  let P : AddSubgroup W := {
    carrier := {x | ∀ i j, x i j ∈ O}
    zero_mem' := fun _ _ => O.zero_mem
    add_mem' := fun hx hy i j => O.add_mem (hx i j) (hy i j)
    neg_mem' := fun hx i j => O.neg_mem (hx i j) }
  have hp : (P : Set W) = univ.pi (fun _ => univ.pi (fun _ => (O : Set F))) := by
    ext x
    simp [P,Set.mem_pi]
  obtain ⟨hc,ho⟩ := compact_open_planeOrder hΛ
  have hpc : IsCompact (P : Set W) := by
    rw [hp]; exact isCompact_univ_pi (fun _ => isCompact_univ_pi fun _ => hc)
  have hpo : IsOpen (P : Set W) := by
    rw [hp]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_set_pi finite_univ fun _ _ => ho
  obtain ⟨hg,hg'⟩ := compact_open_planeGramLattice e k hΓ one_ne_zero
  obtain ⟨l,hl,hup⟩ := exists_plane_lattice_multiple _ _ hg hpo
  obtain ⟨r,hr,hlo⟩ := exists_plane_lattice_multiple _ _ hpc hg'
  refine ⟨l,l*r,hl,Nat.pos_of_ne_zero (mul_ne_zero hl hr),fun n hn => ⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ i j
    obtain ⟨y,hy,rfl⟩ := mem_frameScaledOrder.mp hx
    have hy' : gramRows e k Af y ∈ planeGramLattice e k Γ 1 :=
      (mem_planeGramLattice e k Γ 1 y).mpr (mem_frameScaledOrder.mpr ⟨y,hy,one_smul _ _⟩)
    have hu : ∀ i j, (l • gramRows e k Af y) i j ∈ O := hup _ hy'
    refine mem_frameScaledOrder.mpr ⟨_,hu i j,?_⟩
    change _ = gramRows e k Af ((n*l) • y) i j
    rw [map_nsmul,mul_smul]; rfl
  · intro A hA
    choose x hx he using fun i j => mem_frameScaledOrder.mp (hA i j)
    have hA' : (n*n) • x = A := funext fun i => funext fun j => he i j
    obtain ⟨y,hy,hy'⟩ := hlo x hx
    change gramRows e k Af y = r • x at hy'
    obtain ⟨s,hs⟩ := hn
    refine ⟨(n*l) • (s • y), mem_frameScaledOrder.mpr ⟨_,
      (finiteAdelicOrder Γ).toAddSubgroup.nsmul_mem (frameScaledOrder_le hy) s,rfl⟩,?_⟩
    change gramRows e k Af ((n*l) • (s • y)) = A
    rw [map_nsmul,map_nsmul,hy',← mul_smul,← mul_smul,
      show n*l*s*r = n*n by rw [hs]; ring,hA']

end Langlands.Global.WeilSiegel
