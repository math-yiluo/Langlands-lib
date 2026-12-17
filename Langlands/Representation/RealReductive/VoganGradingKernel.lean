import Langlands.Representation.RealReductive.VoganGradingMultiplicity
import Langlands.Representation.RealReductive.VoganCompactSymmetric

/-! # Comparing adjoint multiplicities by the Cartan involution -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open LieAlgebra Module Zuckerman
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan
variable (x : R.kAlgebra) (r : ℝ)
local notation "E" => End.eigenspace (ad ℂ (L) x.val) (r : ℂ)
local notation "F" => End.eigenspace (ad ℂ R.kAlgebra x) (r : ℂ)

/-- Twice the compact projection on one eigenspace. -/
def compactProjection : (E) →ₗ[ℂ] (F) where
  toFun y := ⟨⟨y.val + θ y.val, by
    apply R.mem_kAlgebra_iff_complexLieCartan.mpr
    rw [map_add, R.complexLieCartan_involutive, add_comm]⟩, by
    have hy : ⁅(x : L),y.val⁆ = (r : ℂ) • y.val := End.mem_eigenspace_iff.mp y.property
    apply End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    change ⁅(x : L),y.val + θ y.val⁆ = (r : ℂ) • (y.val + θ y.val)
    have ht := congrArg (θ) hy
    rw [LieEquiv.map_lie, R.mem_kAlgebra_iff_complexLieCartan.mp x.property, map_smul] at ht
    rw [lie_add (x : L) (y.val : L) (θ y.val),hy,ht,smul_add]⟩
  map_add' y z := by
    apply Subtype.ext; apply Subtype.ext
    change y.val + z.val + θ (y.val + z.val) = y.val + θ y.val + (z.val + θ z.val)
    rw [map_add, add_add_add_comm]
  map_smul' c y := by
    apply Subtype.ext; apply Subtype.ext
    change c • y.val + θ (c • y.val) = c • (y.val + θ y.val)
    rw [map_smul,smul_add]

variable {x}

/-- The compact projections of the vector and of its bracket with a commuting
    element, at the same eigenvalue. -/
def gradingPair {H : L} (hc : ⁅(x : L),H⁆ = 0) : (E) →ₗ[ℂ] (F) × (F) :=
  let a : (E) →ₗ[ℂ] (E) := (ad ℂ (L) H).restrict (p := E) (q := E) (by
    intro y hy
    have he : ⁅(x : L),y⁆ = (r : ℂ) • y := End.mem_eigenspace_iff.mp hy
    apply End.mem_eigenspace_iff.mpr
    change ⁅(x : L),⁅H,y⁆⁆ = (r : ℂ) • ⁅H,y⁆
    rw [leibniz_lie,hc,zero_lie,zero_add,he]
    exact map_smul (ad ℂ (L) H) (r : ℂ) y)
  (compactProjection x r).prod ((compactProjection x r).comp a)

theorem gradingPair_ker {H : L} (hc : ⁅(x : L),H⁆ = 0) (hH : H ∈ minusSpace R)
    (y : E) (hy : y ∈ LinearMap.ker (gradingPair (x := x) r hc)) :
    y.val ∈ minusSpace R ∧ ⁅H,y.val⁆ = 0 := by
  have h := LinearMap.mem_ker.mp hy
  have h1 : y.val + θ y.val = 0 := congrArg (fun z : (F) × (F) => z.1.val.val) h
  have h2 : ⁅H,y.val⁆ + θ ⁅H,y.val⁆ = 0 := congrArg (fun z : (F) × (F) => z.2.val.val) h
  have ht : θ y.val = -y.val := eq_neg_of_add_eq_zero_right h1
  change θ H = -H at hH
  rw [LieEquiv.map_lie,hH,ht,neg_lie,lie_neg,neg_neg,← two_smul ℂ] at h2
  exact ⟨ht,(smul_eq_zero.mp h2).resolve_left (two_ne_zero' ℂ)⟩

set_option maxHeartbeats 500000 in
theorem adMultiplicity_le_of_kernel {H : L} (hc : ⁅(x : L),H⁆ = 0) (hH : H ∈ minusSpace R)
    {D : Submodule ℂ (L)} {n : ℕ} (hd : finrank ℂ D ≤ n)
    (hk : ∀ y : L, ⁅(x : L),y⁆ = (r : ℂ) • y → y ∈ minusSpace R → ⁅H,y⁆ = 0 → y ∈ D) :
    adMultiplicity x.val r ≤ 2 * adMultiplicity x r + n := by
  let f := gradingPair (x := x) r hc
  let g : LinearMap.ker f →ₗ[ℂ] D := ((E).subtype.comp (LinearMap.ker f).subtype).codRestrict D
    fun y => by
      obtain ⟨ht,hc'⟩ := gradingPair_ker (x := x) r hc hH y.val y.property
      exact hk y.val.val (End.mem_eigenspace_iff.mp y.val.property) ht hc'
  have hi : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun a : D => a.val) e))
  unfold adMultiplicity
  rw [two_mul, ← finrank_prod, ← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (LinearMap.range f).finrank_le
    ((LinearMap.finrank_le_finrank_of_injective hi).trans hd)

end Langlands.RealReductive.VoganLieResolution
