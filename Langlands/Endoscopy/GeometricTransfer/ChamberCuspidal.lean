import Langlands.Endoscopy.GeometricTransfer.ChamberElliptic
import Langlands.Endoscopy.GeometricTransfer.ChamberSubspace

/-! # Cuspidal representatives of local tests from elliptic expansions -/

noncomputable section
open Set Filter Topology TopologicalSpace
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber
open RayJet
universe u v w
variable {A : ArchOrbital.{u,v,w}} {D : Type} (charts : D → A.Chamber)

/-- A finite collection of elliptic pieces with disjoint contributing directions. -/
structure EllipticFamily where
  I : Type
  [finite : Finite I]
  piece : I → EllipticPiece charts
  disjoint : ∀ i j, i ≠ j → ∀ d z, (piece i).weight d z ≠ 0 → (piece j).weight d z = 0

namespace EllipticFamily
attribute [local instance] finite
variable {charts} (B : EllipticFamily charts) {C : Submodule ℂ A.Q}

/-- On the remaining directions the entire Taylor expansion vanishes. -/
def FlatOutside (x : A.Q) : Prop := ∀ d z, (∀ i, (B.piece i).weight d z = 0) →
  ∀ n, ((charts d).ray z).read n x = 0

/-- Sum over the elliptic pieces at just one degree. -/
theorem one_degree (lifts : ∀ i, (B.piece i).PolynomialLifts C) {x : A.Q}
    (common : ∀ i, (B.piece i).Common x) (flat : B.FlatOutside x) (n : ℕ) :
    ∃ y ∈ C, ∀ d z m, ((charts d).ray z).read m y =
      if m = n then ((charts d).ray z).read m x else 0 := by
  classical
  let _ := Fintype.ofFinite B.I
  choose y hy he using fun i => (B.piece i).realize_degree (lifts i) (common i) n
  refine ⟨∑ i, y i, C.sum_mem fun i _ => hy i, fun d z m => ?_⟩
  rw [map_sum]
  by_cases h : m = n
  · subst m
    simp only [he, ↓reduceIte]
    by_cases hz : ∀ i, (B.piece i).weight d z = 0
    · simp only [flat d z hz, hz, zero_mul, Finset.sum_const_zero]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      rw [Finset.sum_eq_single i, common i d z hi]
      · intro j _ hji
        rw [B.disjoint i j hji.symm d z hi, zero_mul]
      · simp
  · simp [he, h]

/-- Simultaneously match all chamber polynomials up to any chosen order. -/
theorem match_orders (lifts : ∀ i, (B.piece i).PolynomialLifts C) {x : A.Q}
    (common : ∀ i, (B.piece i).Common x) (flat : B.FlatOutside x) (N : ℕ) :
    ∃ y ∈ C, ∀ d m, m ≤ N →
      homogeneous ((charts d).extend y) m = homogeneous ((charts d).extend x) m := by
  choose y hy he using B.one_degree lifts common flat
  refine ⟨∑ n ∈ Finset.range (N + 1), y n, C.sum_mem fun n _ => hy n,
    fun d m hm => ?_⟩
  obtain ⟨v, hv⟩ := (charts d).nonempty
  apply (homogeneous_analytic _ _).eq_of_eventuallyEq (homogeneous_analytic _ _) (z₀ := v)
  filter_upwards [(charts d).openSet.mem_nhds hv] with z hz
  let u : (charts d).Ω := ⟨z, hz⟩
  change homogeneous _ m u.val = homogeneous _ m u.val
  rw [← (charts d).read_ray _ u, ← (charts d).read_ray _ u, map_sum]
  simp [he, Finset.mem_range, Nat.lt_succ_of_le hm]

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {r : A.tests.Index → ι → F} {k : ι → ℕ}
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [T1Space E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [FirstCountableTopology E] [CompleteSpace E] {P : E →L[ℂ] A.Q}
  [Finite D] [∀ d, FiniteDimensional ℝ (charts d).E]
  {S : Set A.X} (atlas : Atlas charts P r k) (H : A.SmoothParameter S r)
  (M : MultiplierSubspace C P r)

include atlas H M in
theorem realize (lifts : ∀ i, (B.piece i).PolynomialLifts C) {x : A.Q}
    (common : ∀ i, (B.piece i).Common x) (flat : B.FlatOutside x) :
    ∃ y ∈ C, A.localize S y = A.localize S x :=
  atlas.realizeWithin H M x (B.match_orders lifts common flat)

include atlas H M in
/-- The pullback of the joint kernel of the proper local restrictions equals
cuspidal tests plus the germ kernel. Here `L` denotes that pullback. -/
theorem localized (lifts : ∀ i, (B.piece i).PolynomialLifts C) (L : Submodule ℂ A.Q)
    (incl : C ≤ L) (descend : A.germKernel S ≤ L)
    (common : ∀ x ∈ L, ∀ i, (B.piece i).Common x) (flat : ∀ x ∈ L, B.FlatOutside x) :
    C ⊔ A.germKernel S = L := by
  refine le_antisymm (sup_le incl descend) ?_
  intro x hx
  obtain ⟨y, hy, he⟩ := B.realize atlas H M lifts (common x hx) (flat x hx)
  have hz : x - y ∈ A.germKernel S := by
    apply (Submodule.Quotient.eq _).mp
    exact he.symm
  exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hz, by rw [add_comm, sub_add_cancel]⟩

end EllipticFamily
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Chamber
