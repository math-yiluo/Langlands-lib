import Langlands.Representation.RealReductive.RealCartanRankOneCoordinates
import Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot

/-! # Common wall coordinates for the two real Cartan subalgebras -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)

local notation "Z" => rankOneRootKernel α

/-- The coroot gives the normal coordinate on the split side. -/
def splitWallChart : (Z × ℝ) ≃ₗ[ℝ] h := by
  let L : (Z × ℝ) →ₗ[ℝ] h :=
    { toFun := fun p => p.1.val + p.2 • P.coroot
      map_add' := by intro x y; simp [add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, smul_smul] }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z,t⟩ ht
    change z.val + t • P.coroot = 0 at ht
    have he := congrArg (fun x : h => (α x).re) ht
    have hz : (α z.val).re = 0 := z.property
    simp [map_smul, Complex.real_smul, Complex.mul_re, hz, P.coroot_value] at he
    subst t
    simp at ht
    exact Prod.ext ht rfl
  · intro x
    let t := (α x).re / 2
    have hz : x - t • P.coroot ∈ Z := by
      change (α (x - t • P.coroot)).re = 0
      simp [map_smul, Complex.real_smul, Complex.mul_re, P.coroot_value,t]
    exact ⟨(⟨_,hz⟩,t), sub_add_cancel _ _⟩

theorem splitWallChart_apply (p : Z × ℝ) :
    P.splitWallChart p = p.1.val + p.2 • P.coroot := rfl

/-- The compact direction gives the normal coordinate on the transformed side. -/
def compactWallChart : (Z × ℝ) ≃ₗ[ℝ] (P.inverseCayleyCartan hh.1) := by
  let L : (Z × ℝ) →ₗ[ℝ] (P.inverseCayleyCartan hh.1) :=
    { toFun := fun p => ⟨(p.1.val : R.lieAlgebra) + p.2 • P.compactDirection,
        ⟨p.1.val, p.1.property, p.2, rfl⟩⟩
      map_add' := by intro x y; apply Subtype.ext; simp [add_smul]; abel
      map_smul' := by intro r x; apply Subtype.ext; simp [smul_add, smul_smul] }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z,t⟩ ht
    have he := P.inverseCayleyRoot_apply hh.1 (L (z,t)) z.val t rfl
    rw [ht, map_zero] at he
    have ht₀ : t = 0 := by simpa [eq_comm] using he
    subst t
    have hz := congrArg Subtype.val ht
    change (z.val : R.lieAlgebra) + (0 : ℝ) • P.compactDirection = 0 at hz
    rw [zero_smul, add_zero] at hz
    exact Prod.ext (Subtype.ext (Subtype.ext hz)) rfl
  · intro x
    obtain ⟨z,hz,t,he⟩ := (P.mem_inverseCayleyCartan hh.1 x).mp x.property
    exact ⟨(⟨z,hz⟩,t), Subtype.ext he.symm⟩

theorem compactWallChart_apply (p : Z × ℝ) :
    (P.compactWallChart hh p : R.lieAlgebra) =
      (p.1.val : R.lieAlgebra) + p.2 • P.compactDirection := rfl

/-- A rank-one wall point belongs to both Cartan subgroups. -/
def compactWallPoint (hα : R.IsRealCartanRoot h α) {b : R.cartanSubgroup h}
    (hb : IsRankOneCartanWall α b) : R.cartanSubgroup (P.inverseCayleyCartan hh.1) := by
  refine ⟨b.val, R.mem_cartanSubgroup.mpr ?_⟩
  intro x hx
  obtain ⟨z,_,t,rfl⟩ := (P.mem_inverseCayleyCartan hh.1 x).mp hx
  have hE : R.adjoint (b : G) P.positive = P.positive := (P.rankOneWallPositive hh hα hb).property
  have hF : R.adjoint (b : G) (R.daggerLie P.positive) = R.daggerLie P.positive :=
    (P.rankOneWallNegative hh hα hb).property
  rw [map_add, map_smul, R.mem_cartanSubgroup.mp b.property _ z.property, compactDirection,
    map_sub, hE, hF]

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
