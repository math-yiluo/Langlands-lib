import Langlands.Shimura.PEL.HarrisKottwitzBoundaryGenerators

/-! # Reduction of the period matrix and the action on the tangent space -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {O J W L : Type} [CommRing O] [Field J] [Algebra O J] [CommRing W] [Field L]
    [Algebra W L] [IsFractionRing W L] [Algebra J L]
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔
      algebraMap J L a ∈ (algebraMap W L).range)

/-- The integral restriction of the embedding of the period field. -/
def integralEmbedding : O →+* W := by
  have h (x : O) := (hint _).mp (Set.mem_range_self x)
  choose i hi using h
  have inj := IsFractionRing.injective W L
  exact { toFun := i
          map_zero' := inj (by rw [hi]; simp)
          map_one' := inj (by rw [hi]; simp)
          map_add' x y := inj (by simp only [hi, map_add])
          map_mul' x y := inj (by simp only [hi, map_mul]) }

theorem integralEmbedding_spec (x : O) :
    algebraMap W L (integralEmbedding hint x) = algebraMap J L (algebraMap O J x) :=
  ((hint _).mp (Set.mem_range_self x)).choose_spec
end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "F" => crystalF M
variable {J O : Type} [Field J] [Algebra J (FractionRing (WittVector p k))]
  [CommRing O] [IsDomain O] [Algebra O J] [IsFractionRing O J]
  [Algebra O (FractionRing (WittVector p k))] [IsScalarTower O J (FractionRing (WittVector p k))]
  (π : M.RationalSpace →ₗ[FractionRing (WittVector p k)] M.RationalSpace) (r : ℕ)
  (hJ : ∀ a : J, (WittVector.FractionRing.frobenius p k)^[r]
    (algebraMap J (FractionRing (WittVector p k)) a) = algebraMap J (FractionRing (WittVector p k)) a)
  (hc : Function.Commute M.rationalFrobenius π)

variable {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I (WittVector p k) M.X)
    (hb : ∀ i, M.rationalFrobenius^[r] (b.baseChange (FractionRing (WittVector p k)) i) =
      π (b.baseChange (FractionRing (WittVector p k)) i))
    (hfix : ∀ z, (WittVector.FractionRing.frobenius p k)^[r] z = z →
      ∃ a : J, algebraMap J (FractionRing (WittVector p k)) a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔
      algebraMap J (FractionRing (WittVector p k)) a ∈
        (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range)
local notation "D" => fixedDual F π r hJ
local notation "Φ" => fixedF F π r hJ hc
local notation "Λ" => fixedLattice F π r hJ (b.baseChange L) hb hfix O
local notation "B" => fixedBasis F π r hJ (b.baseChange L) hb hfix
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "ι" => integralEmbedding hint

private theorem coordinates_mem (x : Λ) (i : I) :
    (B).repr x.val i ∈ Set.range (algebraMap O J) := by
  have h : x.val ∈ Λ := x.property
  change x.val ∈ Submodule.span O (Set.range B) at h
  rw [(B).mem_span_iff_repr_mem O x.val] at h
  exact h i

/-- Coordinates of a lattice element in the integral period basis. -/
def coordinates (x : Λ) (i : I) : O :=
  Classical.choose (coordinates_mem M π r hJ b hb hfix x i)

theorem coordinates_val (x : Λ) (i : I) :
    algebraMap O J (coordinates M π r hJ b hb hfix x i) = (B).repr x.val i :=
  Classical.choose_spec (coordinates_mem M π r hJ b hb hfix x i)

include hint in
theorem coordinates_eval (x : Λ) (i : I) :
    algebraMap W L ((ι) (coordinates M π r hJ b hb hfix x i)) = x.val.val (1 ⊗ₜ[W] b i) := by
  rw [integralEmbedding_spec, coordinates_val, fixedBasis_repr F π r hJ (b.baseChange L) hb hfix, Module.Basis.baseChange_apply]

/-- The integral matrix whose columns are `p Φ` applied to the period basis. -/
def periodMatrix : Matrix I I O := fun i j =>
  coordinates M π r hJ b hb hfix
    ⟨(p : J) • (Φ) ((B) j), fixedF_mul_p_integral M π r hJ hc b hb hfix hint _
      (Submodule.subset_span (Set.mem_range_self j))⟩ i

theorem periodMatrix_val (i j : I) :
    algebraMap O J (periodMatrix M π r hJ hc b hb hfix hint i j) =
      (B).repr ((p : J) • (Φ) ((B) j)) i :=
  coordinates_val M π r hJ b hb hfix _ i

theorem periodMatrix_witt (i j : I) :
    (ι) (periodMatrix M π r hJ hc b hb hfix hint i j) = upperLift M (upperVector M b j) (b i) := by
  apply IsFractionRing.injective W L
  rw [integralEmbedding_spec, periodMatrix_val, fixedBasis_repr F π r hJ (b.baseChange L) hb hfix, upperLift_spec,
    Module.Basis.baseChange_apply, Submodule.coe_smul, ← algebraMap_smul L,
    map_natCast, LinearMap.smul_apply, smul_eq_mul, upperVector_val]
  change (p : L) * dualF F ((B) j).val _ = _
  rw [fixedBasis_val F π r hJ (b.baseChange L) hb hfix]

theorem periodMatrix_reduction :
    ((ρ).comp (ι)).mapMatrix (periodMatrix M π r hJ hc b hb hfix hint) = boundaryMatrix M b := by
  ext i j
  change (ρ) ((ι) _) = _
  rw [periodMatrix_witt]
  rfl

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
