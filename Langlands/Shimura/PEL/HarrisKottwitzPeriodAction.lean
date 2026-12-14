import Langlands.Shimura.PEL.HarrisKottwitzPeriodMatrix

/-! # Endomorphisms on the reduced period lattice -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

variable {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I (WittVector p k) M.X)
    (hb : ∀ i, M.rationalFrobenius^[r] (b.baseChange (FractionRing (WittVector p k)) i) =
      π (b.baseChange (FractionRing (WittVector p k)) i))
    (hfix : ∀ z, (WittVector.FractionRing.frobenius p k)^[r] z = z →
      ∃ a : J, algebraMap J (FractionRing (WittVector p k)) a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔
      algebraMap J (FractionRing (WittVector p k)) a ∈
        (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range)
local notation "D" => fixedDual F π r hJ
local notation "Λ" => fixedLattice F π r hJ (b.baseChange L) hb hfix O
local notation "B" => fixedBasis F π r hJ (b.baseChange L) hb hfix
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "ι" => integralEmbedding hint

variable (a : Module.End (WittVector p k) M.X) (A : Module.End J (fixedDual (crystalF M) π r hJ))
  (ha : ∀ (x : (fixedDual (crystalF M) π r hJ)) (v : M.X),
    (A x).val (1 ⊗ₜ[(WittVector p k)] v) = x.val (1 ⊗ₜ[(WittVector p k)] a v))

include hint ha in
theorem action_mem (x : D) (hx : x ∈ Λ) : A x ∈ Λ := by
  rw [mem_fixedLattice_iff_extend r hJ hfix hint F π b hb, dual_baseChange_iff] at hx ⊢
  intro v
  rw [ha]
  exact hx _

/-- The matrix of a pullback on the integral period lattice. -/
def actionMatrix : Matrix I I O := fun i j =>
  coordinates M π r hJ b hb hfix
    ⟨A ((B) j), action_mem M π r hJ b hb hfix hint a A ha _
      (Submodule.subset_span (Set.mem_range_self j))⟩ i

theorem actionMatrix_val (i j : I) :
    algebraMap O J (actionMatrix M π r hJ b hb hfix hint a A ha i j) =
      (B).repr (A ((B) j)) i := coordinates_val M π r hJ b hb hfix _ i

theorem actionMatrix_witt (i j : I) :
    (ι) (actionMatrix M π r hJ b hb hfix hint a A ha i j) = b.repr (a (b i)) j := by
  apply IsFractionRing.injective W L
  rw [integralEmbedding_spec, actionMatrix_val, fixedBasis_repr F π r hJ (b.baseChange L) hb hfix,
    Module.Basis.baseChange_apply, ha, fixedBasis_val F π r hJ (b.baseChange L) hb hfix,
    Module.Basis.dualBasis_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

local notation "T" => Module.Dual k M.FrobeniusQuotient
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩
local notation "q" => (LinearMap.range M.F).mkQ

/-- Compatibility with the dual action on the Frobenius quotient, tested
on representatives of the quotient. -/
theorem actionMatrix_reduction (f g : T) (hfg : ∀ v, g ((q) v) = f ((q) (a v))) :
    (((ρ).comp (ι)).mapMatrix (actionMatrix M π r hJ b hb hfix hint a A ha)).mulVec
      (boundaryCoordinates M b f) = boundaryCoordinates M b g := by
  ext i
  change ∑ j, (ρ) ((ι) (actionMatrix M π r hJ b hb hfix hint a A ha i j)) * f ((q) (b j)) =
    g ((q) (b i))
  rw [hfg, ← b.sum_repr (a (b i)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [actionMatrix_witt, map_smul, ← quotient_smul M, map_smul, smul_eq_mul]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
