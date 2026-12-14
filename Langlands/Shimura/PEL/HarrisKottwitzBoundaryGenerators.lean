import Langlands.Shimura.PEL.HarrisKottwitzCotangentBoundary

/-! # Generators and relations of the tangent quotient -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k) {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I (WittVector p k) M.X)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "j" => algebraMap W L
local notation "S" => Module.Dual L M.RationalSpace
local notation "B" => (b.baseChange L).dualBasis
local notation "Φ" => dualF (crystalF M)
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

/-- The basis vectors of the upper lattice given by dual Frobenius. -/
def upperVector (i : I) : upperDual M := by
  refine ⟨(Φ) ((B) i), (dualF_mem_upper M _).mpr ?_⟩
  rw [← dual_baseChange_iff L, dual_integral_span b]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem upperVector_val (i : I) : (upperVector M b i).val = (Φ) ((B) i) := rfl

theorem dualF_smul_witt (a : W) (x : S) :
    (Φ) (a • x) = WittVector.frobeniusEquiv p k a • (Φ) x := by
  rw [← algebraMap_smul L, map_smulₛₗ, ← algebraMap_smul L (WittVector.frobeniusEquiv p k a)]
  exact congrArg (fun z : L => z • (Φ) x)
    (IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) a)

theorem upperVector_sum (x : upperDual M) : ∃ a : I → W, x = ∑ i, a i • upperVector M b i := by
  obtain ⟨y,hy⟩ := (dualF_bijective (crystalF M)).surjective x.val
  have h : (Φ) y ∈ upperDual M := hy.symm ▸ x.property
  rw [dualF_mem_upper, ← dual_baseChange_iff L, dual_integral_span b,
    (B).mem_span_iff_repr_mem W y] at h
  choose a ha using h
  refine ⟨fun i => WittVector.frobeniusEquiv p k (a i), Subtype.ext ?_⟩
  rw [← hy, ← (B).sum_repr y, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha, algebraMap_smul, dualF_smul_witt]
  rfl

/-- Tangent generators obtained from integral period coordinates. -/
def boundaryVector (i : I) : Module.Dual k M.FrobeniusQuotient := boundary M (upperVector M b i)

theorem boundaryVector_span : Submodule.span k (Set.range (boundaryVector M b)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := boundary_surjective M x
  obtain ⟨a,rfl⟩ := upperVector_sum M b y
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem boundaryVector_relation (a : I → W) :
    ∑ i, (ρ) (a i) • boundaryVector M b i = 0 ↔
    (∑ i, a i • (Φ) ((B) i)) ∈ Submodule.span W (Set.range B) := by
  have h := boundary_eq_zero_iff M (∑ i, a i • upperVector M b i)
  rw [← dual_baseChange_iff L, dual_integral_span b, map_sum, Submodule.coe_sum] at h
  simpa only [map_smulₛₗ, Submodule.coe_smul, upperVector_val, boundaryVector] using h

/-- The matrix of `p Φ` in the dual basis, reduced modulo `p`. -/
def boundaryMatrix : Matrix I I k := fun i t => (ρ) (upperLift M (upperVector M b t) (b i))

theorem boundaryMatrix_apply (i t : I) :
    boundaryMatrix M b i t = boundaryVector M b t ((LinearMap.range M.F).mkQ (b i)) := rfl

/-- Values at the images of the integral basis identify the tangent space with
an explicit space of columns. -/
def boundaryCoordinates : Module.Dual k M.FrobeniusQuotient →ₗ[k] (I → k) where
  toFun x i := x ((LinearMap.range M.F).mkQ (b i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
theorem boundaryCoordinates_injective : Function.Injective (boundaryCoordinates M b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (LinearMap.range M.F).mkQ_surjective x
  change f ((LinearMap.range M.F).mkQ x) = 0
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ← quotient_smul M, map_smul,
    show f ((LinearMap.range M.F).mkQ (b i)) = 0 from congrFun hf i, smul_zero]

theorem boundaryVector_relation_iff (a : I → k) :
    ∑ i, a i • boundaryVector M b i = 0 ↔ (boundaryMatrix M b).mulVec a = 0 := by
  have he : boundaryCoordinates M b (∑ i, a i • boundaryVector M b i) =
      (boundaryMatrix M b).mulVec a := by
    funext i
    change (∑ t, a t • boundaryVector M b t) ((LinearMap.range M.F).mkQ (b i)) = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, boundaryMatrix_apply, mul_comm]
  rw [← he, ← map_zero (boundaryCoordinates M b), (boundaryCoordinates_injective M b).eq_iff]

theorem range_boundaryCoordinates : LinearMap.range (boundaryCoordinates M b) =
    Submodule.span k (Set.range (boundaryMatrix M b).col) := by
  rw [← Submodule.map_top, ← boundaryVector_span M b, Submodule.map_span,
    ← Set.range_comp]
  rfl

/-- The dual Frobenius quotient as the column space of the reduction of `p Φ`. -/
def boundaryEquiv : Module.Dual k M.FrobeniusQuotient ≃ₗ[k]
    Submodule.span k (Set.range (boundaryMatrix M b).col) :=
  (LinearEquiv.ofInjective (boundaryCoordinates M b) (boundaryCoordinates_injective M b)).trans
    (LinearEquiv.ofEq _ _ (range_boundaryCoordinates M b))

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
