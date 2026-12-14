import Langlands.Shimura.Unitary.KottwitzIntegralSplit
import Langlands.Shimura.Unitary.SimilitudeCoordinates

/-! # Integral lattices in the coordinates of a similitude -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open IsDedekindDomain Filter Module
open scoped NumberField TensorProduct
open Langlands.Shimura Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.BaseChange.Unitary.IntegralBasis

variable {k B ι κ : Type*} [Field k] [Ring B] [Algebra k B]
  (b : Basis ι k B) (c : Basis κ k B)
  {S : Type*} [CommRing S] [Algebra k S] (O : Subring S)

/-- The basis lattice over a subring of the scalar algebra. -/
def lattice : Set (S ⊗[k] B) := {x | ∀ i, (b.baseChange S).repr x i ∈ O}

theorem coordinate_eq (x : S ⊗[k] B) (i : ι) :
    coordinate b x i = (b.baseChange S).repr x i := by
  have he : Algebra.TensorProduct.basis S b = b.baseChange S := by
    ext j
    rw [Algebra.TensorProduct.basis_apply, Basis.baseChange_apply]
  rw [coordinate, he]

theorem mem_lattice_iff (x : S ⊗[k] B) :
    x ∈ lattice b O ↔ ∀ i, coordinate b x i ∈ O := by
  simp only [coordinate_eq, lattice, Set.mem_ofPred_eq]

theorem similitudeValues_mem_iff (σ : AlgebraInvolution k B)
    (x : (σ.baseChange S).similitudes) :
    (∀ i, σ.similitudeValues b x i ∈ O) ↔
      (x.1.1 : S ⊗[k] B) ∈ lattice b O ∧
      ((x.1.1⁻¹ : (S ⊗[k] B)ˣ) : S ⊗[k] B) ∈ lattice b O ∧
      (x.1.2 : S) ∈ O ∧ ((x.1.2⁻¹ : Sˣ) : S) ∈ O := by
  rw [mem_lattice_iff, mem_lattice_iff]
  constructor
  · intro h
    exact ⟨fun i => h (.unit i), fun i => h (.unitInv i), h .multiplier, h .multiplierInv⟩
  · rintro ⟨hx, hy, ha, hb⟩ (_ | _ | _ | _)
    · apply hx
    · apply hy
    · exact ha
    · exact hb

variable [Fintype ι]

theorem lattice_subset (h : ∀ i j, algebraMap k S (c.repr (b i) j) ∈ O) :
    lattice b O ⊆ lattice c O := by
  intro x hx j
  have he := ofCoordinates_coordinate b x
  rw [← he, ofCoordinates, map_sum, Finsupp.finsetSum_apply]
  apply O.sum_mem
  intro i _
  rw [Basis.baseChange_repr_tmul, Algebra.smul_def]
  exact O.mul_mem (h i j) ((mem_lattice_iff b O x).mp hx i)

theorem lattice_mul_mem (h : ∀ i j r, algebraMap k S (b.repr (b i * b j) r) ∈ O)
    {x y : S ⊗[k] B} (hx : x ∈ lattice b O) (hy : y ∈ lattice b O) :
    x * y ∈ lattice b O := by
  intro r
  rw [← ofCoordinates_coordinate b x, ← ofCoordinates_coordinate b y, ofCoordinates,
    ofCoordinates, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  apply O.sum_mem
  intro i _
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  apply O.sum_mem
  intro j _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Basis.baseChange_repr_tmul, Algebra.smul_def]
  exact O.mul_mem (h i j r) (O.mul_mem ((mem_lattice_iff b O x).mp hx i)
    ((mem_lattice_iff b O y).mp hy j))

/-- The order defined by a basis with integral unit and multiplication coefficients. -/
def order (h₁ : ∀ i, algebraMap k S (b.repr 1 i) ∈ O)
    (h₂ : ∀ i j r, algebraMap k S (b.repr (b i * b j) r) ∈ O) : Subring (S ⊗[k] B) where
  carrier := lattice b O
  one_mem' := by
    intro i
    rw [Algebra.TensorProduct.one_def, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact h₁ i
  mul_mem' := lattice_mul_mem b O h₂
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add, Finsupp.add_apply]
    exact O.add_mem (hx i) (hy i)
  neg_mem' := by
    intro x hx i
    rw [map_neg, Finsupp.neg_apply]
    exact O.neg_mem (hx i)

variable [NumberField k]
local notation "V" => HeightOneSpectrum (𝓞 k)
local notation "K[" v "]" => HeightOneSpectrum.adicCompletion k v
local notation "R[" v "]" => (HeightOneSpectrum.adicCompletionIntegers k v).toSubring

theorem eventually_order :
    ∀ᶠ v : V in cofinite, ∃ U : Subring (K[v] ⊗[k] B),
      (U : Set _) = lattice b R[v] ∧
      ∀ t ∈ R[v], algebraMap K[v] (K[v] ⊗[k] B) t ∈ U := by
  have h₁ := eventually_all.2 fun i => eventually_integralCoefficients (b.repr 1 i)
  have h₂ := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_all.2 fun r => eventually_integralCoefficients (b.repr (b i * b j) r)
  filter_upwards [h₁, h₂] with v hv hw
  refine ⟨order b R[v] hv hw, rfl, ?_⟩
  intro t ht i
  change (b.baseChange K[v]).repr (t ⊗ₜ[k] (1 : B)) i ∈ R[v]
  rw [Basis.baseChange_repr_tmul, Algebra.smul_def]
  exact R[v].mul_mem (hv i) ht

variable [Fintype κ]

universe w

/-- The same finite exceptional set works after extending the completed scalar
field to any commutative algebra, with any subring containing its integers. -/
theorem eventually_lattice_eq_baseChange :
    ∀ᶠ v : V in cofinite, ∀ (T : Type w) [CommRing T] [Algebra k T] [Algebra K[v] T]
      [IsScalarTower k K[v] T] (U : Subring T),
      (∀ t ∈ R[v], algebraMap K[v] T t ∈ U) → lattice b U = lattice c U := by
  have h := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_integralCoefficients (c.repr (b i) j)
  have g := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_integralCoefficients (b.repr (c i) j)
  filter_upwards [h, g] with v hv gv
  intro T _ _ _ _ U hU
  apply Set.Subset.antisymm (lattice_subset b c U _) (lattice_subset c b U _)
  · intro i j
    rw [IsScalarTower.algebraMap_apply k K[v] T]
    exact hU _ (hv i j)
  · intro i j
    rw [IsScalarTower.algebraMap_apply k K[v] T]
    exact hU _ (gv i j)

theorem eventually_lattice_eq :
    ∀ᶠ v : V in cofinite, lattice b R[v] = lattice c R[v] := by
  filter_upwards [eventually_lattice_eq_baseChange b c] with v h
  exact h K[v] R[v] (fun _ ht => ht)

theorem eventually_integralCoordinates_iff :
    ∀ᶠ v : V in cofinite, ∀ x, HasIntegralCoordinates b v x ↔ HasIntegralCoordinates c v x := by
  filter_upwards [eventually_lattice_eq b c] with v h
  intro x
  change x ∈ lattice b R[v] ↔ x ∈ lattice c R[v]
  rw [h]

theorem eventually_similitudeValues_iff (σ : AlgebraInvolution k B) :
    ∀ᶠ v : V in cofinite, ∀ x : (σ.baseChange K[v]).similitudes,
      (∀ i, σ.similitudeValues b x i ∈ R[v]) ↔ (∀ j, σ.similitudeValues c x j ∈ R[v]) := by
  filter_upwards [eventually_lattice_eq b c] with v h
  intro x
  rw [similitudeValues_mem_iff, similitudeValues_mem_iff, h]

theorem eventually_restrictedValues_iff (σ : AlgebraInvolution k B)
    {L α : Type*} [CommRing L] [Algebra k L] [Fintype α] (a : Basis α k L) :
    ∀ᶠ v : V in cofinite, ∀ x : (σ.baseChange (K[v] ⊗[k] L)).similitudes,
      (∀ i, HasIntegralCoordinates a v (σ.similitudeValues b x i)) ↔
      (∀ j, HasIntegralCoordinates a v (σ.similitudeValues c x j)) := by
  filter_upwards [eventually_order a, eventually_lattice_eq_baseChange b c] with v ho h
  obtain ⟨U, hU, ht⟩ := ho
  intro x
  change (∀ i, σ.similitudeValues b x i ∈ lattice a R[v]) ↔
    (∀ j, σ.similitudeValues c x j ∈ lattice a R[v])
  rw [← hU]
  simp only [SetLike.mem_coe, similitudeValues_mem_iff]
  rw [h (K[v] ⊗[k] L) U ht]

end Langlands.BaseChange.Unitary.IntegralBasis
