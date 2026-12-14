import Langlands.BaseChange.Unitary.SimilitudeIntegralBasis
import Langlands.Shimura.Unitary.PlaceTensorDecomposition
import Langlands.Global.AdelicFunctoriality.IntegralTensorEquiv

/-! # Integral bases and relative decomposition into completed factors -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module Filter
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.AlgebraInvolution

namespace Langlands.BaseChange.Unitary.IntegralBasis

variable {k L ι : Type*} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] (a : Basis ι k L)
local notation "V" => HeightOneSpectrum (𝓞 k)
local notation "K[" v "]" => HeightOneSpectrum.adicCompletion k v
local notation "R[" v "]" => (HeightOneSpectrum.adicCompletionIntegers k v).toSubring

theorem eventually_above (k : Type*) [Field k] [NumberField k] [Algebra k L]
    {P : HeightOneSpectrum (𝓞 L) → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ w : FinitePlacesAbove L v, P w.1 := by
  have hf := (eventually_cofinite.mp h).image (fun w => w.under (𝓞 k))
  apply eventually_cofinite.mpr (hf.subset _)
  intro v hv
  push Not at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w.1, hw, finitePlacesAbove_under v w⟩

variable [Fintype ι]

/-- Outside a finite set the coordinates of every global integer are locally integral. -/
theorem eventually_integer_coordinates :
    ∀ᶠ v : V in cofinite, ∀ (z : 𝓞 L) i,
      algebraMap k K[v] (a.repr (algebraMap (𝓞 L) L z) i) ∈ R[v] := by
  let b := RingOfIntegers.basis L
  have h := eventually_all.2 fun j => eventually_all.2 fun i =>
    eventually_integralCoefficients (a.repr (algebraMap (𝓞 L) L (b j)) i)
  filter_upwards [h] with v hv
  intro z i
  rw [← b.sum_repr z, map_sum, map_sum, Finsupp.finsetSum_apply, map_sum]
  apply R[v].sum_mem
  intro j _
  rw [map_zsmul, map_zsmul, Finsupp.smul_apply, map_zsmul]
  exact R[v].zsmul_mem (hv j i) _

theorem eventually_finiteTensorMap_iff :
    ∀ᶠ v : V in cofinite, ∀ x : K[v] ⊗[k] L, HasIntegralCoordinates a v x ↔
      ∀ w : FinitePlacesAbove L v, finiteTensorMap v x w ∈ w.1.adicCompletionIntegers L := by
  have h := eventually_above k (eventually_all.2 fun i => eventually_integralCoefficients (a i))
  filter_upwards [h, eventually_integer_coordinates a] with v hv hw
  intro x
  constructor
  · intro hx w
    rw [← ofCoordinates_coordinate a x, ofCoordinates, map_sum, Finset.sum_apply]
    refine (w.1.adicCompletionIntegers L).toSubring.sum_mem fun i _ => ?_
    rw [finiteTensorMap_tmul, coordinate_eq]
    exact (w.1.adicCompletionIntegers L).toSubring.mul_mem
      ((FiniteExtension.completionMap_mem_integers_iff v w.1 _).mpr (hx i)) (hv w i)
  · intro hx
    have hy : finiteTensorMap v x ∈ Set.pi Set.univ (fun w : FinitePlacesAbove L v =>
        (w.1.adicCompletionIntegers L : Set (w.1.adicCompletion L))) := fun w _ => hx w
    rw [← (integralLocalTensorComparison k L v).2.1] at hy
    obtain ⟨z, hz⟩ := hy
    have he : integralTensorTransport L v (integralTensorInclusion L v z) = x := by
      apply ((completedTensorComparison k L).1 v).injective
      rw [finiteTensorMap_integralTensorTransport]
      exact hz
    rw [← he]
    clear he hz hx x
    intro i
    induction z using TensorProduct.inductionOn with
    | add z t hz ht =>
      rw [map_add, map_add, map_add, Finsupp.add_apply]
      exact R[v].add_mem hz ht
    | tmul z t =>
      rw [integralTensorInclusion_tmul, integralTensorTransport_tmul, Basis.baseChange_repr_tmul,
        Algebra.smul_def]
      exact R[v].mul_mem (hw z i) t.2

variable {B κ : Type*} [Ring B] [Algebra k B] [Algebra L B] [IsScalarTower k L B]
  (b : Basis κ L B)

/-- An algebra coordinate relative to the intermediate field, with scalars extended
at a place of the ground field. -/
def towerCoordinate (v : V) (i : κ) : K[v] ⊗[k] B →ₗ[K[v]] K[v] ⊗[k] L :=
  ((b.coord i).restrictScalars k).baseChange K[v]

omit [Fintype ι] [NumberField L] in
theorem towerCoordinate_repr (v : V) (x : K[v] ⊗[k] B) (i : κ) (j : ι) :
    (a.baseChange K[v]).repr (towerCoordinate b v i x) j =
      ((a.smulTower b).baseChange K[v]).repr x (j, i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul t x =>
    simp only [towerCoordinate, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      Basis.coord_apply, Basis.baseChange_repr_tmul, Basis.smulTower_repr_mk]

theorem finiteTensorMap_towerCoordinate (v : V) (x : K[v] ⊗[k] B) (i : κ)
    (w : FinitePlacesAbove L v) :
    finiteTensorMap v (towerCoordinate b v i x) w =
    (b.baseChange (w.1.adicCompletion L)).repr (PlaceTensor.placeTensorEquiv v B x w) i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
  | tmul t x =>
    simp only [towerCoordinate, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      Basis.coord_apply, finiteTensorMap_tmul, PlaceTensor.placeTensorEquiv_tmul,
      Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]

/-- The basis lattice over the ground field decomposes into the product of
basis lattices over all places above it, outside a finite set. -/
theorem eventually_placeTensorEquiv_iff :
    ∀ᶠ v : V in cofinite, ∀ x : K[v] ⊗[k] B, HasIntegralCoordinates (a.smulTower b) v x ↔
      ∀ w : FinitePlacesAbove L v,
        HasIntegralCoordinates b w.1 (PlaceTensor.placeTensorEquiv v B x w) := by
  filter_upwards [eventually_finiteTensorMap_iff a] with v hv
  intro x
  constructor
  · intro hx w i
    rw [← finiteTensorMap_towerCoordinate]
    exact (hv _).mp (fun j => by rw [towerCoordinate_repr]; exact hx (j, i)) w
  · rintro hx ⟨j, i⟩
    rw [← towerCoordinate_repr]
    apply (hv _).mpr _ j
    intro w
    rw [finiteTensorMap_towerCoordinate]
    exact hx w i

/-- A ground-field basis can be chosen independently of the basis over the
intermediate field. -/
theorem eventually_places_iff [Fintype κ] {α : Type*} [Fintype α] (c : Basis α k B) :
    ∀ᶠ v : V in cofinite, ∀ x : K[v] ⊗[k] B, HasIntegralCoordinates c v x ↔
      ∀ w : FinitePlacesAbove L v,
        HasIntegralCoordinates b w.1 (PlaceTensor.placeTensorEquiv v B x w) := by
  let a := finBasis k L
  filter_upwards [eventually_integralCoordinates_iff c (a.smulTower b),
    eventually_placeTensorEquiv_iff a b] with v h₁ h₂
  exact fun x => (h₁ x).trans (h₂ x)

end Langlands.BaseChange.Unitary.IntegralBasis
