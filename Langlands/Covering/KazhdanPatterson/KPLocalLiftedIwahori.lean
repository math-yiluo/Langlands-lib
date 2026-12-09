import Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates
import Langlands.BaseChange.RotationCosetTables
import Langlands.Covering.BorelBruhatCosets
import Langlands.Covering.KazhdanPatterson.KPIwahoriLongestCell
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors

/-! # The lifted upper Iwahori at a finite place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory NumberField IsDedekindDomain ValuativeRel Langlands.GeneralLinear
open BushnellKutzko.SplitTypeJacquet
open Langlands.BaseChange.RotationCosetTables
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section MatrixIwahori

variable {F : Type*} [Field F] [ValuativeRel F] {r : ℕ}

local notation "O" => Valuation.integer (valuation F)
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin r) O
local notation "I" => J0 F (blkOf (BlockShape.singletons r))

/-- In the integral subgroup, each upper triangular matrix belongs to the upper Iwahori. -/
theorem mem_iwahori_of_mem_integralSubgroup_of_mem_upperTriangular
    {g : GeneralLinear r F} (hg : g ∈ K) (htri : g ∈ upperTriangularSubgroup r F) : g ∈ I := by
  cases r with
  | zero =>
    rw [show g = 1 from Subsingleton.elim _ _]
    exact one_mem _
  | succ m =>
    obtain ⟨h, hi⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ g).mp hg
    have hinv := (upperTriangularSubgroup (m + 1) F).inv_mem htri
    rw [mem_upperTriangularSubgroup_iff] at htri hinv
    exact ⟨(BaseChange.IwahoriSliceTrace.inOrd_singletons_iff _).mpr
      ⟨h, fun i j hij => by rw [htri i j hij, map_zero]; exact zero_lt_one⟩,
      (BaseChange.IwahoriSliceTrace.inOrd_singletons_iff _).mpr
      ⟨hi, fun i j hij => by rw [hinv i j hij, map_zero]; exact zero_lt_one⟩⟩

/-- The upper Iwahori is a subgroup of the integral level in every rank. -/
theorem iwahori_le_integralSubgroup : I ≤ K := by
  cases r with
  | zero =>
    rw [GeneralLinearGroup.integralSubgroup_of_isEmpty]
    exact le_top
  | succ m =>
    intro g hg
    apply (GeneralLinearGroup.mem_integralSubgroup _ _ g).mpr
    exact ⟨fun i j => (hg.1 i j).1, fun i j => (hg.2 i j).1⟩

/-- For every rank, an element of the upper Iwahori is a lower triangular matrix
times an integral upper unipotent matrix. -/
theorem exists_lowerTriangular_mul_integral_upperUnipotent_of_mem_iwahori
    {g : GeneralLinear r F} (hg : g ∈ I) :
    ∃ l ∈ lowerTriangularSubgroup r F, ∃ u ∈ upperUnipotent r F, u ∈ K ∧ g = l * u := by
  cases r with
  | zero =>
    exact ⟨1, one_mem _, 1, one_mem _, one_mem _, Subsingleton.elim _ _⟩
  | succ m =>
    obtain ⟨l, u, -, hu, he⟩ := exists_integral_lowerTriangular_mul_upperUnipotent_of_mem_iwahori g hg
    exact ⟨l.val, l.property, u.val, u.property,
      (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
        ((Conductor.mem_integralSubgroup _ _ _).mp hu), he⟩

end MatrixIwahori

section FinitePlace

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (p : Langlands.Global.FinitePlace K)

local notation "v" => (Sum.inl p : NumberFieldPlace K)
local notation "F" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K p)
local notation "E" => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "q" => projection (D.localCocycle v)
local notation "I" => J0 F (blkOf (BlockShape.singletons r))
local notation "L₀" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r v

omit [CommGroup A] in
/-- The integral ring in the finite-place coordinates agrees with the valuation ring
of the canonical valuation relation. -/
theorem kpNumberFieldIntegralRings_finite_eq :
    kpNumberFieldIntegralRings v = (valuation F).integer := by
  ext x
  change discreteLocalValuation F x ≤ 1 ↔ valuation F x ≤ 1
  exact (Valuation.vle_one_iff (discreteLocalValuation F)).symm.trans
    (Valuation.vle_one_iff (valuation F))

/-- The upper Iwahori lifted by the integral splitting of the local cover. -/
def kpLocalLiftedIwahori : Subgroup E :=
  D.liftedLevel v ⊓ Subgroup.comap q I

theorem kpLocalLiftedIwahori_le_liftedLevel : kpLocalLiftedIwahori D p ≤ D.liftedLevel v :=
  inf_le_left

/-- The lifted Iwahori is open if the lifted integral level is open and the projection
is continuous. -/
theorem isOpen_kpLocalLiftedIwahori [TopologicalSpace E]
    (hL : IsOpen (D.liftedLevel v : Set E)) (hq : Continuous q) :
    IsOpen (kpLocalLiftedIwahori D p : Set E) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Valuation.integer (valuation F))
  exact hL.inter ((isOpen_J0_blk hπ (BlockShape.singletons r)).preimage hq)

theorem exists_lowerTriangular_mul_integral_upperUnipotent_of_mem_kpLocalLiftedIwahori
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) (k : kpLocalLiftedIwahori D p) :
    ∃ l ∈ lowerTriangularSubgroup r F, ∃ x ∈ upperUnipotent r F, x ∈ L₀ ∧ q k = l * x := by
  obtain ⟨l, hl, x, hx, hxi, he⟩ :=
    exists_lowerTriangular_mul_integral_upperUnipotent_of_mem_iwahori k.property.2
  refine ⟨l, hl, x, hx, ?_, he⟩
  rw [adelicTameLinearLevel, ite_eq_left hv, kpNumberFieldIntegralRings_finite_eq p]
  exact hxi

theorem mem_kpLocalLiftedIwahori_of_projection_mem_upperTriangular
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) {k : E}
    (hk : k ∈ D.liftedLevel v) (htri : q k ∈ upperTriangularSubgroup r F) :
    k ∈ kpLocalLiftedIwahori D p := by
  have h := ((D.mem_liftedLevel_iff _ _).mp hk).2
  rw [adelicTameLinearLevel, ite_eq_left hv, kpNumberFieldIntegralRings_finite_eq p] at h
  exact ⟨hk, mem_iwahori_of_mem_integralSubgroup_of_mem_upperTriangular h htri⟩

/-- The canonical lift of an integral upper unipotent lies in the lifted Iwahori. -/
theorem kpLocalUpperUnipotentLift_mem_kpLocalLiftedIwahori [NeZero n]
    (hA : ∀ a : A, a ^ n = 1) (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)
    (x : upperUnipotent r (placeCompletion K v)) (hx : x.val ∈ L₀) :
    kpLocalUpperUnipotentLift D hA v x ∈ kpLocalLiftedIwahori D p := by
  apply mem_kpLocalLiftedIwahori_of_projection_mem_upperTriangular D p hv
    (kpLocalUpperUnipotentLift_mem_liftedLevel D hA v hv x hx)
  change q (kpLocalUpperUnipotentLift D hA v x) ∈ upperTriangularSubgroup r (placeCompletion K v)
  rw [projection_kpLocalUpperUnipotentLift]
  exact x.property.1

end FinitePlace

end Langlands.KazhdanPatterson
