import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Covering.KazhdanPatterson.KPCentralizerUnits
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.GroupTheory.NilpotentPowerSection
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure

/-! # Unimodularity of the stabilizer of a regular slice parameter -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem isMulRightInvariant_of_central_power {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {n : ℕ} (hn : n ≠ 0)
    (hc : ∀ a b : G, b * a ^ n = a ^ n * b) (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one _ μ
  intro a
  apply (pow_eq_one_iff_of_nonneg zero_le hn).mp
  rw [← map_pow]
  change modularCharacterFun (a ^ n) = 1
  rw [modularCharacterFun_eq_haarScalarFactor μ]
  have hm : μ.map (fun b => b * a ^ n) = μ := by
    rw [show (fun b => b * a ^ n) = (a ^ n * ·) from funext (hc a), map_mul_left_eq_self]
  simp only [hm, haarScalarFactor_self]

variable {F A R : Type*} [Field F] [Ring R] [Algebra F R] [CommGroup A]
  (σ : CentralTwoCocycle Rˣ A) (s : σ.Extension)

local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))
local notation "H" => Subgroup.centralizer (Singleton.singleton s)
local notation "p" => kpCentralizerUnits (F := F) σ s

/-- The subgroup of the lift centralizer fixing the slice parameter `x`. -/
abbrev kpSliceStabilizer (x : S) : Subgroup H :=
  (conjugationCentralizer x).comap p

variable [CharZero F] [FiniteDimensional F R] [IsSemisimpleRing (adjointFixedAlgebra
  (unitConjugationAlgEquiv (F := F) (projection σ s)))]
  (x : adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s)))

local notation "L" => kpSliceStabilizer (F := F) σ s x

/-- Commutativity of the regular centralizer downstairs forces central powers upstairs. -/
theorem kpSliceStabilizer_central_power (hx : x ∈ regularSet F S) {n : ℕ}
    (hA : ∀ a : A, a ^ n = 1) (a b : L) : b * a ^ n = a ^ n * b := by
  let C := Subalgebra.centralizer F ({x} : Set S)
  have hC : ∀ y z : C, y * z = z * y := (regularCentralizerStructure F S x hx).2.2.1
  have hm (u : L) : (p u.val).val ∈ C := by
    apply (Subalgebra.mem_centralizer_iff F).mpr
    intro y hy
    obtain rfl : y = x := hy
    exact ((mem_conjugationCentralizer_iff _ _).mp u.property).symm
  have hab : projection σ b.val.val * projection σ a.val.val =
      projection σ a.val.val * projection σ b.val.val := by
    apply Units.ext
    exact congrArg (fun y : C => y.val.val) (hC ⟨_, hm b⟩ ⟨_, hm a⟩)
  have he : projection σ (b.val.val * a.val.val * b.val.val⁻¹) = projection σ a.val.val := by
    rw [map_mul, map_mul, map_inv, hab, mul_inv_cancel_right]
  have hp := pow_eq_of_map_eq_of_central_kernel n (projection σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) he
  rw [conj_pow] at hp
  exact Subtype.ext (Subtype.ext (mul_inv_eq_iff_eq_mul.mp hp))

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [TopologicalSpace (Subgroup.centralizer (Singleton.singleton s))]
  [IsTopologicalGroup (Subgroup.centralizer (Singleton.singleton s))]
  [LocallyCompactSpace (Subgroup.centralizer (Singleton.singleton s))]
  [SecondCountableTopology (Subgroup.centralizer (Singleton.singleton s))]
  [MeasurableSpace (Subgroup.centralizer (Singleton.singleton s))]
  [BorelSpace (Subgroup.centralizer (Singleton.singleton s))]

/-- Haar measure on the stabilizer of a regular parameter is right invariant. -/
theorem kpSliceStabilizer_isMulRightInvariant (hp : Continuous p)
    (hx : x ∈ regularSet F S) {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (μ : Measure L) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have hT : IsClosed (conjugationCentralizer x : Set Sˣ) := by
    change IsClosed {u : Sˣ | u ∈ conjugationCentralizer x}
    simp only [mem_conjugationCentralizer_iff]
    exact isClosed_eq (Units.continuous_val.mul continuous_const)
      (continuous_const.mul Units.continuous_val)
  have hL : IsClosed (L : Set H) := hT.preimage hp
  let : LocallyCompactSpace L := hL.locallyCompactSpace
  let : SecondCountableTopology L := IsEmbedding.subtypeVal.secondCountableTopology
  exact isMulRightInvariant_of_central_power hn (kpSliceStabilizer_central_power σ s x hx hA) μ

end Langlands.KazhdanPatterson
