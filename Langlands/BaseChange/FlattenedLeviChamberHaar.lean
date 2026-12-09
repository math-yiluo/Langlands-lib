import Langlands.BaseChange.TwoBlockTwistedOrbitalDescentStatement
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.Representation.Geometric.FlattenedLevi

/-! # The volume-one Haar measure on a flattened Levi in product coordinates -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric MeasureTheory MeasureTheory.Measure TwistedVanDijk

universe u

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  [∀ r : ℕ, MeasurableSpace (GeneralLinear r F)] [∀ r : ℕ, BorelSpace (GeneralLinear r F)]

local notation "μ" => orbitalDescentLeviHaar F (B.flatten S)
local notation "ν" => Measure.pi (fun i : Fin B.length => orbitalDescentLeviHaar F (S i))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [∀ r : ℕ, MeasurableSpace (GeneralLinear r F)] [∀ r : ℕ, BorelSpace (GeneralLinear r F)] in
private theorem mem_flattened_integral_iff (m : (B.flatten S).Levi F) :
    (∀ i j, flattenedLeviProductEquiv F B S m i j ∈ standardMaximalCompact F ((S i).size j)) ↔
      ∀ k, m k ∈ standardMaximalCompact F ((B.flatten S).size k) := by
  let l (i : Fin B.length) := (S i).leviEmbedding F (flattenedLeviProductEquiv F B S m i)
  calc
    _ ↔ ∀ i, l i ∈ integralGL F (B.size i) :=
      forall_congr' fun i => (leviEmbedding_mem_integralGL_iff (S i) _).symm
    _ ↔ B.leviEmbedding F l ∈ integralGL F n :=
      (leviEmbedding_mem_integralGL_iff B l).symm
    _ ↔ _ := by
      change B.leviEmbedding F (flattenedLeviEquiv F B S m).val ∈ integralGL F n ↔ _
      rw [flattenedLeviEquiv_embedding]
      exact leviEmbedding_mem_integralGL_iff (B.flatten S) m

/-- In the inner Levi coordinates, the flattened volume-one Haar measure is the
product of the inner volume-one Haar measures. -/
def FlattenedLeviChamberHaarStatement : Prop :=
  MeasurePreserving (flattenedLeviProductEquivContinuous F B S) μ ν

theorem flattenedLeviChamberHaar : FlattenedLeviChamberHaarStatement F B S := by
  let e := flattenedLeviProductEquivContinuous F B S
  have heM : Measurable (e : (B.flatten S).Levi F → (∀ i, (S i).Levi F)) :=
    e.continuous.measurable
  have heMi : Measurable (e.symm : (∀ i, (S i).Levi F) → (B.flatten S).Levi F) :=
    e.symm.continuous.measurable
  let K := leviIntegralCompacts F (B.flatten S)
  let Ki (i : Fin B.length) := (leviIntegralCompacts F (S i) : Set ((S i).Levi F))
  have hKi : e.symm ⁻¹' (K : Set ((B.flatten S).Levi F)) = Set.univ.pi Ki := by
    ext m
    simp only [Set.mem_preimage, Set.mem_univ_pi, K, Ki, coe_leviIntegralCompacts,
      Set.mem_ofPred_eq]
    have h := mem_flattened_integral_iff F B S (e.symm m)
    change (∀ i j, e (e.symm m) i j ∈ standardMaximalCompact F ((S i).size j)) ↔ _ at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h.symm
  let : ∀ i : Fin B.length, (orbitalDescentLeviHaar F (S i)).IsHaarMeasure :=
    fun i => orbitalDescentLeviHaar_isHaarMeasure F (S i)
  let : (ν).IsHaarMeasure := Measure.pi.isHaarMeasure _
  let : (Measure.map e.symm ν).IsHaarMeasure := e.symm.isHaarMeasure_map ν
  have hmass : Measure.map e.symm ν (K : Set ((B.flatten S).Levi F)) = 1 := by
    rw [Measure.map_apply heMi K.isCompact.isClosed.measurableSet,
      hKi, Measure.pi_pi]
    simp only [Ki, coe_leviIntegralCompacts, orbitalDescentLeviHaar_integral, Finset.prod_const_one]
  have hm : μ = Measure.map e.symm ν := (haarMeasure_eq_iff K (Measure.map e.symm ν)).mpr hmass
  refine ⟨heM, ?_⟩
  change Measure.map e μ = ν
  rw [hm, Measure.map_map heM heMi]
  have he : (e : (B.flatten S).Levi F → _) ∘ e.symm = id :=
    funext e.apply_symm_apply
  rw [he, Measure.map_id]

end Langlands.BaseChange
