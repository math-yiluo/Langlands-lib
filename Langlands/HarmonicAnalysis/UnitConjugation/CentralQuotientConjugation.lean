import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Conjugation of a finite-dimensional local algebra by its central quotient -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Set
open scoped _root_.Topology

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsModuleTopology F A]

include F

/-- A central unit commutes with every element of a finite-dimensional local algebra. -/
theorem commute_of_mem_center_units (a : Aˣ) (ha : a ∈ Subgroup.center Aˣ) (x : A) :
    (a : A) * x = x * (a : A) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ContinuousAdd A := IsModuleTopology.toContinuousAdd F A
  let : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  have hOpen := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).isOpen_range
  have hcont : Continuous (fun t : F => (1 : A) + t • x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hunit : ∀ᶠ t : F in 𝓝 (0 : F), (1 : A) + t • x ∈ range (Units.val : Aˣ → A) := by
    apply hcont.continuousAt.eventually
    apply hOpen.mem_nhds
    change (1 : A) + (0 : F) • x ∈ range (Units.val : Aˣ → A)
    rw [zero_smul, add_zero]
    exact ⟨1, rfl⟩
  have hne : ∀ᶠ t : F in 𝓝[≠] (0 : F), t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨t, ⟨b, hb⟩, ht⟩ := ((hunit.filter_mono nhdsWithin_le_nhds).and hne).exists
  have h := congrArg (fun w : Aˣ => (w : A)) (Subgroup.mem_center_iff.mp ha b)
  change (b : A) * (a : A) = (a : A) * (b : A) at h
  rw [hb, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at h
  exact smul_right_injective A ht (add_left_cancel h.symm)

/-- Conjugation of the algebra by a class in the quotient of its unit group by the center. -/
def centralQuotientConjugation : (Aˣ ⧸ Subgroup.center Aˣ) →* (A ≃+* A) :=
  let ρ : Aˣ →* (A ≃+* A) :=
    (MulSemiringAction.toRingAut (ConjAct Aˣ) A).comp
      (ConjAct.toConjAct : Aˣ ≃* ConjAct Aˣ).toMonoidHom
  QuotientGroup.lift _ ρ (by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    ext x
    change (a : A) * x * ((a⁻¹ : Aˣ) : A) = x
    rw [commute_of_mem_center_units F a ha x, mul_assoc, Units.mul_inv, mul_one])

@[simp]
theorem centralQuotientConjugation_mk (g : Aˣ) (x : A) :
    centralQuotientConjugation F (QuotientGroup.mk g) x =
      (g : A) * x * ((g⁻¹ : Aˣ) : A) := rfl

theorem continuous_centralQuotientConjugation :
    Continuous (fun p : (Aˣ ⧸ Subgroup.center Aˣ) × A =>
      centralQuotientConjugation F p.1 p.2) := by
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  apply ((QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center Aˣ)).prodMap
    (IsOpenQuotientMap.id (X := A))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : Aˣ × A => (p.1 : A) * p.2 * ((p.1⁻¹ : Aˣ) : A))
  exact (((Units.continuous_val.comp continuous_fst).mul continuous_snd).mul
    (Units.continuous_coe_inv.comp continuous_fst))

end Langlands.HarmonicAnalysis.UnitConjugation
