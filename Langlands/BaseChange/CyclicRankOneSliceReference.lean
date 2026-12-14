import Langlands.BaseChange.CyclicFullOrderSlice
import Langlands.BaseChange.CyclicOrdinaryCompactGermTransport
import Langlands.BaseChange.TwistedCharacter.OrdinarySliceIntegralDescent
import Langlands.BaseChange.CyclicInductionFieldUnitMatching

/-! # A rank-one reference for integral-slope order slices -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData QuotientIntegration RotationCosetTables Unramified
open BushnellKutzko BushnellKutzko.SplitTypeJacquet TwistedVanDijk TraceFormula
open JacquetLanglands

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData

/-- The order attached to the full shape has maximal compact unit group. -/
theorem cyclicFullShape_J0 (m : ℕ) :
    J0 K (blkOf (cyclicFullShape m)) = standardMaximalCompact K (m + 1) := by
  let C := cyclicFullShape m
  have he (i j : Fin (m + 1)) : blkOf C i = blkOf C j :=
    congrArg Fin.val (Subsingleton.elim (α := Fin 1) (blockIndex C i) (blockIndex C j))
  have hK : standardMaximalCompact K (m + 1) = Kint K m := by
    apply SetLike.coe_injective
    exact (coe_sphericalOpenSubgroup F m).symm
  rw [hK]
  refine le_antisymm (J0_le_Kint _) ?_
  intro g hg
  obtain ⟨hg, hi⟩ := (mem_Kint_iff g).mp hg
  exact ⟨fun i j => ⟨hg i j, fun h => (ne_of_lt h (he j i)).elim⟩,
    fun i j => ⟨hi i j, fun h => (ne_of_lt h (he j i)).elim⟩⟩

/-- A full turn of the rotation acts by the uniformizer. -/
theorem cyclicFullShape_rotation {π : 𝒪[K]} (hπ : Irreducible π) (m k : ℕ) :
    blockRotation hπ (m + 1) ^ ((k : ℤ) * (m + 1 : ℕ)) =
      scalar ((Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)) ^ k) := by
  rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast, blockRotation_succ,
    ParabolicConjugateParahoric.iwahoriRotation_pow_card_eq_scalar, map_pow]

/-- Existence of an ordinary rank-one compact expansion with both reference values one. -/
def CyclicRankOneSliceReference : Prop :=
  ∀ [MeasurableSpace K] [BorelSpace K] {π : 𝒪[K]} (hπ : Irreducible π)
    (μ : Measure (GeneralLinear 1 K)) [μ.IsHaarMeasure], μ (standardMaximalCompact K 1) = 1 →
    ∀ k : ℕ, ∃ (γ : GeneralLinear 1 K) (ν : Measure (LeftQuotient (glCentralizer γ)))
      (c a : Kˣ) (germs : Nat.Partition 1 → ℂ),
      (T).ord (c : K) = -(k : ℤ) ∧ (T).ord (a : K) = (k : ℤ) ∧
      IsCyclicCompactGermExpansion.{u,u} F (show 1 * (1 * 1) = 1 by simp)
        Nat.one_pos Nat.one_pos hπ 1 μ γ ν k c germs ∧
      kappaOrbitalIntegral 1 γ ν (rotationCosetTest hπ (cyclicFullShape 0) k) = 1 ∧
      kappaOrbitalIntegral 1 γ ν (parahoricOrderSliceTest (BlockShape.singletons 1) a) = 1

private theorem compatible_full_subgroup {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    (C : Subgroup X) [MeasurableSpace C] [BorelSpace C] [MeasurableMul C]
    (hT : ∀ g, g ∈ C) (μ : Measure X) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ (μT : Measure C) (_ : μT.IsHaarMeasure) (_ : μT.IsMulRightInvariant),
      IsCompatible C μ μT (Measure.dirac (Quotient.mk _ 1)) := by
  let e := continuousMulEquivOfForallMem _ hT
  let μT := μ.map e
  have : μT.IsHaarMeasure := e.isHaarMeasure_map μ
  have : μT.IsMulRightInvariant := isMulRightInvariant_map e μ
  have hμT : μT.map Subtype.val = μ := by
    unfold μT
    rw [Measure.map_map (show Measurable (Subtype.val : C → X) from continuous_subtype_val.measurable)
      (show Measurable (e : X → C) from e.continuous.measurable)]
    exact Measure.map_id
  exact ⟨μT, inferInstance, inferInstance, isCompatible_dirac_of_forall_mem _ hT μ μT hμT⟩

set_option maxHeartbeats 1500000 in
theorem cyclicRankOneSliceReference : CyclicRankOneSliceReference F := by
  classical
  intro _ _ π hπ μ _ hμ k
  let a := (Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)) ^ k
  let γ : GeneralLinear 1 K := scalar a
  let ν : Measure (LeftQuotient (glCentralizer γ)) := Measure.dirac (Quotient.mk _ 1)
  have ha : (T).ord (a : K) = (k : ℤ) := by
    change (T).ord ((π : K) ^ k) = _
    rw [← zpow_natCast, (T).ord_zpow, ord_coe_of_irreducible F hπ, mul_one]
  have hc : (T).ord (a⁻¹ : Kˣ) = -(k : ℤ) := by rw [Units.val_inv_eq_inv_val, (T).ord_inv, ha]
  have hγ : IsRegularSemisimple γ := by
    change (Matrix.diagonal fun _ : Fin 1 => (a : K)).charpoly.Separable
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_one]
    exact Polynomial.separable_X_sub_C
  have hs : γ ∈ compactSlopeSet 1 a⁻¹ 1 := by
    rw [mem_compactSlopeSet_iff_diagonal (RingHom.id K) (fun _ _ => Iff.rfl) _ _ _
      (1 : GeneralLinear 1 K) (fun _ => a) (by rw [inv_one, one_mul, mul_one]; rfl)]
    intro i
    rw [RingHom.id_apply, pow_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hT (g) : g ∈ glCentralizer γ := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Matrix.GeneralLinearGroup.scalar_commute a g).symm
  let : μ.IsMulRightInvariant := ⟨fun x => by
    have he : (· * x) = (x * ·) := by
      funext y
      apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1), mul_comm]
    rw [he, map_mul_left_eq_self]⟩
  let : BorelSpace (glCentralizer γ) := Subtype.borelSpace (· ∈ glCentralizer γ)
  obtain ⟨μT, _, _, hν⟩ := compatible_full_subgroup _ hT μ
  obtain ⟨germs, hG⟩ := cyclicOrdinaryCompactGermAtRank F Nat.one_pos
    (show 1 * (1 * 1) = 1 by simp) hπ μ hμ k (by simp) a⁻¹ hc γ hγ hs μT ν hν
  have heval (φ : GeneralLinear 1 K → ℂ) : kappaOrbitalIntegral 1 γ ν φ = φ γ := by
    have htriv : ∀ b ∈ glCentralizer γ, ((1 : Kˣ →* Circle).comp determinant) b = 1 := by simp
    rw [kappaOrbitalIntegral, dite_eq_left htriv, weightedOrbitalIntegral]
    unfold ν
    let : Subsingleton (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) :=
      subsingleton_leftQuotient_of_forall_mem hT
    rw [integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom, weightedOrbitFunction_mk]
    simp
  refine ⟨γ, ν, a⁻¹, a, germs, hc, ha, hG, ?_, ?_⟩
  · have hrot : blockRotation hπ 1 ^ (k : ℤ) = γ := by
      simpa only [Nat.zero_add, Nat.cast_one, mul_one] using cyclicFullShape_rotation F hπ 0 k
    rw [heval, rotationCosetTest_apply, cyclicFullShape_J0, hrot, inv_mul_cancel,
      ite_eq_left (Subgroup.one_mem _), Subgroup.relIndex_self, Nat.cast_one]
  · have ho : InOrd (blkOf (BlockShape.singletons 1)) γ.val := by
      intro i j
      have hij := Subsingleton.elim i j
      subst j
      refine ⟨?_, fun h => (lt_irrefl _ h).elim⟩
      change valuation K (Matrix.diagonal (fun _ : Fin 1 => (a : K)) i i) ≤ 1
      rw [Matrix.diagonal_apply_eq]
      exact (π ^ k : 𝒪[K]).property
    have hd : γ.val.det = (a : K) := by
      change (Matrix.diagonal (fun _ : Fin 1 => (a : K))).det = _
      rw [Matrix.det_diagonal, Fin.prod_univ_one]
    have he : BlockShape.singletons 1 = cyclicFullShape 0 := by
      exact BlockShape.ext_of_size rfl fun _ => rfl
    rw [heval, parahoricOrderSliceTest_apply, ite_eq_left (And.intro ho (congrArg (valuation K) hd)),
      he, cyclicFullShape_J0, Subgroup.relIndex_self, Nat.cast_one]

end Langlands.BaseChange
