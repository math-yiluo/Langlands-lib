import Langlands.Covering.KazhdanPatterson.KPTameCyclicReduction
import Langlands.Covering.KazhdanPatterson.KPTameCyclicUnramified
import Langlands.Covering.KazhdanPatterson.KPTameCyclicRankOneCharacter
import Langlands.Covering.KazhdanPatterson.KPTameCyclicResidueMatch
import Langlands.BaseChange.CyclicInductionResidueGenerators

/-! # Tame unit orbital transfer for the Kazhdan–Patterson cover -/

noncomputable section
namespace Langlands.KazhdanPatterson
open BaseChange GeneralLinear MeasureTheory ValuativeRel JacquetLanglands
open GeneralLinearGroup (integralSubgroup)
open BaseChange.ResidueRigidity
open private scalar_mem_integral_of_unit_det_mul from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
open scoped Classical

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace glMeasurableSpace glBorelSpace

local notation "K(" n "," F ")" => integralSubgroup (Fin n) (FML.ringOfIntegers F)

private theorem exists_normalized_haar (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) :
    ∃ (μ : Measure (GeneralLinear n F)) (_ : μ.IsHaarMeasure),
      μ (K(n,F) : Set (GeneralLinear n F)) = 1 := by
  let U : TopologicalSpace.PositiveCompacts (GeneralLinear n F) := {
    carrier := K(n,F)
    isCompact' := isCompact_standardMaximalCompact F n
    interior_nonempty' := by
      rw [(isOpen_standardMaximalCompact F n).interior_eq]
      exact ⟨1, (K(n,F)).one_mem⟩ }
  exact ⟨Measure.haarMeasure U, inferInstance, Measure.haarMeasure_self (K₀ := U)⟩

private theorem rank_one_integral {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : GeneralLinear 1 E)
    (hx : (determinantOrder E 1 x).toAdd = 0) : x ∈ K(1,E) := by
  have hu : determinant x ∈ FML.unitGroup E :=
    (Valuation.mem_unitGroup_iff _ _ _).mpr ((kpUnit_order_zero_iff x).mp hx)
  have he := RankinSelberg.scalar_determinant_rankOne x
  have hh : determinant (1 * scalar (determinant x) : GeneralLinear 1 E) ∈ FML.unitGroup E := by
    rw [one_mul, he]
    exact hu
  exact he ▸ scalar_mem_integral_of_unit_det_mul (by decide) (K(1,E)).one_mem hh

set_option maxHeartbeats 1800000 in
private theorem rank_one_matching {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [CharZero E] [ValuativeExtension F E] [IsModuleTopology F E]
    {d : ℕ} {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) (κ : Fˣ →* Circle)
    (hcont : Continuous κ) (hker : κ.ker = LocalClassField.normSubgroup F E)
    (hu : ∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1)
    {b : Module.Basis (Fin d) F E} (hb : IsIntegralBasis b)
    (hq : Nat.card (IsLocalRing.ResidueField 𝒪[E]) = Nat.card (IsLocalRing.ResidueField 𝒪[F]) ^ d)
    {π : 𝒪[F]} {π' : 𝒪[E]} (hπ : Irreducible π) (hπ' : Irreducible π') (hmap : (π' : E) = algebraMap F E π)
    (e₀ : E) (he₀ : valuation E e₀ = 1) (he : σ e₀ = (-1) ^ (1 * (d - 1)) * e₀)
    (μG : Measure (GeneralLinear (1 * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear 1 E)) [μH.IsHaarMeasure]
    (hG : μG (K(1 * d,F) : Set (GeneralLinear (1 * d) F)) = 1)
    (hH : μH (K(1,E) : Set (GeneralLinear 1 E)) = 1) :
    AreKappaMatching b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction := by
  intro x hx
  by_cases hx0 : (determinantOrder E 1 x).toAdd = 0
  · obtain ⟨w, rfl⟩ := (mem_range_integralMap_iff x).mpr (rank_one_integral x hx0)
    obtain ⟨δ, hδ, hδ₂, hgen⟩ := cyclicInductionResidueGenerators hσ.pos hb hq hπ hπ' hmap
    have hm := kpTameCyclicResidueMatch hσ κ hker hu hb e₀ he₀ he μG μH hG hH
    have hK (v : Matrix.GeneralLinearGroup (Fin 1) 𝒪[E]) : integralMap v ∈ K(1,E) :=
      (mem_range_integralMap_iff (integralMap v)).mp ⟨v, rfl⟩
    have hne : e₀ ≠ 0 := by
      intro h
      rw [h, map_zero] at he₀
      exact zero_ne_one he₀
    obtain ⟨χ, hχ⟩ := kpTameCyclicRankOneCharacter F E σ d hσ κ hcont hker b e₀ hne he μG μH
      (integralMap δ) (hK δ) (hm δ hδ).1 (hm δ hδ).2
    have h1 : χ (integralMap δ) = 1 := by
      have h2 := (hχ _ (hK _) (hm _ hδ₂).1).mp (hm _ hδ₂).2
      rw [map_pow, map_pow, sq] at h2
      exact mul_right_cancel (h2.trans (one_mul _).symm)
    obtain ⟨i, hi⟩ := hgen w
    have h := (hχ _ (hK _) (hm _ hi).1).mp (hm _ hi).2
    apply (hχ _ (hK w) hx).mpr
    simpa only [map_mul, map_inv, map_pow, h1, one_pow, inv_one, mul_one] using h
  · exact kpUnit_match_off_zero σ hσ κ b e₀ μG μH x hx0

set_option maxHeartbeats 2500000 in
/-- Cyclic unit matching by strong induction on the source rank, followed by
    descent for the two Weyl-normalized orbital integrals. -/
theorem kpUnitHeckeUnrestricted : KPUnitHeckeUnrestrictedStatement := by
  apply kpUnitHeckeUnrestricted_of_tameCyclicUnit
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ hπ d hd hcop hroot σ hσ κ hκ b hb
  obtain ⟨hv, ht, hcont, hu, hbi, hq, ϖ, ϖ', hϖ, hϖ', hmap⟩ :=
    kpTameCyclicUnramified F E hπ hd hcop hroot σ hσ κ hκ b hb
  have : CharZero E := by
    refine ⟨fun m n h => Nat.cast_injective (R := F) ((algebraMap F E).injective ?_)⟩
    simpa only [map_natCast] using h
  have hall (m : ℕ) (hm : 0 < m) (e₀ : E) (he₀ : valuation E e₀ = 1)
      (hsig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) (z : GeneralLinear m E)
      (hreg : IsRegularSemisimple (restrictionEmbedding b m z))
      (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (hG : μG (K(m * d,F) : Set (GeneralLinear (m * d) F)) = 1)
      (hH : μH (K(m,E) : Set (GeneralLinear m E)) = 1) :
      KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction z := by
    induction m using Nat.strong_induction_on generalizing e₀ with
    | h m ih =>
      by_cases hm1 : m = 1
      · subst m
        exact rank_one_matching hσ κ hcont hκ hu hbi hq hϖ hϖ' hmap e₀ he₀ hsig μG μH hG hH z hreg
      have hne : e₀ ≠ 0 := by
        intro h
        rw [h, map_zero] at he₀
        exact zero_ne_one he₀
      refine kpTameCyclicHigherRank F E σ d m hσ (by omega) κ hcont hκ b e₀ hne hsig μG μH ?_ z hreg
      intro y hy hnell
      exact kpTameCyclicNonelliptic F E hπ hd hcop hroot σ hσ κ hκ b hb m hm
        (fun k hk hkm e he hs t ht μ _ ν _ hμ hν => ih k hkm hk e he hs t ht μ ν hμ hν)
        e₀ he₀ hsig y hy hnell μG μH hG hH
  intro m hm e₀ he₀ hsig z _ _ hz _
  obtain ⟨μG, hμG, hG⟩ := exists_normalized_haar F (m * d)
  obtain ⟨μH, hμH, hH⟩ := exists_normalized_haar E m
  exact ⟨μG, hμG, μH, hμH, hG, hH, hall m hm e₀ he₀ hsig z hz.1 μG μH hG hH⟩

end Langlands.KazhdanPatterson
