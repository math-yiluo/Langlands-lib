import Langlands.Representation.NormalizedIntertwining.CocycleLeviStableJacquet
import Langlands.Representation.Shahidi.LeviActionContinuity
import Langlands.Representation.Shahidi.SwappedJacquetTransport

/-! # Levi-stabilized Jacquet integrals are values of the extended functional

Instantiates `actionJacquet_eq_of_cell` with the acting group
`upperUnipotent (n + 1) F × upperUnipotent (m + 1) F`, acting by `(u₁, u₂) • a = u₁ a u₂⁻¹`. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory
open Jacquet.Localization RankinSelberg.TwoBlockDeformation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance leviJacquetValueTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviJacquetValueValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviJacquetValueLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviJacquetValueT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviJacquetValueSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviJacquetValueMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviJacquetValueBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

/-- Any two compact subgroups of a product of two upper unipotent groups are contained in a
common compact open subgroup. -/
theorem leviUnipotent_compactOpenDirected (r c : ℕ) :
    CompactOpenDirected (upperUnipotent r F.Carrier × upperUnipotent c F.Carrier) := by
  refine compactOpenDirected_of_exhaustion
    (fun k => ((unipotentExhaustion F r k).prod (unipotentExhaustion F c k)).toSubgroup)
    (fun k => ?_) (fun k => ?_) ?_ ?_
  · exact (isCompact_unipotentExhaustion F r k).prod (isCompact_unipotentExhaustion F c k)
  · exact ((unipotentExhaustion F r k).prod (unipotentExhaustion F c k)).isOpen
  · intro k l hkl g hg
    exact ⟨monotone_unipotentExhaustion F r hkl hg.1, monotone_unipotentExhaustion F c hkl hg.2⟩
  · intro g
    obtain ⟨k₁, hk₁⟩ := exists_mem_unipotentExhaustion F r g.1
    obtain ⟨k₂, hk₂⟩ := exists_mem_unipotentExhaustion F c g.2
    exact ⟨max k₁ k₂, monotone_unipotentExhaustion F r (le_max_left _ _) hk₁,
      monotone_unipotentExhaustion F c (le_max_right _ _) hk₂⟩

/-- Every compact open additive subgroup of rectangular matrices lies in one stable under a
given compact subgroup of the Levi unipotent group. -/
theorem leviUnipotent_hasStableHulls (r c : ℕ) :
    HasStableHulls (upperUnipotent r F.Carrier × upperUnipotent c F.Carrier)
      (Matrix (Fin r) (Fin c) F.Carrier) :=
  hasStableHulls_of_continuousSMul Shahidi.matrix_exists_compact_openAddSubgroup

/-- The Levi unipotent group has a compact open subgroup. -/
theorem leviUnipotent_exists_compactOpen (r c : ℕ) :
    ∃ Γ : OpenSubgroup (upperUnipotent r F.Carrier × upperUnipotent c F.Carrier),
      IsCompact (Γ : Set (upperUnipotent r F.Carrier × upperUnipotent c F.Carrier)) :=
  ⟨(unipotentExhaustion F r 0).prod (unipotentExhaustion F c 0),
    (isCompact_unipotentExhaustion F r 0).prod (isCompact_unipotentExhaustion F c 0)⟩

/-- The rectangular conjugation `x ↦ u₂⁻¹ x u₁` is the Levi action of `(u₂⁻¹, u₁⁻¹)`. -/
theorem leviUnipotent_containsUnipotentConjugations (m n : ℕ) :
    ContainsUnipotentConjugations (F := F) m n
      (upperUnipotent (n + 1) F.Carrier × upperUnipotent (m + 1) F.Carrier) := by
  intro u₁ u₂
  refine ⟨(u₂⁻¹, u₁⁻¹), fun x => ?_⟩
  rw [Shahidi.leviUnipotent_smul_def, Shahidi.rectangularConj_apply]
  simp only [inv_inv, Subgroup.coe_inv]

variable {m n : ℕ} {ψ : UnitaryAdditiveCharacter F.Carrier}
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}

/-- Let `J` be a Whittaker functional on the two-block induction which agrees with the
scalar Jacquet integral on cell vectors. If the Whittaker functionals of the induction form a
line and the factor functionals are nonzero, then every Levi-stabilized Jacquet integral is
the value of `J`. -/
theorem leviJacquet_eq_of_cell
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hW : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n π₁ π₂))
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂) (hℓ₁0 : ℓ₁ ≠ 0) (hℓ₂0 : ℓ₂ ≠ 0)
    (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μ.IsAddHaarMeasure]
    (J : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n π₁ π₂))
    (hJ : ∀ f : twoBlockCellSubmodule F m n π₁ π₂, J.val f.val =
      ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f.val) X ∂μ)
    {f : TwoBlockInducedCarrier F m n π₁ π₂} {w : ℂ}
    (hf : HasActionStableIntegral
      (upperUnipotent (n + 1) F.Carrier × upperUnipotent (m + 1) F.Carrier) μ
      (Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f)) w) :
    w = J.val f :=
  actionJacquet_eq_of_cell (leviUnipotent_compactOpenDirected _ _)
    (leviUnipotent_hasStableHulls _ _) (leviUnipotent_exists_compactOpen _ _)
    (leviUnipotent_containsUnipotentConjugations m n) hπ₁ hπ₂ hW ℓ₁ hℓ₁ ℓ₂ hℓ₂ hℓ₁0 hℓ₂0 μ J hJ
    hf

/-- Target side: if `B ∘ swapRank` is the evaluation of a vector `f'` of the exchanged
two-block induction, every Levi-stabilized swapped Jacquet integral of `B` is the value at
`f'` of an exchanged Whittaker functional `J'` agreeing with the scalar Jacquet integral on
cell vectors. -/
theorem leviSwappedJacquet_eq_of_cell
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hW : RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m π₂ π₁))
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂) (hℓ₁0 : ℓ₁ ≠ 0) (hℓ₂0 : ℓ₂ ≠ 0)
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μ.IsAddHaarMeasure]
    (J : glFunctionals ψ (n + 1 + m) (twoBlockInduced F n m π₂ π₁))
    (hJ : ∀ f : twoBlockCellSubmodule F n m π₂ π₁, J.val f.val =
      ∫ X, Shahidi.jacquetIntegrand n m ψ (Shahidi.pairFunctional ℓ₂ ℓ₁)
        (twoBlockEval F n m π₂ π₁ f.val) X ∂μ)
    {f : TwoBlockInducedCarrier F n m π₂ π₁}
    {B : GeneralLinear (m + 1 + (n + 1)) F.Carrier → PiTensorProduct ℂ (Shahidi.pairCarrier V₂ V₁)}
    (hB : ∀ g, B (Shahidi.swapRank (m + 1) (n + 1) F.Carrier g) = twoBlockEval F n m π₂ π₁ f g)
    {w : ℂ}
    (hf : HasActionStableIntegral
      (upperUnipotent (m + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier) μ
      (Shahidi.swappedJacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₂ ℓ₁) B) w) :
    w = J.val f := by
  rw [Shahidi.swappedJacquetIntegrand_eq_swapRank, show (fun g =>
    B (Shahidi.swapRank (m + 1) (n + 1) F.Carrier g)) = twoBlockEval F n m π₂ π₁ f from
      funext hB] at hf
  exact leviJacquet_eq_of_cell hπ₂ hπ₁ hW ℓ₂ hℓ₂ ℓ₁ hℓ₁ hℓ₂0 hℓ₁0 μ J hJ hf

end Langlands.NormalizedIntertwining
