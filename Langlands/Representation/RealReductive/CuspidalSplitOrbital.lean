import Langlands.Representation.RealReductive.CuspidalCartanMoment
import Langlands.Representation.RealReductive.CartanLeviOrbitalIntegral
import Langlands.Representation.RealReductive.HilbertSplitGrowth
import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.InvariantIntegralConvergence
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Vanishing of split orbital integrals of cusp forms -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open _root_.Topology
open scoped ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {f : G → ℂ}

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "H" => R.cartanSubgroup 𝔥
local notation "L₀" => P.leviGroup.zeroGroup
local notation "T" => P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact

theorem nilradical_ne_bot_of_splitRank_pos
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hr : 0 < R.splitRank 𝔥) : P.nilradical ≠ ⊥ := by
  intro hbot
  have hle : 𝔥.toSubmodule ⊓ R.pSpace ≤ R.lieSplitComponent := by
    intro X hX
    have hm : (X : 𝔸) ∈ P.splitPart := hSplit ▸ Submodule.mem_map_of_mem hX
    apply SplitGrowth.mem_lieSplitComponent_of_rootKernel P («T» := ⟨_, hm⟩)
    intro α hα
    have hleα : P.rootSpace α ≤ P.nilradical := le_iSup₂_of_le α hα le_rfl
    exact (hα.1.2 (eq_bot_iff.mpr (hleα.trans hbot.le))).elim
  exact hr.ne' (Nat.sub_eq_zero_of_le (Submodule.finrank_mono hle))

private theorem integral_nilradical_conj_eq_zero (hf : R.IsFullGroupCuspForm f)
    (hn : P.nilradical ≠ ⊥) [MeasurableSpace N] [BorelSpace N]
    (μN : Measure N) [μN.IsHaarMeasure] (z : P.leviSubgroup)
    (hinj : Function.Injective (P.nilradicalLangLinear z⁻¹)) (k : G) :
    ∫ n : N, f (k⁻¹ * ((n : G)⁻¹ * (z : G) * n) * k) ∂μN = 0 := by
  have := R.secondCountableTopology
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : μN.IsMulRightInvariant := P.isMulRightInvariant_nilradical μN
  have : μN.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μN
  let A (n : N) := f (k⁻¹ * (n : G) * ((z : G) * k))
  have hA : (∫ n, A n ∂μN) = 0 := (hf.2.2 P hn k⁻¹ (z * k) μN inferInstance).2
  have he := P.integral_nilradicalLangSubstitution_of_injective μN z⁻¹ hinj (fun n => A n⁻¹)
  rw [integral_inv_eq_self A, hA, eq_comm, smul_eq_zero] at he
  have hzero := he.resolve_left (P.nilradicalLangJacobian_pos_of_injective z⁻¹ hinj).ne'
  rw [← integral_inv_eq_self (fun n => A (P.nilradicalLangMap z⁻¹ n)⁻¹) μN] at hzero
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)) hzero
  simp only [A, Subgroup.coe_inv, coe_nilradicalLangMap, inv_inv]
  congr 1
  group

set_option maxHeartbeats 800000 in
private theorem split_orbit_vanishes (hI : R.IsInnerType) (hf : R.IsFullGroupCuspForm f)
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hn : P.nilradical ≠ ⊥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μH ν)
    (h : H) (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) (fun x => f (x : G)) = 0 := by
  let g := centralizingOrbitFunction H (h : R.zeroGroup) (fun x => f (x : G))
  change (∫ q, g q ∂ν) = 0
  by_cases hint : Integrable g ν
  case neg => exact integral_undef hint
  by_cases hc : H ≤ Subgroup.centralizer {(h : R.zeroGroup)}
  case neg => simp [g, centralizingOrbitFunction, hc]
  obtain ⟨d, hd⟩ := hf.2.1
  have hg : Continuous g := continuous_centralizingOrbitFunction
    (continuous_of_isSmoothOnZeroGroup hI hd.1)
  have hL := P.leviGroup_isInnerType adjointTorusCentralizerStatement hI
  have : T2Space G := R.t2Space
  have := R.secondCountableTopology
  have := P.leviGroup.locallyCompactSpace_zeroGroup
  have := P.leviGroup.secondCountableTopology_zeroGroup
  have : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology _
  have : CompactSpace T := isCompact_iff_compactSpace.mp
    (isCompact_cartanSubgroup_of_isEllipticCartan hL (P.leviCartan_isElliptic h𝔥 hSplit))
  let μL : Measure L₀ := Measure.haar
  let μT : Measure T := Measure.haar
  have : μL.IsMulRightInvariant := P.leviGroup.isMulRightInvariant_zeroGroup_haar hL μL
  have : μT.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace μT
  obtain ⟨νL, hcL⟩ := compatibleMeasureExists T (P.leviGroup.isClosed_cartanSubgroup _) μL μT
  have : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  have : SecondCountableTopology (LeftQuotient T) :=
    (leftQuotient_isOpenQuotientMap T).secondCountableTopology
  have : νL.Regular := hcL.regular
  have : SFinite νL := inferInstance
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let μN : Measure N := Measure.haar
  let κ := R.maximalCompactHaar
  have : SFinite μN := inferInstance
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let Ψ := P.cartanLeviQuotientMap h𝔥 hSplit
  have hΨ : Measurable Ψ := (P.continuous_cartanLeviQuotientMap h𝔥 hSplit).measurable
  obtain ⟨C, hC, hCt, he⟩ := P.exists_eq_smul_map_cartanLeviQuotientMap h𝔥 hSplit
    μ μH ν hν μL μT νL hcL μN
  have hint' : Integrable (g ∘ Ψ) (νL.prod (μN.prod κ)) := by
    rw [he, integrable_smul_measure hC hCt] at hint
    exact (integrable_map_measure hg.aestronglyMeasurable hΨ.aemeasurable).mp hint
  obtain ⟨Φ, hΦ⟩ := exists_isCartanPositiveSystem h𝔥
  let z : P.leviSubgroup := ⟨((h : R.zeroGroup) : G), P.mem_leviSlice_of_mem_cartanSubgroup hSplit h⟩
  have hz := P.injective_nilradicalLangLinear_inv_of_rootCharacter_ne_one h𝔥 hSplit hΦ h
    (fun α hα => R.cartanRootCharacter_ne_one_at_regular h𝔥 ((hΦ.1 α).mpr (Or.inl hα)) h hreg) z rfl
  rw [he, integral_smul_measure, integral_map hΨ.aemeasurable hg.aestronglyMeasurable,
    integral_prod (fun p => g (Ψ p)) hint']
  suffices hi : (∫ q, ∫ p, g (Ψ (q,p)) ∂(μN.prod κ) ∂νL) = 0 by rw [hi, smul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [hint'.prod_right_ae] with q hq
  rw [integral_prod_symm (fun p => g (Ψ (q,p))) hq]
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun k => ?_
  obtain ⟨m, rfl⟩ := Quotient.exists_rep q
  let l : P.leviSubgroup := m
  have hinj : Function.Injective (P.nilradicalLangLinear (l⁻¹ * z * l)⁻¹) := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact (P.injective_nilradicalLangLinear_conj_iff l z⁻¹).mpr hz
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun n => ?_))
    (P.integral_nilradical_conj_eq_zero hf hn μN _ hinj (k : G))
  change g (Ψ (leftQuotientMap T m, (n,k))) = _
  rw [show Ψ (leftQuotientMap T m, (n,k)) = _ from P.cartanLeviQuotientMap_mk h𝔥 hSplit m (n,k)]
  simp only [g, leftQuotientMap_apply,
    centralizingOrbitFunction_mk hc, Subgroup.coe_mul, Subgroup.coe_inv,
    coe_leviZeroInclusion, coe_nilradicalCompactMul]
  congr 1
  change ((((l : G) * ((n : G) * k))⁻¹ * (z : G)) * _) = _
  group
  rfl

end ParabolicPair

/-- The regular Cartan integral vanishes on every Cartan of positive split rank. -/
theorem RealReductiveGroup.IsFullGroupCuspForm.split_orbital_eq_zero
    (hf : R.IsFullGroupCuspForm f) (hI : R.IsInnerType)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hr : 0 < R.splitRank 𝔥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hν : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (h : R.cartanSubgroup 𝔥) (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) (fun x => f (x : G)) = 0 := by
  obtain ⟨A, hA, hregA⟩ := exists_cartan_splitRegular h𝔥
  obtain ⟨P, -, -, hs⟩ := exists_cuspidalParabolic_of_cartan_splitRegular h𝔥 hA hregA
  exact P.split_orbit_vanishes hI hf h𝔥 hs (P.nilradical_ne_bot_of_splitRank_pos hs hr)
    μ μH ν hν h hreg

/-- Vanishing on the regular part of every positive split rank Cartan, for any
compatible quotient measure. Integrability is a separate condition. -/
def RealReductiveGroup.HasVanishingSplitOrbitalIntegrals
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (g : R.zeroGroup → ℂ) : Prop :=
  ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsThetaStableCartan 𝔥 → 0 < R.splitRank 𝔥 →
  ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
    IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
    ∀ h : R.cartanSubgroup 𝔥, R.IsRegular ((h : R.zeroGroup) : G) →
      cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) g = 0

theorem RealReductiveGroup.IsFullGroupCuspForm.hasVanishingSplitOrbitalIntegrals
    (hf : R.IsFullGroupCuspForm f) (hI : R.IsInnerType) :
    R.HasVanishingSplitOrbitalIntegrals (fun x => f (x : G)) :=
  fun _ h𝔥 hr μ _ μH _ _ ν hν h hreg => hf.split_orbital_eq_zero hI h𝔥 hr μ μH ν hν h hreg

end Langlands.RealReductive
