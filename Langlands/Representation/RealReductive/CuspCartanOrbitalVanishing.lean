import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.CartanFourierCoefficientAnalytic
import Langlands.Representation.RealReductive.CartanLeviOrbitalIntegral
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.ConnectedCartanMomentLocalization
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.RegularCartanOrbitalMeasureProof
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Vanishing of noncompact orbital integrals of cusp forms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 𝔱 : LieSubalgebra ℝ R.lieAlgebra}

namespace ParabolicPair

open private leviNilradicalDecomposition_apply from
  Langlands.Representation.RealReductive.ParabolicDiscriminant

variable (P : ParabolicPair R)
  (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hs : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

/-- The integrals over all two-sided translates of this nilradical vanish. -/
def HasZeroTranslatedConstantTerms (P : ParabolicPair R) (f : G → ℂ) : Prop :=
  ∀ (x y : G) [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (ν : Measure P.nilradicalSubgroup), ν.IsHaarMeasure →
    (∫ n : P.nilradicalSubgroup, f (x * (n : G) * y) ∂ν) = 0

include h𝔥 hs

/-- A noncompact Cartan requires a nonzero nilradical when a compact Cartan exists. -/
theorem nilradical_ne_bot_of_noncompact_cartan (h𝔱 : R.IsCompactCartan 𝔱)
    (hn : ¬ R.IsCompactCartan 𝔥) : P.nilradical ≠ ⊥ := by
  intro hbot
  have hzero (n : P.nilradical) : n = 0 := Subtype.ext (show (n : 𝔸) ∈ (⊥ : Submodule ℝ 𝔸)
    from hbot ▸ n.property)
  have hsurj (Y : R.lieAlgebra) : ∃ Z : P.leviGroup.lieAlgebra, P.leviLieInclusion Z = Y := by
    obtain ⟨⟨a, b, c⟩, he⟩ := P.leviNilradicalDecomposition.surjective Y
    rw [leviNilradicalDecomposition_apply] at he
    simp only [hzero a, hzero c, map_zero, add_zero, zero_add] at he
    exact ⟨b, he⟩
  apply hn
  refine ⟨h𝔥.1, fun X hX => R.mem_realKAlgebra.mpr ?_⟩
  have hθ : R.lieCartan X ∈ 𝔥.toSubmodule.map R.lieCartan := ⟨X, hX, rfl⟩
  rw [h𝔥.2] at hθ
  let U := R.daggerLie X + X
  have hp : U ∈ R.pSpace := by
    apply R.mem_pSpace.mpr
    suffices h : R.daggerLie (R.daggerLie X + X) = R.daggerLie X + X from congrArg Subtype.val h
    rw [map_add, show R.daggerLie (R.daggerLie X) = X from Subtype.ext (R.dagger.apply_apply _),
      add_comm]
  have hU : (U : 𝔸) ∈ P.splitPart := by
    rw [hs]
    exact Submodule.mem_map_of_mem (show U ∈ 𝔥.toSubmodule ⊓ R.pSpace from
      ⟨𝔥.add_mem (𝔥.toSubmodule.neg_mem_iff.mp hθ) hX, hp⟩)
  have hz : U ∈ R.lieSplitComponent := by
    refine R.mem_lieSplitComponent.mpr ⟨hp, (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mpr ?_⟩
    intro Y
    obtain ⟨Z, rfl⟩ := hsurj Y
    have hc := (P.mem_leviLie.mp (P.mem_leviGroup_lieAlgebra.mp Z.2)).2 _ hU
    exact Subtype.ext (sub_eq_zero.mpr hc.eq)
  rw [R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱] at hz
  exact congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) (eq_neg_of_add_eq_zero_left
    (show R.daggerLie X + X = 0 from hz))

local notation "H" => R.cartanSubgroup 𝔥
local notation "L₀" => P.leviGroup.zeroGroup
local notation "T" => P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact

set_option maxHeartbeats 600000 in
private theorem integral_nilradical_orbit_eq_zero [ConnectedSpace G]
    [MeasurableSpace N] [BorelSpace N] (μN : Measure N) [μN.IsHaarMeasure]
    {f : G → ℂ} (hv : P.HasZeroTranslatedConstantTerms f)
    (h : H) (hr : R.IsRegular (h : G)) (q : LeftQuotient T) (k : K) :
    (∫ n : N, centralizingOrbitFunction H (h : R.zeroGroup) (fun g => f g)
        (P.cartanLeviQuotientMap h𝔥 hs (q, (n, k))) ∂μN) = 0 := by
  have : T2Space G := R.t2Space
  have := R.secondCountableTopology
  have : SecondCountableTopology N :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : μN.IsMulRightInvariant := P.isMulRightInvariant_nilradical μN
  have : μN.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μN
  obtain ⟨m, rfl⟩ := Quotient.exists_rep q
  obtain ⟨⟨t, y⟩, he⟩ := (P.cartanLeviSplitEquiv h𝔥 hs).surjective h
  let Y : P.splitZeroPart := ⟨y.val.toAdd, P.splitPartSlice_mem_splitZeroPart y⟩
  have htY : ((P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup) =
      (h : R.zeroGroup) := congrArg Subtype.val he
  let z₀ := P.leviSliceToLevi (P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y)
  let l : P.leviSubgroup := m
  let z := l⁻¹ * z₀⁻¹ * l
  obtain ⟨Φ, hΦ⟩ := exists_isCartanPositiveSystem h𝔥
  have hinj : Function.Injective (P.nilradicalLangLinear z) := by
    apply (P.injective_nilradicalLangLinear_conj_iff l z₀⁻¹).mpr
    exact P.injective_nilradicalLangLinear_inv_of_rootCharacter_ne_one h𝔥 hs hΦ h
      (fun α ha => R.cartanRootCharacter_ne_one_at_regular h𝔥 ((hΦ.1 α).mpr (.inl ha)) h hr)
      z₀ (congrArg (fun x : R.zeroGroup => (x : G)) htY)
  let a := m⁻¹ * (t : L₀) * m
  let b := P.leviZeroToSlice a * P.splitZeroExp Y
  let F (n : N) := f ((k : G)⁻¹ * (n : G) * ((b : G) * (k : G)))
  have hc : T ≤ Subgroup.centralizer {(t : L₀)} :=
    (P.cartanLevi_centralizer_iff h𝔥 hs h t Y htY).mp fun _ hg =>
      Subgroup.mem_centralizer_singleton_iff.mpr
        (R.commute_of_mem_cartanSubgroup_of_connected h𝔥.1 hg h.2).eq
  have hpt (n : N) : centralizingOrbitFunction H (h : R.zeroGroup) (fun g => f g)
        (P.cartanLeviQuotientMap h𝔥 hs (leftQuotientMap T m, (n, k))) =
        F (P.nilradicalLangMap z n⁻¹)⁻¹ := by
      rw [P.centralizingOrbitFunction_cartanLeviQuotientMap h𝔥 hs h t Y htY,
        leftQuotientMap_apply, centralizingOrbitFunction_mk hc]
      change f ((k : G)⁻¹ * ((((P.nilradicalLangMap z n⁻¹)⁻¹ : N) : G) * (b : G)) * (k : G)⁻¹⁻¹) = _
      simp only [F, inv_inv, mul_assoc]
  change (∫ n : N, centralizingOrbitFunction H (h : R.zeroGroup) (fun g => f g)
      (P.cartanLeviQuotientMap h𝔥 hs (leftQuotientMap T m, (n, k))) ∂μN) = 0
  simp_rw [hpt]
  rw [integral_inv_eq_self (fun n => F (P.nilradicalLangMap z n)⁻¹) μN]
  apply (smul_eq_zero.mp (show P.nilradicalLangJacobian z •
    (∫ n, F (P.nilradicalLangMap z n)⁻¹ ∂μN) = 0 from ?_)).resolve_left
    (P.nilradicalLangJacobian_pos_of_injective z hinj).ne'
  rw [← P.integral_nilradicalLangSubstitution_of_injective μN z hinj (fun n => F n⁻¹),
    integral_inv_eq_self F μN]
  exact hv _ _ μN inferInstance

set_option maxHeartbeats 600000 in
/-- On an attached Cartan, vanishing of the translated constant terms implies
vanishing of the orbital integral at every regular element. -/
theorem cartanOrbitalIntegral_eq_zero_of_translatedConstantTerms [ConnectedSpace G]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μH ν)
    (μL : Measure L₀) [μL.IsHaarMeasure]
    (μT : Measure T) [μT.IsHaarMeasure] [IsMulRightInvariant μT]
    (νL : Measure (LeftQuotient T)) (hνL : IsCompatible T μL μT νL)
    [MeasurableSpace N] [BorelSpace N] (μN : Measure N) [μN.IsHaarMeasure]
    {f : G → ℂ} (hf : Continuous f) (hv : P.HasZeroTranslatedConstantTerms f)
    (h : H) (hr : R.IsRegular (h : G)) :
    cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) (fun g => f g) = 0 := by
  let g := centralizingOrbitFunction H (h : R.zeroGroup) (fun x => f x)
  let κ := R.maximalCompactHaar
  let Ψ := P.cartanLeviQuotientMap h𝔥 hs
  change (∫ q, g q ∂ν) = 0
  by_cases hint : Integrable g ν
  case neg => exact integral_undef hint
  obtain ⟨C, hC₀, hCt, he⟩ :=
    P.exists_eq_smul_map_cartanLeviQuotientMap h𝔥 hs μ μH ν hν μL μT νL hνL μN
  have : T2Space G := R.t2Space
  have := R.secondCountableTopology
  have : T2Space P.leviSubgroup := P.leviGroup.t2Space
  have := P.leviGroup.locallyCompactSpace_zeroGroup
  have := P.leviGroup.secondCountableTopology_zeroGroup
  have : SecondCountableTopology N :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
  have : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  have : SecondCountableTopology (LeftQuotient T) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap T)
  have : νL.Regular := hνL.regular
  have : SFinite νL := inferInstance
  have : SFinite μN := inferInstance
  have hΨ : Measurable Ψ := (P.continuous_cartanLeviQuotientMap h𝔥 hs).measurable
  have hg : Continuous g := continuous_centralizingOrbitFunction (hf.comp continuous_subtype_val)
  have hint' : Integrable (g ∘ Ψ) (νL.prod (μN.prod κ)) := by
    rw [he, integrable_smul_measure hC₀ hCt] at hint
    exact (integrable_map_measure hg.aestronglyMeasurable hΨ.aemeasurable).mp hint
  rw [he, integral_smul_measure, integral_map hΨ.aemeasurable hg.aestronglyMeasurable,
    integral_prod (fun z => g (Ψ z)) hint']
  suffices hi : (∫ q, ∫ p, g (Ψ (q, p)) ∂(μN.prod κ) ∂νL) = 0 by rw [hi, smul_zero]
  rw [← integral_zero (LeftQuotient T) ℂ]
  apply integral_congr_ae
  filter_upwards [hint'.prod_right_ae] with q hq
  rw [integral_prod_symm (fun p => g (Ψ (q, p))) hq, ← integral_zero K ℂ]
  exact integral_congr_ae (ae_of_all _ (P.integral_nilradical_orbit_eq_zero h𝔥 hs μN hv h hr q))

end ParabolicPair

namespace RealReductiveGroup

private theorem exists_cartanMeasures_of_commute (hI : R.IsInnerType)
    (hc : ∀ {x y : R.zeroGroup}, x ∈ R.cartanSubgroup 𝔥 → y ∈ R.cartanSubgroup 𝔥 →
      Commute x y) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ (η : Measure (R.cartanSubgroup 𝔥)) (_ : η.IsHaarMeasure) (_ : IsMulRightInvariant η)
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ η ν := by
  let H := R.cartanSubgroup 𝔥
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  let η : Measure H := Measure.haar
  have : η.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure H).IsHaarMeasure
  have : IsMulRightInvariant η := ⟨fun g => by
    have he : (fun x : H => x * g) = fun x => g * x := funext fun x =>
      Subtype.ext (hc x.2 g.2).eq
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hHc μ η
  exact ⟨η, inferInstance, inferInstance, ν, hν⟩

set_option maxHeartbeats 600000 in
/-- On a connected group with a compact Cartan, a continuous full group cusp
form has vanishing orbital integrals on noncompact Cartans. -/
theorem IsFullGroupCuspForm.hasVanishingNoncompactOrbitalIntegrals [ConnectedSpace G]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {f : G → ℂ} (hcus : R.IsFullGroupCuspForm f) (hf : Continuous f)
    (h𝔱 : R.IsCompactCartan 𝔱) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    R.HasVanishingNoncompactOrbitalIntegrals μ (fun g => f g) := by
  obtain rfl := BorelSpace.measurable_eq (α := R.zeroGroup)
  intro 𝔥 h𝔥 hn
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨X, hX, hReg⟩ := exists_cartan_splitRegular h𝔥
  obtain ⟨P, _, _, hs⟩ := exists_cuspidalParabolic_of_cartan_splitRegular h𝔥 hX hReg
  have hN := P.nilradical_ne_bot_of_noncompact_cartan h𝔥 hs h𝔱 hn
  have hv : P.HasZeroTranslatedConstantTerms f :=
    fun x y _ _ ν hν => (hcus.2.2 P hN x y ν hν).2
  obtain ⟨η, hη, hr, ν, hν⟩ := exists_cartanMeasures_of_commute (𝔥 := 𝔥) hI
    (fun hx hy => R.commute_of_mem_cartanSubgroup_of_connected h𝔥.1 hx hy) μ
  have hL := P.leviGroup_isInnerType adjointTorusCentralizerStatement hI
  have hT : ∀ {x y : P.leviGroup.zeroGroup},
      x ∈ P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) →
      y ∈ P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) → Commute x y := by
    intro x y hx hy
    have he := R.commute_of_mem_cartanSubgroup_of_connected h𝔥.1
      ((P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hs x).mpr hx)
      ((P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hs y).mpr hy)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R.zeroGroup => (z : G)) he.eq))
  have := P.leviGroup.locallyCompactSpace_zeroGroup
  have : T2Space P.leviSubgroup := P.leviGroup.t2Space
  let μL : Measure P.leviGroup.zeroGroup := Measure.haar
  have : μL.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure P.leviGroup.zeroGroup).IsHaarMeasure
  obtain ⟨ηL, hηL, hrL, νL, hνL⟩ := exists_cartanMeasures_of_commute hL hT μL
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  let : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  exact ⟨η, hη, hr, ν, hν, ae_of_all _ fun t ht =>
    P.cartanOrbitalIntegral_eq_zero_of_translatedConstantTerms h𝔥 hs μ η ν hν μL ηL νL hνL
      Measure.haar hf hv t ht⟩

variable [ConnectedSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G}
    {Θ : R.zeroGroup → ℂ} {f : G → ℂ}

/-- The tempered character weight estimate suffices to integrate a continuous
full group cusp form against a discrete series character. -/
theorem IsFullGroupCuspForm.integrable_mul_discreteSeriesCharacter
    (hcus : R.IsFullGroupCuspForm f) (hf : Continuous f) (h𝔱 : R.IsCompactCartan 𝔱)
    (hWeight : TemperedCharacterWeightIntegrableStatement.{u,v,w} R)
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ) :
    Integrable (fun g : R.zeroGroup => f g * Θ g) μ := by
  obtain rfl := BorelSpace.measurable_eq (α := R.zeroGroup)
  obtain ⟨d, hSch⟩ := hcus.2.1
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨r, hr, hInt⟩ := hWeight hI d μ inferInstance π 1 Θ hi
    (isTempered_of_isDiscreteSeries hd) (by
      intro a y
      have ha : (a : G) = 1 := R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hI
        (hcus.1.symm ▸ Subgroup.mem_top _) a.property
      simp [ha]) hΘ
  let F (g : R.zeroGroup) := f g
  let C := (schwartzDerivativeSeminorm d [] [] r F).toReal
  let W (g : R.zeroGroup) := sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)
  have hW (g : R.zeroGroup) : 0 ≤ W g :=
    mul_nonneg (sphericalXi_pos d g).le
      (Real.rpow_nonneg (by linarith [R.cartanLength_nonneg (g : G)]) _)
  have hBound (g : R.zeroGroup) : ‖F g‖ ≤ C * W g :=
    HarishChandraSchwartz.norm_le_of_nu
      (fun x : R.zeroGroup => sphericalXi_pos d (x : G)) (fun x => R.cartanLength_nonneg (x : G))
      (hSch.2 [] [] r hr).ne g
  have hΘm : AEStronglyMeasurable Θ μ := by
    have hs := Measure.restrict_eq_self_of_ae_mem (R.ae_isRegular_of_connected_fullSlice hcus.1 h𝔱.1 μ)
    rw [← hs]
    exact hΘ.1.aestronglyMeasurable R.isOpen_regularZeroGroup.measurableSet
  refine (hInt.norm.const_mul C).mono' ((hf.comp continuous_subtype_val).aestronglyMeasurable.mul hΘm)
    (Filter.Eventually.of_forall fun g => ?_)
  change ‖F g * Θ g‖ ≤ C * ‖Θ g * (W g : ℂ)‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW g)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right (hBound g) (norm_nonneg (Θ g))

/-- The global pairing of a continuous cusp form with a discrete series character
is the compact Cartan moment divided by the Weyl order, given the character weight estimate. -/
theorem IsFullGroupCuspForm.integral_mul_discreteSeriesCharacter
    [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    {τ : Measure (R.compactCartanSubgroup 𝔱)} [τ.IsHaarMeasure] [IsProbabilityMeasure τ]
    (hcus : R.IsFullGroupCuspForm f) (hf : Continuous f) (h𝔱 : R.IsCompactCartan 𝔱)
    (hWeight : TemperedCharacterWeightIntegrableStatement.{u,v,w} R)
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ) :
    (∫ g, f (g : G) * Θ g ∂μ) =
      (Nat.card (R.cartanWeylGroup 𝔱) : ℂ)⁻¹ * R.cartanMoment hcus.1 𝔱 μ τ f Θ :=
  R.integral_mul_regularCharacter_eq_inv_mul_cartanMoment hcus.1 h𝔱 continuous_const hΘ hf
    (hcus.integrable_mul_discreteSeriesCharacter hf h𝔱 hWeight hi hd hΘ)
    (hcus.hasVanishingNoncompactOrbitalIntegrals hf h𝔱 μ)

end RealReductiveGroup
end Langlands.RealReductive
