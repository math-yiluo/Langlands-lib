import Langlands.Covering.CentralCoverStandardConstantTermBridge
import Langlands.Global.AdelicL2HarishChandraDecomposition

/-! # Folded Harish-Chandra components on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel HarishChandraDecomposition
  ConstantTermComposition Langlands.Analysis.FibreAverage LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (𝓕 : StandardParabolicFamily F G)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "U[" J "]" => standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "D" => fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
local notation "D̃" => π ⁻¹' D

/-- Compatible lifts of all standard adelic radicals. -/
structure CoverStandardRadicalLifts (π : E →* AdelicGroupPoints F G)
    (σ : AdelicGroupPoints.rationalSubgroup F G →* E) where
  lift : ∀ J : Idx, V[J] →* E
  isLift : ∀ J, IsUnipotentLift π σ V[J] (lift J)

include hπ hσ in
theorem nonempty_coverStandardRadicalLifts : Nonempty (CoverStandardRadicalLifts 𝓕 π σ) := by
  choose j hj using fun J : Idx => (existsUnique_standardUnipotentLift hπ hσ 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2).exists
  exact ⟨⟨j, hj⟩⟩

private theorem pow_surjective_standardUnipotent {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (J : Set (characterLattice T)) (hJ : J ⊆ simpleRelativeRoots i ν) (m : ℕ) (hm : 0 < m) :
    Function.Surjective (fun a : adelicPoints F G (standardUnipotent i ν J) => a ^ m) := by
  let jU := Standard.unipotentHom i ν J
  let : IsClosedImmersion jU.hom.hom.left := Standard.isClosedSubgroup_unipotentHom i ν J
  let : IsAffine (Standard.unipotentScheme i ν J).X.left := isAffine_of_isAffineHom jU.hom.hom.left
  let : Smooth (Standard.unipotentScheme i ν J).X.hom := smooth_standardUnipotentScheme i ν hG hi hν J hJ
  rw [standardUnipotent_eq_range F G i ν J]
  exact pow_surjective_adelicImage_of_isUnipotent jU
    (RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν J hJ) inferInstance m hm

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
include hπ in
private theorem lift_comp_of_subgroup_le {U V : SubgroupFunctor G} (hUV : U ≤ V)
    {jU : adelicPoints F G U →* E} {jV : adelicPoints F G V →* E}
    (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
    (hpow : Function.Surjective fun a : adelicPoints F G U => a ^ Nat.card π.ker) :
    jV.comp (adelicInclusion F G hUV) = jU := by
  apply hπ.eq_of_comp_eq_of_power_surjective hpow
  apply MonoidHom.ext
  intro a
  exact (hjV.lift (adelicInclusion F G hUV a)).trans (hjU.lift a).symm

namespace CoverStandardRadicalLifts

variable {𝓕} (j : CoverStandardRadicalLifts 𝓕 π σ)

set_option maxHeartbeats 1600000 in
omit [IsTopologicalGroup E] in
include hπ in
/-- The lift of a contained standard radical is the restriction of the other lift. -/
theorem lift_comp_adelicInclusion {P Q : Idx} (hPQ : U[P] ≤ U[Q]) :
    (j.lift Q).comp (adelicInclusion F G hPQ) = j.lift P := by
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hpow : Function.Surjective (fun a : V[P] => a ^ Nat.card π.ker) :=
    pow_surjective_standardUnipotent 𝓕.i 𝓕.ν 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic
      P.1 P.2 _ Nat.card_pos
  exact lift_comp_of_subgroup_le hπ hPQ (j.isLift P) (j.isLift Q) hpow

/-- The folded constant term indexed by the intersection of a finset with the simple roots. -/
def foldedConstantTerm (S : Finset (characterLattice 𝓕.T)) (f : E → ℂ) : E → ℂ :=
  coverStandardFoldConstantTerm 𝓕.i 𝓕.ν hσ (j.lift (𝓕.finsetIndex S)) f

/-- The normalized quotient constant term along a lifted standard radical. -/
def constantTerm (P : Idx) (f : E → ℂ) : E → ℂ :=
  coverQuotientConstantTerm (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν P.1) (j.lift P) f

include hπ in
theorem foldedConstantTerm_eq_constantTerm (S : Finset (characterLattice 𝓕.T))
    {f : E → ℂ} (hf : Measurable f) (hInv : IsLeftInvariantUnder Λ f) :
    j.foldedConstantTerm hσ S f = j.constantTerm (𝓕.finsetIndex S) f :=
  coverStandardConstantTermBridge hσ 𝓕.i 𝓕.ν hπ 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic
    (𝓕.finsetIndex S).1 (𝓕.finsetIndex S).2 _ (j.isLift _) f hf hInv

include hπ hσ in
theorem measurable_foldedConstantTerm (S : Finset (characterLattice 𝓕.T))
    {f : E → ℂ} (hf : Measurable f) : Measurable (j.foldedConstantTerm hσ S f) := by
  let := hπ.secondCountableTopology
  let : Countable ΓP := countable_of_isDiscrete _ (isDiscrete_parabolicPrincipalSubgroup F p₀)
  let : Countable Λ := (parabolicRationalLift σ p₀).rangeRestrict_surjective.countable
  let P := 𝓕.finsetIndex S
  let hcl : IsClosed (V[P] : Set A) := isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν _
  let : LocallyCompactSpace V[P] := hcl.locallyCompactSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U[P]) :=
    compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic _ P.2
  let : (Measure.haar : Measure V[P]).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F G U[P]
  let : (Measure.haar : Measure V[P]).IsInvInvariant :=
    ConstantTermAverage.isInvInvariant_of_isMulRightInvariant _
  have hDm : MeasurableSet D̃ := (measurableSet_fundamentalDomain ΓP
    (isDiscrete_parabolicPrincipalSubgroup F p₀)).preimage hπ.isCoveringMap.continuous.measurable
  unfold foldedConstantTerm coverStandardFoldConstantTerm
  exact (stronglyMeasurable_foldConstantTerm _ _ hDm _ _
    (j.isLift (𝓕.finsetIndex S)).continuous.measurable Measure.haar _ hf).measurable

include hπ in
private theorem foldedConstantTerm_top_of_mem (f : E → ℂ) {x : E} (hx : x ∈ D̃) :
    j.foldedConstantTerm hσ 𝓕.simpleRootFinset f x = f x := by
  let := hπ.secondCountableTopology
  let P := 𝓕.finsetIndex 𝓕.simpleRootFinset
  let hcl : IsClosed (V[P] : Set A) := isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν _
  let : LocallyCompactSpace V[P] := hcl.locallyCompactSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U[P]) :=
    compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic _ P.2
  have hj (a : V[𝓕.finsetIndex 𝓕.simpleRootFinset]) :
      j.lift (𝓕.finsetIndex 𝓕.simpleRootFinset) a = 1 := by
    rw [show a = 1 from Subtype.ext (𝓕.coe_eq_one_of_mem_top a), map_one]
  have hne : ((Measure.haar : Measure V[P])
      (ConstantTermAverage.rationalFundamentalDomain F G U[P])).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨EisensteinConstantTerm.haar_fundamentalDomain_ne_zero U[P],
      EisensteinConstantTerm.haar_fundamentalDomain_ne_top U[P]⟩
  unfold foldedConstantTerm coverStandardFoldConstantTerm foldConstantTerm
  simp only [hj, one_mul]
  rw [fold_of_mem _ _ hx, setIntegral_const, measureReal_def, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- Alternating sums of folded constant terms give the pointwise component formulas. -/
def foldedComponent (P : Finset (characterLattice 𝓕.T)) (f : E → ℂ) : E → ℂ :=
  alternatingSum (fun S => j.foldedConstantTerm hσ S f) P

omit [IsTopologicalGroup E] in
include hπ in
/-- The pointwise components inherit the left invariances of the corresponding radical. -/
theorem foldedComponent_invariant (P : Finset (characterLattice 𝓕.T)) (f : E → ℂ)
    (hInv : ∀ S, IsLeftInvariantUnder Λ (j.foldedConstantTerm hσ S f) ∧
      IsLeftInvariantUnder (j.lift (𝓕.finsetIndex S)).range (j.foldedConstantTerm hσ S f)) :
    IsLeftInvariantUnder Λ (j.foldedComponent hσ P f) ∧
    IsLeftInvariantUnder (j.lift (𝓕.finsetIndex P)).range (j.foldedComponent hσ P f) := by
  constructor
  · intro l hl x
    simp only [foldedComponent, alternatingSum, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun S _ => by rw [(hInv S).1 l hl]
  · rintro l ⟨w, rfl⟩ x
    simp only [foldedComponent, alternatingSum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSP : (𝓕.finsetIndex S).1 ⊆ (𝓕.finsetIndex P).1 := fun a ha =>
      ⟨Finset.mem_powerset.mp hS ha.1, ha.2⟩
    have hle : U[𝓕.finsetIndex P] ≤ U[𝓕.finsetIndex S] :=
      (((standardParabolicOrder F G 𝓕.connectedReductive 𝓕.T 𝓕.i 𝓕.maximalSplit 𝓕.ν
        𝓕.generic).1 _ _ (𝓕.finsetIndex S).2 (𝓕.finsetIndex P).2).2 hSP).2
    have hw : j.lift (𝓕.finsetIndex P) w ∈ (j.lift (𝓕.finsetIndex S)).range :=
      ⟨adelicInclusion F G hle w, DFunLike.congr_fun (j.lift_comp_adelicInclusion hπ hle) w⟩
    rw [(hInv S).2 _ hw]

/-- Contractive folded constant terms give an alternating decomposition of the
identity operator on the covering weighted frame. -/
def CoverWeightedHarishChandraComponentsStatement : Prop :=
  ∀ (W : A → ℝ≥0∞), Measurable W →
    (∀ l ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν, ∀ x, W (l * x) = W x) →
    (∀ (P : Idx) (w : V[P]) x, W (w.val * x) = W x) →
  let μW := coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W
  let B := Lp ℂ 2 μW
  ∃ Tct : Finset (characterLattice 𝓕.T) → (B →L[ℂ] B),
    (∀ S, ‖Tct S‖ ≤ 1) ∧
    (∀ S (b : B) (f : E → ℂ), Measurable f → f =ᵐ[μW] b →
      Tct S b =ᵐ[μW] j.foldedConstantTerm hσ S f) ∧
    (∀ S f, IsLeftInvariantUnder Λ (j.foldedConstantTerm hσ S f) ∧
      IsLeftInvariantUnder (j.lift (𝓕.finsetIndex S)).range (j.foldedConstantTerm hσ S f)) ∧
    ∑ P ∈ 𝓕.simpleRootFinset.powerset, alternatingSum Tct P = ContinuousLinearMap.id ℂ B

theorem coverWeightedHarishChandraComponents :
    j.CoverWeightedHarishChandraComponentsStatement hπ hσ := by
  intro W hW hWΛ hWV μW B
  choose Tct hTct using fun S : Finset (characterLattice 𝓕.T) =>
    coverStandardConstantTermOperator 𝓕.i 𝓕.ν hπ hσ 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic
      (𝓕.finsetIndex S).1 (𝓕.finsetIndex S).2 _ (j.isLift (𝓕.finsetIndex S)) W hW hWΛ
      (hWV (𝓕.finsetIndex S))
  refine ⟨Tct, fun S => (hTct S).1, fun S => (hTct S).2.1, fun S => (hTct S).2.2, ?_⟩
  rw [sum_alternatingSum]
  ext1 b
  have hb := Lp.aestronglyMeasurable b
  have ha := (hTct 𝓕.simpleRootFinset).2.1 b _ hb.stronglyMeasurable_mk.measurable hb.ae_eq_mk.symm
  have hDm : MeasurableSet D̃ := (measurableSet_fundamentalDomain ΓP
    (isDiscrete_parabolicPrincipalSubgroup F p₀)).preimage hπ.isCoveringMap.continuous.measurable
  have hmem : ∀ᵐ x ∂μW, x ∈ D̃ :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hDm)
  apply Lp.ext
  filter_upwards [ha, hb.ae_eq_mk, hmem] with x hx hbx hDx
  exact hx.trans ((j.foldedConstantTerm_top_of_mem hπ hσ _ hDx).trans hbx.symm)

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
