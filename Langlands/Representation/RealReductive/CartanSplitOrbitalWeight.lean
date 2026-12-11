import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.WeylIntegrationStatement
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Orbital estimates from the split part of a Cartan subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure Set
open scoped Langlands.RealReductive ENNReal

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

private def cartanSplitExp (h𝔥 : R.IsThetaStableCartan 𝔥) :
    Multiplicative (R.cartanSplitSubspace 𝔥) →* R.zeroGroup where
  toFun X := ⟨R.exp (X.toAdd : R.lieAlgebra),
    (R.mem_lieZeroGroup_iff_exp _).mp X.toAdd.property.2.2⟩
  map_one' := Subtype.ext R.exp_zero
  map_mul' X Y := Subtype.ext (R.exp_add_of_commute
    (R.commute_of_mem_thetaStableCartan h𝔥 X.toAdd.property.1 Y.toAdd.property.1))

/-- The split part `H_R` of a θ-stable Cartan subgroup in `⁰G`, obtained by exponentiating
the Cartan's self-adjoint Lie algebra directions in `Lie(⁰G)`. -/
def cartanSplitSubgroup (h𝔥 : R.IsThetaStableCartan 𝔥) : Subgroup R.zeroGroup :=
  (cartanSplitExp h𝔥).range

scoped instance cartanSplitQuotientMeasurableSpace (h𝔥 : R.IsThetaStableCartan 𝔥) :
    MeasurableSpace (LeftQuotient (R.cartanSplitSubgroup h𝔥)) := borel _

scoped instance cartanSplitQuotientBorelSpace (h𝔥 : R.IsThetaStableCartan 𝔥) :
    BorelSpace (LeftQuotient (R.cartanSplitSubgroup h𝔥)) := ⟨rfl⟩

theorem cartanSplitSubgroup_le (h𝔥 : R.IsThetaStableCartan 𝔥) :
    R.cartanSplitSubgroup h𝔥 ≤ R.cartanSubgroup 𝔥 := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥
  rintro _ ⟨X, rfl⟩
  have h : (e (1, X.toAdd) : R.zeroGroup) = cartanSplitExp h𝔥 X := by
    apply Subtype.ext
    change ((e (1, X.toAdd) : R.zeroGroup) : G) = R.exp (X.toAdd : R.lieAlgebra)
    simpa only [OneMemClass.coe_one, one_mul] using he 1 X.toAdd
  exact h ▸ (e (1, X.toAdd)).property

theorem isClosed_cartanSplitSubgroup (h𝔥 : R.IsThetaStableCartan 𝔥) :
    IsClosed (R.cartanSplitSubgroup h𝔥 : Set R.zeroGroup) := by
  let : T2Space G := R.t2Space
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥
  let S : Set (R.cartanCompactPart 𝔥 × R.cartanSplitSubspace 𝔥) := {1} ×ˢ univ
  have hS : IsClosed S := isClosed_singleton.prod isClosed_univ
  have hImage : Subtype.val '' (e '' S) = (R.cartanSplitSubgroup h𝔥 : Set R.zeroGroup) := by
    ext g
    constructor
    · rintro ⟨_, ⟨⟨t, X⟩, ht, rfl⟩, rfl⟩
      have ht' : t = 1 := ht.1
      subst t
      refine ⟨Multiplicative.ofAdd X, ?_⟩
      apply Subtype.ext
      change R.exp (X : R.lieAlgebra) = ((e (1, X) : R.zeroGroup) : G)
      simpa only [OneMemClass.coe_one, one_mul] using (he 1 X).symm
    · rintro ⟨X, rfl⟩
      refine ⟨e (1, X.toAdd), ⟨(1, X.toAdd), ⟨rfl, mem_univ _⟩, rfl⟩, ?_⟩
      apply Subtype.ext
      change ((e (1, X.toAdd) : R.zeroGroup) : G) = R.exp (X.toAdd : R.lieAlgebra)
      simpa only [OneMemClass.coe_one, one_mul] using he 1 X.toAdd
  rw [← hImage]
  exact (R.isClosed_cartanSubgroup 𝔥).isClosedEmbedding_subtypeVal.isClosedMap _
    (e.isClosedMap _ hS)

/-- The quotient of a Cartan subgroup by its split part is a continuous image of its
compact part. -/
theorem compactSpace_cartanSplitLeftQuotient (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) :
    CompactSpace (LeftQuotient ((R.cartanSplitSubgroup h𝔥).subgroupOf (R.cartanSubgroup 𝔥))) := by
  let H := R.cartanSubgroup 𝔥
  let T := R.cartanCompactPart 𝔥
  let E := (R.cartanSplitSubgroup h𝔥).subgroupOf H
  let k : T → H := fun t => ⟨t, t.property.1⟩
  let q := leftQuotientMap E
  let : CompactSpace T := isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔥)
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥
  have hSurj : Function.Surjective (q ∘ k) := by
    intro p
    induction p using Quotient.inductionOn with
    | h z =>
      obtain ⟨⟨t, X⟩, rfl⟩ := e.surjective z
      let a := cartanSplitExp h𝔥 (Multiplicative.ofAdd X)
      have ha : a ∈ R.cartanSplitSubgroup h𝔥 := ⟨_, rfl⟩
      let y : H := ⟨a, R.cartanSplitSubgroup_le h𝔥 ha⟩
      have hz : e (t, X) = y * k t := by
        have htz : e (t, X) = k t * y := Subtype.ext (Subtype.ext (he t X))
        rw [htz]
        exact Subtype.ext (R.commute_of_mem_cartanSubgroup hR h𝔥.1 (k t).2 y.2).eq
      refine ⟨t, ?_⟩
      symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change k t * (e (t, X))⁻¹ ∈ E
      rw [hz, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact E.inv_mem (show y ∈ E from ha)
  refine ⟨?_⟩
  rw [← hSurj.range_eq, ← image_univ]
  exact isCompact_univ.image ((leftQuotient_isOpenQuotientMap E).continuous.comp
    (continuous_subtype_val.subtype_mk _))

/-- Compatible measures on the split and full Cartan quotients compare by a positive finite
factor that depends only on the measures. -/
theorem exists_map_cartanSplitLeftQuotient (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (μL : Measure (R.cartanSplitSubgroup h𝔥)) [μL.IsHaarMeasure] [IsMulRightInvariant μL]
    {νH : Measure (LeftQuotient (R.cartanSubgroup 𝔥))}
    {νL : Measure (LeftQuotient (R.cartanSplitSubgroup h𝔥))}
    (hνH : IsCompatible (R.cartanSubgroup 𝔥) μ μH νH)
    (hνL : IsCompatible (R.cartanSplitSubgroup h𝔥) μ μL νL) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      νL.map (leftQuotientProjection (R.cartanSplitSubgroup_le h𝔥)) = c • νH := by
  let H := R.cartanSubgroup 𝔥
  let L := R.cartanSplitSubgroup h𝔥
  let E := L.subgroupOf H
  have hle : L ≤ H := R.cartanSplitSubgroup_le h𝔥
  let e : E ≃ₜ* L :=
    { toMulEquiv := Subgroup.subgroupOfEquivOfLe hle
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : T2Space G := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have hLc : IsClosed (L : Set R.zeroGroup) := R.isClosed_cartanSplitSubgroup h𝔥
  have hEc : IsClosed (E : Set H) := hLc.preimage continuous_subtype_val
  let : LocallyCompactSpace H := hHc.locallyCompactSpace
  let : LocallyCompactSpace L := hLc.locallyCompactSpace
  let : LocallyCompactSpace E := hEc.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology E := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace (LeftQuotient E) := borel _
  let : BorelSpace (LeftQuotient E) := ⟨rfl⟩
  let : CompactSpace (LeftQuotient E) := R.compactSpace_cartanSplitLeftQuotient hR h𝔥
  let μE : Measure E := μL.map e.symm
  let : μE.IsHaarMeasure := e.symm.isHaarMeasure_map (μ := μL)
  let : IsMulRightInvariant μE := isMulRightInvariant_map e.symm μL
  have hμE : MeasurePreserving e μE μL := by
    refine ⟨e.continuous.measurable, ?_⟩
    change (μL.map (e.symm : L → E)).map (e : E → L) = μL
    have heM : Measurable (e : E → L) := e.continuous.measurable
    have hesM : Measurable (e.symm : L → E) := e.symm.continuous.measurable
    rw [Measure.map_map heM hesM,
      show (e : E → L) ∘ (e.symm : L → E) = id from funext e.apply_symm_apply, Measure.map_id]
  obtain ⟨νE, hνE⟩ := compatibleMeasureExists E hEc μH μE
  let : νE.Regular := hνE.regular
  have hfinite : νE univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  exact ⟨νE univ, Measure.measure_univ_ne_zero.mpr hνE.nonzero, hfinite,
    IsCompatible.map_leftQuotientProjection hle hHc hLc hμE hνH hνL hνE hfinite⟩

/-- Integrability transfers from the split Cartan quotient to the full one, and the absolute
orbital integrals on the two quotients differ by one fixed positive scalar. -/
theorem exists_cartanOrbitalIntegral_norm_split_factor
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (μL : Measure (R.cartanSplitSubgroup h𝔥)) [μL.IsHaarMeasure] [IsMulRightInvariant μL]
    {νH : Measure (LeftQuotient (R.cartanSubgroup 𝔥))}
    {νL : Measure (LeftQuotient (R.cartanSplitSubgroup h𝔥))}
    (hνH : IsCompatible (R.cartanSubgroup 𝔥) μ μH νH)
    (hνL : IsCompatible (R.cartanSplitSubgroup h𝔥) μ μL νL) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (s : R.cartanSubgroup 𝔥) (f : R.zeroGroup → ℂ), Continuous f →
        (Integrable (centralizingOrbitFunction (R.cartanSplitSubgroup h𝔥) (s : R.zeroGroup) f) νL ↔
          Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) f) νH) ∧
        (∫ q, ‖centralizingOrbitFunction (R.cartanSplitSubgroup h𝔥) (s : R.zeroGroup) f q‖ ∂νL) =
          c * ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) f q‖ ∂νH := by
  let H := R.cartanSubgroup 𝔥
  let L := R.cartanSplitSubgroup h𝔥
  have hle : L ≤ H := R.cartanSplitSubgroup_le h𝔥
  let p := leftQuotientProjection hle
  have hp := (continuous_leftQuotientProjection hle).measurable.aemeasurable (μ := νL)
  obtain ⟨c, hc, hfin, hmap⟩ := R.exists_map_cartanSplitLeftQuotient hR h𝔥 μ μH μL hνH hνL
  refine ⟨c.toReal, ENNReal.toReal_pos hc hfin, fun s f hf => ?_⟩
  have hCentral : H ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
    fun _ hz => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR h𝔥.1 hz s.2).eq
  let F := centralizingOrbitFunction H (s : R.zeroGroup) f
  have hF : Continuous F := by
    apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
    change Continuous (fun x : R.zeroGroup =>
      centralizingOrbitFunction H (s : R.zeroGroup) f (Quotient.mk _ x))
    simp only [centralizingOrbitFunction_mk hCentral]
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hcomp : centralizingOrbitFunction L (s : R.zeroGroup) f = fun q => F (p q) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change centralizingOrbitFunction L (s : R.zeroGroup) f (Quotient.mk _ x) =
        centralizingOrbitFunction H (s : R.zeroGroup) f (Quotient.mk _ x)
      rw [centralizingOrbitFunction_mk (hle.trans hCentral), centralizingOrbitFunction_mk hCentral]
  change νL.map p = c • νH at hmap
  constructor
  · change Integrable (centralizingOrbitFunction L (s : R.zeroGroup) f) νL ↔ Integrable F νH
    rw [hcomp]
    change Integrable (F ∘ p) νL ↔ Integrable F νH
    rw [← integrable_map_measure hF.aestronglyMeasurable hp, hmap, integrable_smul_measure hc hfin]
  · change (∫ q, ‖centralizingOrbitFunction L (s : R.zeroGroup) f q‖ ∂νL) =
      c.toReal * ∫ q, ‖F q‖ ∂νH
    rw [hcomp, ← integral_map hp hF.norm.aestronglyMeasurable, hmap,
      integral_smul_measure, smul_eq_mul]

end Langlands.RealReductive.RealReductiveGroup
