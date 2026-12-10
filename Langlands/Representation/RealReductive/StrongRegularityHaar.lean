import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.CartanWeylPushforward
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # The almost-everywhere Cartan centralizer of a regular element -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure NormedSpace Set Topology
open Langlands.LinearLieGroup Langlands.QuotientIntegration
open scoped Langlands.RealReductive Pointwise ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private conjSubalgebra_fixedSubalgebra from Langlands.Representation.RealReductive.CartanWeylFibres
open private conjSubalgebra_mul from Langlands.Representation.RealReductive.CartanFrameCompact
open private commute_of_innerType from Langlands.Representation.RealReductive.SplitComponentProductProof

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- A zero-group element is strongly regular if it is regular and its centralizer fixes
its fixed Lie algebra pointwise. -/
def IsStronglyRegular (g : R.zeroGroup) : Prop :=
  R.IsRegular (g : G) ∧ Subgroup.centralizer {g} ≤ R.cartanSubgroup (R.fixedSubalgebra (g : G))

theorem IsStronglyRegular.isRegular {g : R.zeroGroup} (hg : R.IsStronglyRegular g) :
    R.IsRegular (g : G) :=
  hg.1

/-- Conjugation by the zero group preserves strong regularity. -/
theorem isStronglyRegular_conj (a : R.zeroGroup) {g : R.zeroGroup}
    (hg : R.IsStronglyRegular g) : R.IsStronglyRegular (a * g * a⁻¹) := by
  refine ⟨(R.isRegular_conjugate_iff _ _).mpr hg.1, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← conjSubalgebra_fixedSubalgebra R,
    R.cartanSubgroup_conjSubalgebra]
  intro b hb
  refine ⟨a⁻¹ * b * a, hg.2 (Subgroup.mem_centralizer_singleton_iff.mpr ?_), ?_⟩
  · have he := Subgroup.mem_centralizer_singleton_iff.mp hb
    calc
      (a⁻¹ * b * a) * g = a⁻¹ * (b * (a * g * a⁻¹)) * a := by group
      _ = a⁻¹ * ((a * g * a⁻¹) * b) * a := by rw [he]
      _ = g * (a⁻¹ * b * a) := by group
  · change a * (a⁻¹ * b * a) * a⁻¹ = b
    group

private theorem continuous_adjoint_zeroGroup_apply :
    Continuous (fun p : R.zeroGroup × R.lieAlgebra => R.adjoint (p.1 : G) p.2) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def, R.coe_adjoint_apply]
  have hg := R.isEmbedding.continuous.comp
    (continuous_subtype_val.comp (continuous_fst :
      Continuous (Prod.fst : R.zeroGroup × R.lieAlgebra → R.zeroGroup)))
  exact (((Units.continuous_val.comp hg).mul (continuous_subtype_val.comp continuous_snd)).mul
    (Units.continuous_val.comp hg.inv))

/-- The locus of strongly regular elements is Borel. -/
theorem measurableSet_stronglyRegular : MeasurableSet {g : R.zeroGroup | R.IsStronglyRegular g} := by
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let := R.t2Space
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : T2Space A := inferInstance
  let : T2Space R.lieAlgebra := IsEmbedding.subtypeVal.t2Space
  let : LocallyCompactSpace R.lieAlgebra :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ R.lieAlgebra
  let : SecondCountableTopology A := inferInstance
  let : SecondCountableTopology R.lieAlgebra :=
    TopologicalSpace.Subtype.secondCountableTopology (R.lieAlgebra : Set A)
  let act : R.zeroGroup × R.lieAlgebra → R.lieAlgebra :=
    fun p => R.adjoint (p.1 : G) p.2
  have hact : Continuous act := R.continuous_adjoint_zeroGroup_apply
  let X := R.zeroGroup × (R.zeroGroup × R.lieAlgebra)
  let B : Set X := {p | Commute p.2.1 p.1 ∧ act (p.1, p.2.2) = p.2.2}
  have hB : IsClosed B := by
    have hg : Continuous (fun p : X => p.1) := continuous_fst
    have h₁ : Continuous (fun p : X => p.2.1) := continuous_fst.comp continuous_snd
    have h₂ : Continuous (fun p : X => p.2.2) := continuous_snd.comp continuous_snd
    have hfixed : Continuous (fun p : X => act (p.1, p.2.2)) :=
      Continuous.comp₂ (g := act) hact hg h₂
    exact (isClosed_eq (h₁.mul hg) (hg.mul h₁)).inter (isClosed_eq hfixed h₂)
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let C : Set B := {p | act (p.1.2.1, p.1.2.2) ≠ p.1.2.2}
  have hC : IsOpen C := by
    have h₁ : Continuous (fun p : B => p.1.2.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have h₂ : Continuous (fun p : B => p.1.2.2) :=
      (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    have hfixed : Continuous (fun p : B => act (p.1.2.1, p.1.2.2)) :=
      Continuous.comp₂ (g := act) hact h₁ h₂
    exact (isClosed_eq hfixed h₂).isOpen_compl
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let p : C → R.zeroGroup := fun z => z.1.1.1
  have hp : Continuous p := (continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val
  have he : Set.range p =
      {g : R.zeroGroup | ¬ Subgroup.centralizer {g} ≤ R.cartanSubgroup (R.fixedSubalgebra (g : G))} := by
    classical
    ext g
    constructor
    · rintro ⟨⟨⟨⟨g, a, Y⟩, ha, hY⟩, hne⟩, rfl⟩ h
      exact hne (R.mem_cartanSubgroup.mp (h (Subgroup.mem_centralizer_singleton_iff.mpr ha.eq))
        Y (R.mem_fixedSubalgebra.mpr hY))
    · intro hg
      have he := not_forall.mp hg
      obtain ⟨a, ha⟩ := he
      have hac : a ∈ Subgroup.centralizer {g} := by
        by_contra hn
        exact ha (fun h => False.elim (hn h))
      have hnc : a ∉ R.cartanSubgroup (R.fixedSubalgebra (g : G)) := fun h => ha (fun _ => h)
      rw [R.mem_cartanSubgroup] at hnc
      push Not at hnc
      obtain ⟨Y, hY, hne⟩ := hnc
      exact ⟨⟨⟨(g, a, Y), Subgroup.mem_centralizer_singleton_iff.mp hac,
        R.mem_fixedSubalgebra.mp hY⟩, hne⟩, rfl⟩
  obtain ⟨S, hS, hEq⟩ := isSigmaCompact_range hp
  have hm : MeasurableSet (Set.range p) := by
    rw [← hEq]
    exact MeasurableSet.iUnion fun i => (hS i).measurableSet
  rw [he] at hm
  convert R.isOpen_regularZeroGroup.measurableSet.diff hm using 1
  ext g
  simp [IsStronglyRegular]

variable {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem measure_commuting_cartan_eq_zero (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (μH : Measure (R.cartanSubgroup h)) [IsHaarMeasure μH] (a : R.zeroGroup)
    (ha : a ∉ R.cartanSubgroup h) :
    μH {s | Commute a (s : R.zeroGroup)} = 0 := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let H := R.cartanSubgroup h
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let S : Set H := {s | Commute a (s : R.zeroGroup)}
  have hm : MeasurableSet S :=
    (isClosed_eq (continuous_const.mul continuous_subtype_val)
      (continuous_subtype_val.mul continuous_const)).measurableSet
  by_contra hpos
  have hsub : S / S ⊆ S := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    change Commute a ((x / y : H) : R.zeroGroup)
    rw [Subgroup.coe_div, div_eq_mul_inv]
    have hx' : Commute a (x : R.zeroGroup) := hx
    have hy' : Commute a (y : R.zeroGroup) := hy
    exact hx'.mul_right hy'.inv_right
  have hnhds : S ∈ 𝓝 (1 : H) :=
    mem_of_superset (div_mem_nhds_one_of_haar_pos μH S hm (pos_iff_ne_zero.mpr hpos)) hsub
  apply ha
  apply R.mem_cartanSubgroup.mpr
  intro Y hY
  obtain ⟨T, hT, hZ⟩ := R.exists_sub_mem_lieZeroGroup hI Y
  let Z := Y - T
  have hTh : T ∈ h := by
    rw [← hh.self_normalizing]
    apply (h.mem_normalizer_iff T).mpr
    intro X _
    have he : ⁅T, X⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_lieSplitComponent hT X).eq)
    simpa only [he] using h.zero_mem
  have hZh : Z ∈ h := h.sub_mem hY hTh
  let e (t : ℝ) : H := ⟨⟨R.exp (t • Z), hZ t⟩, R.mem_cartanSubgroup.mpr fun X hX => by
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    change Commute (R.toUnits (R.exp (t • Z)) : A) (X : A)
    rw [R.coe_toUnits_exp, SetLike.val_smul]
    exact ((R.commute_of_mem_cartan hh hZh hX).smul_left t).exp_left⟩
  have he : Continuous e :=
    ((R.continuous_exp.comp (continuous_id.smul continuous_const)).subtype_mk _).subtype_mk _
  have he0 : e 0 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change R.exp (0 • Z) = 1
    rw [zero_smul, R.exp_zero]
  have hc : ∀ᶠ t : ℝ in 𝓝 0, e t ∈ S := by
    have ht : ContinuousAt e 0 := he.continuousAt
    rw [← he0] at hnhds
    exact ht hnhds
  let a' := ((R.toUnits (a : G)) : A)
  have hEq : (fun t : ℝ => NormedSpace.exp (t • (Z : A)) * a') =ᶠ[𝓝 0]
      fun t => a' * NormedSpace.exp (t • (Z : A)) := by
    filter_upwards [hc] with t ht
    have hcomm : Commute (a : G) (R.exp (t • Z)) :=
      (show Commute a (e t : R.zeroGroup) from ht).map R.zeroGroup.subtype
    have hu := hcomm.map R.toUnits
    have he := congrArg Units.val hu.eq.symm
    simpa only [a', Units.val_mul, R.coe_toUnits_exp, SetLike.val_smul] using he
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (Z : A))) (Z : A) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (Z : A) (0 : ℝ)
  have hcomm : Commute a' (Z : A) :=
    ((hd.mul_const a').congr_of_eventuallyEq hEq.symm).unique (hd.const_mul a') |>.symm
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [show (Y : A) = (Z : A) + (T : A) by
    exact congrArg Subtype.val (sub_add_cancel Y T).symm]
  apply hcomm.add_right
  exact commute_of_innerType R hI (a : G) ⟨T, hT⟩

private theorem ae_isStronglyRegular_cartanSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (μH : Measure (R.cartanSubgroup h)) [IsHaarMeasure μH] :
    ∀ᵐ s : R.cartanSubgroup h ∂μH, R.IsStronglyRegular (s : R.zeroGroup) := by
  classical
  let H := R.cartanSubgroup h
  let N := Subgroup.normalizer (H : Set R.zeroGroup)
  let W := R.cartanWeylGroup h
  let rep : W → N := Quotient.out
  let hI := connectedRealPointsInnerType A G R hR
  let : Finite W := R.finite_cartanWeylGroup_of_innerType hI hh
  have he (w : W) : ∀ᵐ s : H ∂μH,
      Commute (rep w : R.zeroGroup) (s : R.zeroGroup) → (rep w : R.zeroGroup) ∈ H := by
    by_cases hw : (rep w : R.zeroGroup) ∈ H
    · exact Eventually.of_forall fun _ _ => hw
    · have hzero := R.measure_commuting_cartan_eq_zero hI hh μH (rep w : R.zeroGroup) hw
      filter_upwards [(ae_iff.mpr (by simpa only [not_not] using hzero) :
        ∀ᵐ s : H ∂μH, ¬ Commute (rep w : R.zeroGroup) (s : R.zeroGroup))] with s hs hsc
      exact False.elim (hs hsc)
  filter_upwards [R.ae_isRegular_cartanSubgroup hR hh μH, ae_all_iff.mpr he] with s hs ha
  have hh' := R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hs hh s.property
  refine ⟨hs, ?_⟩
  rw [← hh']
  intro a hac
  have haN := R.centralizer_le_normalizer_cartanSubgroup_fixedSubalgebra hR hs hac
  rw [← hh'] at haN
  let n : N := ⟨a, haN⟩
  let w : W := Quotient.mk _ n
  have hrel : (n⁻¹ * rep w : N) ∈ H.subgroupOf N :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq w).symm)
  have hm : a⁻¹ * (rep w : R.zeroGroup) ∈ H := hrel
  have hmul : a * (a⁻¹ * (rep w : R.zeroGroup)) = rep w := by group
  have hac' : Commute a (s : R.zeroGroup) := Subgroup.mem_centralizer_singleton_iff.mp hac
  have hc : Commute (rep w : R.zeroGroup) (s : R.zeroGroup) :=
    hmul ▸ Commute.mul_left hac' (R.commute_of_mem_cartanSubgroup hR hh hm s.property)
  have hmem := H.mul_mem (ha w hc) (H.inv_mem hm)
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using hmem

private theorem ae_isStronglyRegular_cartanRegularConjugates (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (μ : Measure R.zeroGroup) [IsHaarMeasure μ] :
    ∀ᵐ g ∂μ.restrict (R.cartanRegularConjugates h), R.IsStronglyRegular g := by
  let hI := connectedRealPointsInnerType A G R hR
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let H := R.cartanSubgroup h
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let μH : Measure H := haar
  let : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : IsMulRightInvariant μH := ⟨fun a => by
    have he : (fun b : H => b * a) = fun b : H => a * b :=
      funext fun b => Subtype.ext (R.commute_of_mem_cartanSubgroup hR hh.1 b.property a.property).eq
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H (R.isClosed_cartanSubgroup h) μ μH
  let : ν.Regular := hν.regular
  let ψ := R.cartanConjOrbit hR hh.1
  let η := μH.withDensity (R.cartanWeylDensity h)
  have hψ : Measurable ψ := (R.continuous_cartanConjOrbit hR hh.1).measurable
  have hH : ∀ᵐ s : H ∂η, R.IsStronglyRegular (s : R.zeroGroup) :=
    (withDensity_absolutelyContinuous _ _).ae_le (R.ae_isStronglyRegular_cartanSubgroup hR hh.1 μH)
  have hprod : ∀ᵐ z ∂ν.prod η, R.IsStronglyRegular (ψ z) := by
    refine (ae_prod_iff_ae_ae (hψ R.measurableSet_stronglyRegular)).mpr ?_
    exact Eventually.of_forall fun q => hH.mono fun s hs => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      change R.IsStronglyRegular (R.cartanConjOrbit hR hh.1 (Quotient.mk _ x, s))
      rw [R.cartanConjOrbit_mk hR hh.1]
      simpa only [inv_inv] using R.isStronglyRegular_conj x⁻¹ hs
  have hmap := (ae_map_iff hψ.aemeasurable R.measurableSet_stronglyRegular).mpr hprod
  rw [R.map_cartanConjOrbit_eq_smul hR hh μ μH ν hν] at hmap
  let : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_innerType hI hh.1
  exact (ae_ennreal_smul_measure_iff (by exact_mod_cast (Nat.ne_of_gt Nat.card_pos :
    Nat.card (R.cartanWeylGroup h) ≠ 0))).mp hmap

/-- Almost every element of the zero group has its Cartan subgroup as centralizer. -/
theorem ae_isStronglyRegular_zeroGroup (hR : R.IsConnectedRealPoints) (μ : Measure R.zeroGroup)
    [IsHaarMeasure μ] : ∀ᵐ g ∂μ, R.IsStronglyRegular g := by
  classical
  let hI := connectedRealPointsInnerType A G R hR
  obtain ⟨S, hS, hrep⟩ := R.exists_finset_cartanSubalgebra_conj hI
  choose a ha using fun i : S => R.exists_thetaStableCartan_conj hI (hS i.1 i.2)
  let h' (i : S) := R.conjSubalgebra (a i : G) (i : LieSubalgebra ℝ R.lieAlgebra)
  have hcover := R.iUnion_cartanRegularConjugates hR h' (by
    intro k hk
    obtain ⟨j, hj, g, hg⟩ := hrep k hk
    let i : S := ⟨j, hj⟩
    refine ⟨i, a i * g, ?_⟩
    rw [← R.cartanSubgroup_conjSubalgebra, Subgroup.coe_mul, conjSubalgebra_mul R, hg])
  have hpiece (i : S) : ∀ᵐ g ∂μ, g ∈ R.cartanRegularConjugates (h' i) → R.IsStronglyRegular g :=
    (ae_restrict_iff' (R.measurableSet_cartanRegularConjugates (h' i))).mp
      (R.ae_isStronglyRegular_cartanRegularConjugates hR (ha i) μ)
  filter_upwards [R.ae_isRegular_zeroGroup hR μ, ae_all_iff.mpr hpiece] with g hg h
  have hmem : g ∈ ⋃ i, R.cartanRegularConjugates (h' i) := hcover ▸ hg
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact h i hi

end Langlands.RealReductive.RealReductiveGroup
