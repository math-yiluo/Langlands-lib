import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Group.OpenHomLeftQuotient
import Langlands.Representation.RealReductive.CartanOrbitalVanishing
import Langlands.Representation.RealReductive.OrbitalIntegral

/-! # Transport of vanishing on Cartan quotients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem cartanSubgroup_le_centralizer (hR : R.IsConnectedRealPoints)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (h : R.cartanSubgroup 𝔥) : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {(h : R.zeroGroup)} :=
  fun _ hy => Subgroup.mem_centralizer_singleton_iff.mpr
    (R.commute_of_mem_cartanSubgroup hR h𝔥 hy h.2).eq

/-- Vanishing for all compatible measures on a conjugate Cartan quotient
gives vanishing on the original Cartan quotient. -/
theorem cartanOrbitalVanishes_of_conj (hR : R.IsConnectedRealPoints)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (f : R.zeroGroup → ℂ)
    (g : R.zeroGroup) {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (hconj : R.IsCartanSubalgebra (R.conjSubalgebra (g : G) 𝔥))
    (hv : CartanOrbitalVanishes μ f (R.conjSubalgebra (g : G) 𝔥)) :
    CartanOrbitalVanishes μ f 𝔥 := by
  intro μH _ _ ν hν h hh
  let H := R.cartanSubgroup 𝔥
  let K := R.cartanSubgroup (R.conjSubalgebra (g : G) 𝔥)
  let e : R.zeroGroup ≃ₜ* R.zeroGroup :=
    { toMulEquiv := MulAut.conj g
      continuous_toFun := by
        change Continuous fun x => g * x * g⁻¹
        fun_prop
      continuous_invFun := by
        change Continuous fun x => g⁻¹ * x * g
        fun_prop }
  have hK : K = H.map e.toMonoidHom := R.cartanSubgroup_conjSubalgebra g 𝔥
  have he (x : R.zeroGroup) : e x ∈ K ↔ x ∈ H := by
    rw [hK]
    exact ⟨fun ⟨y, hy, hxy⟩ => e.injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  let eH := subgroupContinuousMulEquiv e H K he
  have hcomap : H = K.comap e.toMonoidHom := Subgroup.ext fun x => (he x).symm
  let eQ := leftQuotientHomeomorphOfOpenHom e.toMonoidHom H K hcomap e.continuous
    e.toHomeomorph.isOpenMap
    (fun y => ⟨e.symm y, by
      change y * (e (e.symm y))⁻¹ ∈ K
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact K.one_mem⟩)
  have heQ (x : R.zeroGroup) : eQ (leftQuotientMap H x) = leftQuotientMap K (e x) := rfl
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : IsMulRightInvariant μ :=
    R.isMulRightInvariant_zeroGroup_haar (connectedRealPointsInnerType 𝔸 G R hR) μ
  have hμ : Measure.map e μ = μ := by
    change Measure.map ((fun x : R.zeroGroup => x * g⁻¹) ∘ fun x => g * x) μ = μ
    rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  let μK : Measure K := Measure.map eH μH
  let νK : Measure (LeftQuotient K) := Measure.map eQ ν
  let : μK.IsHaarMeasure := eH.isHaarMeasure_map (μ := μH)
  let : IsMulRightInvariant μK := isMulRightInvariant_map eH μH
  have hνK : IsCompatible K μ μK νK := by
    rw [← hμ]
    exact isCompatible_map_equiv e H K eH (fun _ => rfl) eQ heQ μ μH ν hν
  let h' : K := eH h
  have hh' : R.IsRegular ((h' : R.zeroGroup) : G) := by
    change R.weylDiscriminant ((g : G) * ((h : R.zeroGroup) : G) * (g : G)⁻¹) ≠ 0
    rw [R.weylDiscriminant_conj hR]
    exact hh
  have hz := hv μK νK hνK h' hh'
  let F := centralizingOrbitFunction K (h' : R.zeroGroup) f
  have hHle : H ≤ Subgroup.centralizer {(h : R.zeroGroup)} :=
    cartanSubgroup_le_centralizer hR h𝔥 h
  have hKle : K ≤ Subgroup.centralizer {(h' : R.zeroGroup)} :=
    cartanSubgroup_le_centralizer hR hconj h'
  have htransport (q : LeftQuotient H) :
      centralizingOrbitFunction H (h : R.zeroGroup) f q = F (rightTranslate K g (eQ q)) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change centralizingOrbitFunction H (h : R.zeroGroup) f (leftQuotientMap H x) =
        F (rightTranslate K g (eQ (leftQuotientMap H x)))
      rw [heQ]
      change centralizingOrbitFunction H (h : R.zeroGroup) f (Quotient.mk _ x) =
        F (rightTranslate K g (Quotient.mk _ (e x)))
      rw [rightTranslate_mk, centralizingOrbitFunction_mk hHle f x]
      change f (x⁻¹ * (h : R.zeroGroup) * x) =
        centralizingOrbitFunction K (h' : R.zeroGroup) f (Quotient.mk _ (e x * g))
      rw [centralizingOrbitFunction_mk hKle f (e x * g)]
      apply congrArg f
      change x⁻¹ * (h : R.zeroGroup) * x =
        (g * x * g⁻¹ * g)⁻¹ * (g * (h : R.zeroGroup) * g⁻¹) * (g * x * g⁻¹ * g)
      group
  change (∫ q : LeftQuotient H, centralizingOrbitFunction H (h : R.zeroGroup) f q ∂ν) = 0
  simp_rw [htransport]
  calc
    (∫ q, F (rightTranslate K g (eQ q)) ∂ν) =
        ∫ q, F (rightTranslate K g q) ∂νK :=
      (integral_map_equiv (μ := ν) eQ.toMeasurableEquiv
        (fun q => F (rightTranslate K g q))).symm
    _ = ∫ q, F q ∂νK :=
      (hνK.right_invariant g).integral_comp (rightTranslate K g).toMeasurableEquiv.measurableEmbedding F
    _ = 0 := hz

private def subgroupOfContinuousEquiv {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {L Z : Subgroup Γ} (hle : L ≤ Z) : L.subgroupOf Z ≃ₜ* L where
  toMulEquiv := Subgroup.subgroupOfEquivOfLe hle
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- At a regular element, vanishing on its fixed Cartan quotient implies
vanishing for the full centralizer quotient of any supplied measure data. -/
theorem orbitalIntegralOn_eq_zero_of_fixedCartan (hR : R.IsConnectedRealPoints)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (f : R.zeroGroup → ℂ)
    (γ : R.zeroGroup) (measures : OrbitalMeasureData μ γ)
    (h𝔥 : R.IsCartanSubalgebra (R.fixedSubalgebra (γ : G)))
    (hγ : γ ∈ R.cartanSubgroup (R.fixedSubalgebra (γ : G)))
    (hle : R.cartanSubgroup (R.fixedSubalgebra (γ : G)) ≤ Subgroup.centralizer {γ})
    (hindex : (R.cartanSubgroup (R.fixedSubalgebra (γ : G))).relIndex
      (Subgroup.centralizer {γ}) ≠ 0)
    (hv : CartanOrbitalVanishes μ f (R.fixedSubalgebra (γ : G)))
    (hreg : R.IsRegular (γ : G)) : orbitalIntegralOn measures f = 0 := by
  let 𝔥 := R.fixedSubalgebra (γ : G)
  let L := R.cartanSubgroup 𝔥
  let Z := twistedCentralizer (MonoidHom.id R.zeroGroup) γ
  have hZeq : Z = Subgroup.centralizer {γ} := twistedCentralizer_id γ
  have hLZ : L ≤ Z := hZeq ▸ hle
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : IsMulRightInvariant μ :=
    R.isMulRightInvariant_zeroGroup_haar (connectedRealPointsInnerType 𝔸 G R hR) μ
  have hLc : IsClosed (L : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have hZc : IsClosed (Z : Set R.zeroGroup) := by
    rw [hZeq]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace L := hLc.locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace Z := hZc.locallyCompactSpace
  let : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology _
  let μL : Measure L := haar
  let : IsMulRightInvariant μL := ⟨fun z => by
    have he : (fun x : L => x * z) = fun x => z * x := funext fun x =>
      Subtype.ext (R.commute_of_mem_cartanSubgroup hR h𝔥 x.2 z.2).eq
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨νL, hνL⟩ := compatibleMeasureExists L hLc μ μL
  let E := L.subgroupOf Z
  let e : E ≃ₜ* L := subgroupOfContinuousEquiv hLZ
  have hEc : IsClosed (E : Set Z) := hLc.preimage continuous_subtype_val
  let : LocallyCompactSpace E := hEc.locallyCompactSpace
  let : SecondCountableTopology E := TopologicalSpace.Subtype.secondCountableTopology _
  let μE : Measure E := Measure.map e.symm μL
  let : μE.IsHaarMeasure := e.symm.isHaarMeasure_map (μ := μL)
  let : IsMulRightInvariant μE := isMulRightInvariant_map e.symm μL
  have hμE : MeasurePreserving e μE μL := by
    refine ⟨e.continuous.measurable, ?_⟩
    change (μL.map (e.symm : L → E)).map (e : E → L) = μL
    have heM : Measurable (e : E → L) := e.continuous.measurable
    have hesM : Measurable (e.symm : L → E) := e.symm.continuous.measurable
    rw [Measure.map_map heM hesM, show (e : E → L) ∘ (e.symm : L → E) = id from
      funext e.apply_symm_apply, Measure.map_id]
  let : MeasurableSpace (LeftQuotient E) := borel _
  let : BorelSpace (LeftQuotient E) := ⟨rfl⟩
  let : measures.centralizer.IsHaarMeasure := measures.haar
  let : IsMulRightInvariant measures.centralizer := measures.rightInvariant
  obtain ⟨νE, hνE⟩ := compatibleMeasureExists E hEc measures.centralizer μE
  have hEindex : E.index ≠ 0 := by
    change L.relIndex Z ≠ 0
    simpa only [hZeq] using hindex
  let : Finite (LeftQuotient E) := by
    let := Subgroup.index_ne_zero_iff_finite.mp hEindex
    exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel E).symm
  let : νE.Regular := hνE.regular
  have hfinite : νE Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  let p := leftQuotientProjection hLZ
  have hmap : νL.map p = νE Set.univ • measures.quotient :=
    IsCompatible.map_leftQuotientProjection hLZ hZc hLc hμE measures.compatible hνL hνE hfinite
  let F := twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ f
  change (∫ q, F q ∂measures.quotient) = 0
  by_cases hF : Integrable F measures.quotient
  swap
  · exact integral_undef hF
  have hFmap : AEStronglyMeasurable F (νL.map p) := by
    rw [hmap]
    exact (hF.smul_measure hfinite).aestronglyMeasurable
  have hcomp (q : LeftQuotient L) : centralizingOrbitFunction L γ f q = F (p q) := by
    induction q using Quotient.inductionOn with
    | h x =>
      change centralizingOrbitFunction L γ f (Quotient.mk _ x) = F (Quotient.mk _ x)
      rw [centralizingOrbitFunction_mk hle]
      rfl
  have hzero : (∫ q, F (p q) ∂νL) = 0 := by
    have hz := hv μL νL hνL ⟨γ, hγ⟩ hreg
    change (∫ q : LeftQuotient L, centralizingOrbitFunction L γ f q ∂νL) = 0 at hz
    simpa only [hcomp] using hz
  have hmul : (νE Set.univ).toReal • (∫ q, F q ∂measures.quotient) = 0 := by
    rw [← integral_smul_measure, ← hmap,
      integral_map (continuous_leftQuotientProjection hLZ).measurable.aemeasurable hFmap]
    exact hzero
  have hc : (νE Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hνE.nonzero) hfinite).ne'
  exact (smul_eq_zero.mp hmul).resolve_left hc

end Langlands.RealReductive
