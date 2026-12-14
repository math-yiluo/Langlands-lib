import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutRange
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Cutoff operators from full central averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPTraceCentralTest

open MeasureTheory Set QuotientIntegration

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Γ : Subgroup G} (t : KPTraceCentralTest Γ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : Representation ℂ G E)
local notation "Z" => Subgroup.center G

/-- The coefficient of the full test evaluated at a representative of a central coset. -/
def fullCoefficient (y : E) (L : E →L[ℂ] ℂ) (q : LeftQuotient Z) : ℂ :=
  t.full q.out * L (R q.out y)

variable [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  (hb : ∀ g, Continuous (R g)) (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center G, z.val ∈ Γ → ∀ y, R z.val y = y)
  [LocallyCompactSpace G] [SecondCountableTopology G] (dg : Measure G) [dg.IsHaarMeasure]

include hb hc in
/-- Averaging the input before acting by the original compact test gives the cutoff operator. -/
theorem integral_cutVector (y : E) :
    (∫ g, t.cut g • R g y ∂dg) = ∫ g, t.f g • R g (t.cutVector R y) ∂dg := by
  let := t.finite
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaFinite t.μ := by infer_instance
  let I := fun (z : Z) (g : G) => t.w z • ((t.ω z : ℂ) • (t.f g • R (z.val⁻¹ * g) y))
  have hI : Continuous (Function.uncurry I) :=
    (t.cutoff.1.comp continuous_fst).smul
      ((Units.continuous_val.comp (t.continuous_char.comp continuous_fst)).smul
      ((t.continuous.comp continuous_snd).smul
      ((hc y).comp ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd))))
  have hs : HasCompactSupport (Function.uncurry I) := by
    apply HasCompactSupport.of_support_subset_isCompact (t.cutoff.2.1.isCompact.prod t.compact.isCompact)
    rintro ⟨z,g⟩ h
    exact ⟨subset_closure (show t.w z ≠ 0 from fun h0 => h (by simp [I, h0])),
      subset_closure (show t.f g ≠ 0 from fun h0 => h (by simp [I, h0]))⟩
  have hf := integral_integral_swap (μ := t.μ) (ν := dg) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  rw [t.integral_eq_cutVector R hb hc dg]
  refine Eq.trans ?_ (hf.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    let X : E →L[ℂ] E := ⟨R z.val⁻¹, hb z.val⁻¹⟩
    have hi : Integrable (fun g => t.f g • R g y) dg :=
      (t.continuous.smul (hc y)).integrable_of_hasCompactSupport t.compact.smul_right
    change t.w z • ((t.ω z : ℂ) • X (∫ g, t.f g • R g y ∂dg)) = _
    rw [← X.integral_comp_comm hi, ← integral_smul, ← integral_smul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    rw [map_smul]
    unfold I
    rw [map_mul, Module.End.mul_apply]
    rfl
  · apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    let X : E →L[ℂ] E := ⟨R g, hb g⟩
    have hi : Integrable (fun z : Z => t.w z • ((t.ω z : ℂ) • R z.val⁻¹ y)) t.μ :=
      (t.cutoff.1.smul ((Units.continuous_val.comp t.continuous_char).smul
        ((hc y).comp continuous_subtype_val.inv))).integrable_of_hasCompactSupport t.cutoff.2.1.smul_right
    change _ = t.f g • X (t.cutVector R y)
    rw [cutVector, ← X.integral_comp_comm hi, ← integral_smul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hz : g * z.val⁻¹ = z.val⁻¹ * g := Subgroup.mem_center_iff.mp (z⁻¹).property g
    unfold I
    rw [← hz, map_mul, Module.End.mul_apply, map_smul, map_smul]
    rw [smul_comm (t.w z) (t.ω z : ℂ), smul_comm (t.w z) (t.f g), smul_comm (t.ω z : ℂ) (t.f g),
      smul_comm (t.ω z : ℂ) (t.w z)]
    rfl

omit [CompleteSpace E] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem fullCoefficient_eq [t.μ.IsMulRightInvariant] {y : E}
    (hy : y ∈ centralCharacterSpace R t.ω 1) (L : E →L[ℂ] ℂ) :
    t.fullCoefficient R y L = quotientAverage Z t.μ (fun x => t.f x * L (R x y)) := by
  funext q
  unfold fullCoefficient
  conv_rhs => rw [← Quotient.out_eq q, quotientAverage_mk]
  rw [full, centerAverage, ← integral_mul_const]
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [← Subgroup.mem_center_iff.mp z.property q.out, map_mul, Module.End.mul_apply,
    (mem_centralCharacterSpace_one R t.ω y).mp hy z, map_smul, map_smul, smul_eq_mul, mul_assoc]

omit [CompleteSpace E] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- On the central character space the full coefficient is well defined on cosets. -/
theorem fullCoefficient_mk [t.μ.IsMulRightInvariant] {y : E}
    (hy : y ∈ centralCharacterSpace R t.ω 1) (L : E →L[ℂ] ℂ) (g : G) :
    t.fullCoefficient R y L (Quotient.mk _ g) = t.full g * L (R g y) := by
  rw [t.fullCoefficient_eq R hy L, quotientAverage_mk, full, centerAverage, ← integral_mul_const]
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [← Subgroup.mem_center_iff.mp z.property g, map_mul, Module.End.mul_apply,
    (mem_centralCharacterSpace_one R t.ω y).mp hy z, map_smul, map_smul, smul_eq_mul, mul_assoc]

section Formula
variable [t.μ.IsMulRightInvariant] [MeasurableSpace (LeftQuotient (Subgroup.center G))]
  {ν : Measure (LeftQuotient (Subgroup.center G))} (hν : IsCompatible (Subgroup.center G) dg t.μ ν)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
include hc hν in
theorem integral_fullCoefficient {y : E} (hy : y ∈ centralCharacterSpace R t.ω 1)
    (L : E →L[ℂ] ℂ) :
    Integrable (t.fullCoefficient R y L) ν ∧
      (∫ q, t.fullCoefficient R y L q ∂ν) = L (∫ g, t.f g • R g y ∂dg) := by
  have hi : Integrable (fun g => t.f g • R g y) dg :=
    (t.continuous.smul (hc y)).integrable_of_hasCompactSupport t.compact.smul_right
  have hc' : Continuous (fun x => t.f x * L (R x y)) := t.continuous.mul (L.continuous.comp (hc y))
  have hs : HasCompactSupport (fun x => t.f x * L (R x y)) := t.compact.mul_right
  rw [t.fullCoefficient_eq R hy L, ← L.integral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]
  exact ⟨hν.averaging_integrable _ hc' hs, hν.integral_formula _ hc' hs⟩

include hb hc hΓ hν in
/-- An arbitrary matrix coefficient of the cutoff action is an integral on the central quotient. -/
theorem integral_cut_coefficient [DiscreteTopology (Γ.subgroupOf Z)] (y : E) (L : E →L[ℂ] ℂ) :
    L (∫ g, t.cut g • R g y ∂dg) = ∫ q, t.fullCoefficient R (t.cutVector R y) L q ∂ν := by
  rw [t.integral_cutVector R hb hc dg]
  exact (t.integral_fullCoefficient R hc dg hν (t.cutVector_mem R hb hc hΓ y) L).2.symm
end Formula

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
include hc hΓ in
theorem cutVector_eq [DiscreteTopology (Γ.subgroupOf Z)] (s : KPTraceCentralTest Γ)
    (hω : t.ω = s.ω) (hm : t.μ = s.μ) (y : E) : t.cutVector R y = s.cutVector R y := by
  let := t.finite
  let := t.invariant
  let U := fun z : Z => (t.ω z : ℂ) • R z.val⁻¹ y
  have hU : Continuous U := (Units.continuous_val.comp t.continuous_char).smul
    ((hc y).comp continuous_subtype_val.inv)
  have hinv (a : Γ.subgroupOf Z) (z : Z) : U (a.val * z) = U z := by
    unfold U
    rw [map_mul, t.trivial a.val a.property, one_mul, Subgroup.coe_mul, mul_inv_rev, map_mul,
      Module.End.mul_apply, show R a.val.val⁻¹ y = y from hΓ (a.val⁻¹) (Γ.inv_mem a.property) y]
  unfold cutVector
  rw [← hω, ← hm]
  refine ext_inner_left ℂ fun u => ?_
  let L := innerSL ℂ u
  change L (∫ z, t.w z • U z ∂t.μ) = L (∫ z, s.w z • U z ∂t.μ)
  have hi (v : KPTraceCentralTest Γ) : Integrable (fun z => v.w z • U z) t.μ :=
    (v.cutoff.1.smul hU).integrable_of_hasCompactSupport v.cutoff.2.1.smul_right
  rw [← L.integral_comp_comm (hi t), ← L.integral_comp_comm (hi s)]
  simp only [map_smul, smul_eq_mul]
  exact t.cutoff.independent t.μ s.cutoff (L.continuous.comp hU) (fun a z => congrArg L (hinv a z))

include hb hc hΓ in
/-- For fixed Haar measures and character, equality of full tests suffices for equality
of the cutoff operators, even with different compact representatives and cutoffs. -/
theorem integral_cut_eq_of_full_eq [DiscreteTopology (Γ.subgroupOf Z)] [dg.IsMulRightInvariant]
    [t.μ.IsHaarMeasure] (s : KPTraceCentralTest Γ) (hω : t.ω = s.ω) (hm : t.μ = s.μ)
    (hf : t.full = s.full) (y : E) :
    (∫ g, t.cut g • R g y ∂dg) = ∫ g, s.cut g • R g y ∂dg := by
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : t.μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure t.μ
  have : t.μ.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) :=
      funext fun a => Subtype.ext (Subgroup.mem_center_iff.mp z.property a.val)
    rw [heq, map_mul_left_eq_self]⟩
  let : MeasurableSpace (LeftQuotient Z) := borel _
  have : BorelSpace (LeftQuotient Z) := ⟨rfl⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists Z hZ dg t.μ
  have : s.μ.IsMulRightInvariant := hm ▸ (inferInstance : t.μ.IsMulRightInvariant)
  have hν' : IsCompatible Z dg s.μ ν := by simpa only [← hm] using hν
  refine ext_inner_left ℂ fun u => ?_
  let L := innerSL ℂ u
  change L _ = L _
  rw [t.integral_cut_coefficient R hb hc hΓ dg hν, s.integral_cut_coefficient R hb hc hΓ dg hν',
    t.cutVector_eq R hc hΓ s hω hm]
  unfold fullCoefficient
  rw [hf]

end Langlands.KazhdanPatterson.KPTraceCentralTest
