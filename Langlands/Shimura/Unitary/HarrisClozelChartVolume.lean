import Langlands.Shimura.Unitary.UnitaryChartAssociatedMeasures
import Langlands.Shimura.Unitary.UnitaryChartConjugacy

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open NumberField MeasureTheory MeasureTheory.Measure TopologicalSpace Topology
open scoped TensorProduct ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open Langlands.BaseChange KottwitzLocal KottwitzUnramified TraceFormula UnitaryFundamentalLemma
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (gamma : UnitaryPoints p D)

/-- The subspace of skew elements commuting with the reference unit. -/
def chartTangentSpace : Submodule (BaseField p) (BaseField p ⊗[ℚ] A) where
  carrier := {z | IsUnitaryTangent p D (unitaryUnit p D gamma) z}
  zero_mem' := by simp [IsUnitaryTangent]
  add_mem' {x y} hx hy := by
    change IsUnitaryTangent p D (unitaryUnit p D gamma) x at hx
    change IsUnitaryTangent p D (unitaryUnit p D gamma) y at hy
    constructor
    · rw [AlgebraInvolution.apply_add, add_add_add_comm, hx.1, hy.1, add_zero]
    · rw [mul_add, add_mul, hx.2, hy.2]
  smul_mem' a x hx := by
    change IsUnitaryTangent p D (unitaryUnit p D gamma) x at hx
    constructor
    · rw [AlgebraInvolution.apply_smul, ← smul_add, hx.1, smul_zero]
    · rw [mul_smul_comm, smul_mul_assoc, hx.2]

/-- A reference tangent volume at scale one. -/
def chartTangentVolume : UnitaryTangentVolume gamma := by
  let _ : FiniteDimensional K A := D.finite
  let _ : FiniteDimensional ℚ A := FiniteDimensional.trans ℚ K A
  let F := BaseField p
  let T := chartTangentSpace gamma
  let b := Module.finBasis F T
  refine ⟨Module.finrank F T, fun i => (b i).val, ⟨fun i => (b i).property, ?_⟩, 1, one_pos⟩
  intro z hz
  let zT : T := ⟨z, hz⟩
  have sum_val (a : Fin (Module.finrank F T) → F) :
      (↑(∑ i, a i • b i) : F ⊗[ℚ] A) = ∑ i, a i • (b i).val :=
    (map_sum T.subtype _ _).trans (Finset.sum_congr rfl fun i _ => map_smul T.subtype _ _)
  refine ⟨fun i => b.repr zT i, ?_, ?_⟩
  · exact (congrArg Subtype.val (b.sum_repr zT)).symm.trans (sum_val fun i => b.repr zT i)
  · intro a ha
    have hsum : ∑ i, a i • b i = zT := by
      apply Subtype.ext
      rw [sum_val]
      exact ha.symm
    have hrepr := b.repr_sum_self a
    rw [hsum] at hrepr
    exact hrepr.symm

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hreg : ∀ w, ((chartUnit c gamma).val w).charpoly.Separable)

include hreg in
/-- Every right invariant Haar measure on the regular centralizer can be used as
the reference measure by choosing the scale of the tangent volume. -/
theorem exists_chartTangentVolume (m : Measure (UnitaryCentralizer gamma))
    [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    ∃ V : UnitaryTangentVolume gamma, V.AssociatedUnitaryHaar gamma m := by
  let _ := unitaryCentralizer_t2Space gamma
  let _ := unitaryCentralizer_locallyCompactSpace gamma
  let _ := unitaryCentralizer_secondCountableTopology gamma
  let V := chartTangentVolume gamma
  obtain ⟨m₀, hm₀, _, _⟩ := exists_transportedHaar_of_regular c gamma hreg V
  obtain ⟨hh, _, eid, heid, g, hg, b, hb, hdet, k, hk⟩ := hm₀
  let r := haarScalarFactor m m₀
  have hr : 0 < r := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨{ V with scale := r * V.scale, scale_pos := mul_pos hr V.scale_pos },
    inferInstance, inferInstance, eid, heid, g, hg, b, hb, hdet, k, ?_⟩
  intro j hj
  have hm : m = r • m₀ := isMulLeftInvariant_eq_smul _ _
  rw [hm, Measure.smul_apply, hk j hj]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]

variable {gamma} {V : UnitaryTangentVolume gamma} {m : Measure (UnitaryCentralizer gamma)}

include hreg in
/-- Conjugation of chart coordinates suffices to identify the associated ordinary measure. -/
theorem associatedUnitaryHaar_map (hm : V.AssociatedUnitaryHaar gamma m)
    {x : UnitaryPoints p D} (h : LinearPoints K n p)
    (hh : h * chartUnit c gamma * h⁻¹ = chartUnit c x)
    (e : UnitaryCentralizer gamma ≃ₜ* UnitaryCentralizer x)
    (he : ∀ z, chartUnit c (e z).val = h * chartUnit c z.val * h⁻¹) :
    V.AssociatedUnitaryHaar x (Measure.map e m) := by
  obtain ⟨nu, hnu, hu, _⟩ := exists_transportedHaar_of_regular c gamma hreg V
  have hmnu := associatedUnitaryHaar_unique c gamma hreg V gamma ⟨1, by simp⟩ m nu hm hnu
  have hx := (isUnitaryStablyConjugate_iff_chartConjugate c hreg x).mpr ⟨h, hh⟩
  obtain ⟨e', he', _, heν, _⟩ := (hu x hx).2 h hh
  have hee : (⇑e) = ⇑e' := funext fun z =>
    Subtype.ext (chartUnit_injective c ((he z).trans (he' z).symm))
  rw [hmnu, hee]
  exact heν

include hreg in
/-- The same normalization passes to a twisted centralizer by conjugating the norm. -/
theorem associatedLinearHaar_map (hm : V.AssociatedUnitaryHaar gamma m)
    {δ : LinearPoints K n p} (h : LinearPoints K n p)
    (hh : h * chartUnit c gamma * h⁻¹ = UnitaryFundamentalLemma.twistedNorm c δ)
    (e : UnitaryCentralizer gamma ≃ₜ* twistedCentralizer (chartTwist c) δ)
    (he : ∀ z, (e z).val = h * chartUnit c z.val * h⁻¹) :
    V.AssociatedLinearHaar c δ (Measure.map e m) := by
  obtain ⟨nu, hnu, _, hd⟩ := exists_transportedHaar_of_regular c gamma hreg V
  have hmnu := associatedUnitaryHaar_unique c gamma hreg V gamma ⟨1, by simp⟩ m nu hm hnu
  have hx := (isUnitaryNormOf_iff_chartConjugate c hreg δ).mpr ⟨h, hh⟩
  obtain ⟨e', he', heν, _⟩ := (hd δ hx).2 h hh
  have hee : (⇑e) = ⇑e' := funext fun z => Subtype.ext ((he z).trans (he' z).symm)
  rw [hmnu, hee]
  exact heν

end Langlands.Shimura.HarrisClozel
