import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistenceProof
import Langlands.Representation.RealReductive.UnitaryLieMatrixOrbitalIntegral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Measures on the centralizer of the unitary identity
-/

open Filter Function Langlands.QuotientIntegration Langlands.TraceFormula
  MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p
local notation "z" => torusPoint ι n p (0 : TorusAngles ι n)
local notation "Z" => pointCentralizer ι n p z

omit [Fintype ι] in
private theorem mem_unitaryIdentityCentralizer (g : G) : g ∈ Z := by
  have hz : z = 1 := (torusPointHom ι n p).map_one
  change g ∈ twistedCentralizer (MonoidHom.id G) z
  rw [hz, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  exact Commute.one_right g

/-- Inclusion identifies the centralizer of the identity with the full unitary group. -/
def unitaryIdentityCentralizerEquiv : Z ≃ₜ* G where
  toFun := Subtype.val
  invFun g := ⟨g, mem_unitaryIdentityCentralizer g⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

omit [Fintype ι] in
private theorem centralizerLie_unitaryIdentity :
    centralizerLie ι n p (unitaryMatrices ι n p z) = unitaryLie ι n p := by
  have hz : z = 1 := (torusPointHom ι n p).map_one
  rw [hz, show unitaryMatrices ι n p (1 : G) = 1 from rfl]
  ext X
  rw [mem_centralizerLie_iff_mem_unitaryLie, and_iff_left (Commute.one_right X)]

/-- The centralizer density at the identity transports to the ambient trace density. -/
theorem OrbitMeasures.hasTraceDensity_map_identityCentralizer {μ : Measure G} {c : ℝ}
    (M : OrbitMeasures ι n p μ z c) :
    HasTraceDensity ι n (M.centralizer.map unitaryIdentityCentralizerEquiv)
      (unitaryMatrices ι n p) (unitaryLie ι n p) c := by
  let e : Z ≃ₜ* G := unitaryIdentityCentralizerEquiv
  have he : MeasurableEmbedding (e : Z → G) := e.toHomeomorph.measurableEmbedding
  have hd := M.density
  rw [centralizerLie_unitaryIdentity] at hd
  intro b
  have h := hd b
  change Tendsto (fun ε : ℝ =>
      (M.centralizer.map e (unitaryMatrices ι n p ⁻¹' _)).toReal / (2 * ε) ^ _) _ _
  simp_rw [he.map_apply, ← preimage_comp]
  exact h

/-- At the identity, Weil compatibility gives ambient Haar measure as the
quotient mass times the pushforward of the centralizer measure. -/
theorem OrbitMeasures.measure_eq_smul_map_identityCentralizer {μ : Measure G} [IsHaarMeasure μ]
    {c : ℝ} (M : OrbitMeasures ι n p μ z c) :
    μ = M.quotient univ • M.centralizer.map unitaryIdentityCentralizerEquiv := by
  let e : Z ≃ₜ* G := unitaryIdentityCentralizerEquiv
  let η := M.centralizer.map e
  let ν := M.quotient
  let : IsHaarMeasure M.centralizer := M.haar
  let : IsMulRightInvariant M.centralizer := M.rightInvariant
  let : IsHaarMeasure η := e.isHaarMeasure_map M.centralizer
  let : SecondCountableTopology (ProductMatrices ι n) :=
    inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
  let : SecondCountableTopology G := isClosedEmbedding_unitaryMatrices.isEmbedding.secondCountableTopology
  let : ν.Regular := M.compatible.regular
  let : Subsingleton (LeftQuotient Z) := ⟨fun a b =>
    Quotient.inductionOn₂' a b fun x y => Quotient.sound' <| by
      rw [QuotientGroup.rightRel_apply]
      exact mem_unitaryIdentityCentralizer (y * x⁻¹)⟩
  let : CompactSpace (LeftQuotient Z) := inferInstance
  let : (ν univ • η).Regular := Measure.Regular.smul isCompact_univ.measure_lt_top.ne
  change μ = ν univ • η
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let f' (g : G) : ℂ := f g
  have hf' : Continuous f' := Complex.continuous_ofReal.comp f.continuous
  have hS' : HasCompactSupport f' := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have havg : quotientAverage Z M.centralizer f' = fun _ => ∫ g : G, f' g ∂η := by
    funext q
    refine Quotient.inductionOn' q fun g => ?_
    rw [quotientAverage_mk]
    have hg : (e.symm g : G) = g := e.apply_symm_apply g
    change (∫ h : Z, f' (h.val * g) ∂M.centralizer) =
      ∫ h : G, f' h ∂M.centralizer.map e.toHomeomorph.toMeasurableEquiv
    rw [integral_map_equiv]
    rw [← hg]
    exact integral_mul_right_eq_self (μ := M.centralizer) (fun h : Z => f' h.val) (e.symm g)
  have h := M.compatible.integral_formula f' hf' hS'
  rw [havg, integral_const, integral_complex_ofReal, integral_complex_ofReal, Complex.real_smul,
    ← Complex.ofReal_mul] at h
  rw [integral_smul_measure, smul_eq_mul]
  exact (Complex.ofReal_injective h).symm

end

end Langlands.RealReductive
