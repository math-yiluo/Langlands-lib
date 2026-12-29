import Langlands.Stabilization.Ordinary.Spectral.AdelicCutoff
import Langlands.Stabilization.Ordinary.Spectral.AveragedLift
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.TraceFormula.TwistedSupportCompact

/-! Lifting a central test from a smooth extension on the norm-one locus. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported Pointwise Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

open CentralFibre
attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (A : CentralDatum F G)

local notation "B" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G

/-- Identify the kernel acting on norm-one points with the same subgroup
in the ambient adelic group. -/
def ambientKernel : kernel A.Z ≃ₜ* (A.Z ⊓ H : Subgroup B) where
  toFun z := ⟨z.val.val,z.property,z.val.property⟩
  invFun z := ⟨⟨z.val,z.property.2⟩,z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable [LocallyOfFiniteType G.X.hom]

/-- Compact representatives for the support on the norm-one locus. -/
theorem representatives (hd : IsClosed (domain A.Z : Set B)) {p : domain A.Z → ℂ}
    (hc : HasCompactSupportModulo (A.Z.subgroupOf (domain A.Z)) p) :
    ∃ C : Set B, IsCompact C ∧
      ∀ x : H, p (ofNormOne A.Z x) ≠ 0 → x.val ∈ ((A.Z ⊓ H : Subgroup B) : Set B) * C := by
  have : LocallyCompactSpace A.Z := A.closed.locallyCompactSpace
  have : LocallyCompactSpace (domain A.Z) := hd.locallyCompactSpace
  have : SigmaCompactSpace A.Z := A.closed.sigmaCompactSpace
  have hq := isQuotientMap_centralProduct A.Z A.central A.closed hd
  have ho := (centralProduct A.Z A.central).isOpenMap_of_sigmaCompact hq.surjective hq.continuous
  obtain ⟨S,hs,hm⟩ := hc
  obtain ⟨T,ht,hT⟩ :=
    Langlands.TraceFormula.exists_isCompact_subset_image_of_isOpenMap ho hq.surjective hs
  refine ⟨(fun t : A.Z × H => t.2.val) '' T,
    ht.image (continuous_subtype_val.comp continuous_snd), ?_⟩
  intro x hx
  obtain ⟨z,hz,s,hS,he⟩ := hm (subset_tsupport p hx)
  obtain ⟨⟨w,y⟩,hy,rfl⟩ := hT hS
  have e : z.val * (w.val * y.val) = x.val := congrArg Subtype.val he
  have hz' : z.val ∈ A.Z := hz
  refine ⟨z.val * w.val,⟨A.Z.mul_mem hz' w.property,?_⟩,y.val,⟨(w,y),hy,rfl⟩,?_⟩
  · rw [← mul_assoc] at e
    rw [eq_mul_inv_of_mul_eq e]
    exact (H).mul_mem x.property ((H).inv_mem y.property)
  · exact (mul_assoc _ _ _).trans e

theorem kernel_cutoff {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    [A.dz.IsHaarMeasure] {C : Set B} (hc : IsCompact C) :
    ∃ a : B → ℝ, IsAdelicTestFunction F G (fun x => (a x : ℂ)) ∧
      ∀ x ∈ ((A.Z ⊓ H : Subgroup B) : Set B) * C,
        (∫ z : kernel A.Z, a (z.val.val * x) ∂A.dz) = 1 := by
  have hz : IsClosed ((A.Z ⊓ H : Subgroup B) : Set B) :=
    A.closed.inter (isClosed_normOneSubgroup F G)
  have : LocallyCompactSpace (A.Z ⊓ H : Subgroup B) := hz.locallyCompactSpace
  have : SigmaCompactSpace (A.Z ⊓ H : Subgroup B) := hz.sigmaCompactSpace
  have : SecondCountableTopology (A.Z ⊓ H : Subgroup B) :=
    TopologicalSpace.Subtype.secondCountableTopology ((A.Z ⊓ H : Subgroup B) : Set B)
  let e := ambientKernel A
  have : (A.dz.map e).IsHaarMeasure := e.isHaarMeasure_map A.dz
  have : (A.dz.map e).IsMulRightInvariant := isMulRightInvariant_map e A.dz
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts (A.Z ⊓ H : Subgroup B)) := inferInstance
  have : (A.dz.map e).Regular := Measure.regular_of_isMulLeftInvariant K.isCompact
    K.interior_nonempty K.isCompact.measure_lt_top.ne
  obtain ⟨a,ha,-,hm⟩ := adelic_cutoff hd hz (A.dz.map e) hc
  refine ⟨a,ha,fun x hx => ?_⟩
  have hp : MeasurePreserving e A.dz (A.dz.map e) := ⟨e.continuous.measurable,rfl⟩
  exact (hp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => a (z.val * x))).trans (hm x hx)

/-- Smooth extension of the restriction to norm-one points suffices.
Neither compact support of the extension nor its central transformation law
off the norm-one group is required. -/
theorem lift_of_extension {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    [A.dz.IsHaarMeasure] (hD : IsClosed (domain A.Z : Set B)) {p : domain A.Z → ℂ}
    (hc : HasCompactSupportModulo (A.Z.subgroupOf (domain A.Z)) p)
    (he : IsEquivariant (A.Z.subgroupOf (domain A.Z))
      (restrictCharacter (center_le_domain A.Z) A.ζ) p)
    {g : B → ℂ} (hg : IsAdelicSmoothFunction F G g)
    (heq : ∀ x : H, g x.val = p (ofNormOne A.Z x)) :
    ∃ (f : B → ℂ) (hf : IsAdelicTestFunction F G f),
      CentralFibre.project A.Z A.dz A.ζ (raw hf) = p := by
  obtain ⟨C,hC,hp⟩ := representatives A hD hc
  obtain ⟨a,ha,hm⟩ := kernel_cutoff A hd hC
  have hf := cutoff_mul_test ha hg
  have hmul (z : A.Z) (x : domain A.Z) :
      p (ofCentral A.Z z * x) = (A.ζ z : ℂ)⁻¹ * p x :=
    he ⟨ofCentral A.Z z,z.property⟩ x
  have hnorm (x : H) : CentralLift.project A.dz A.onKernel (raw hf) x = p (ofNormOne A.Z x) := by
    have hcancel (z : kernel A.Z) :
        raw hf (z.val * x) * (A.onKernel z : ℂ) =
          (a (z.val.val * x.val) : ℂ) * p (ofNormOne A.Z x) := by
      change (a (z.val.val * x.val) : ℂ) * g (z.val * x).val *
        (A.ζ (inclusion A.Z z) : ℂ) = _
      rw [heq, map_mul]
      change _ * p (ofCentral A.Z (inclusion A.Z z) * ofNormOne A.Z x) * _ = _
      rw [hmul, mul_assoc, mul_right_comm (A.ζ _ : ℂ)⁻¹, inv_mul_cancel₀ (Circle.coe_ne_zero _),
        one_mul]
    unfold CentralLift.project
    simp_rw [hcancel]
    rw [integral_mul_const, integral_complex_ofReal]
    by_cases hx : p (ofNormOne A.Z x) = 0
    · rw [hx, mul_zero]
    rw [hm _ (hp x hx), Complex.ofReal_one, one_mul]
  refine ⟨_,hf,funext fun x => ?_⟩
  let y : H := ⟨_,shift_mem A.Z x⟩
  change (A.ζ (shift A.Z x) : ℂ) * CentralLift.project A.dz A.onKernel (raw hf) y = p x
  rw [hnorm]
  change _ * p (ofCentral A.Z (shift A.Z x) * x) = p x
  rw [hmul, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

end Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
