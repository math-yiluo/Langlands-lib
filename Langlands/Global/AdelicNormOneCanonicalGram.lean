import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Gram pairings on the norm-one model of the canonical quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open AdelicGroupPoints GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Q" => NormOneRationalQuotient F G
local notation "ν" => normOneRationalQuotientHaarMeasure F G
local notation "Γ" => rationalNormOneSubgroup F G

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- A measurable model on the norm-one group that is invariant under the
rational norm-one subgroup descends to a measurable quotient function. -/
theorem measurable_normOneQuotientRepresentative
    {f : normOneSubgroup F G → ℂ} (hf : Measurable f)
    (hInv : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) : Measurable (fun q : Q => f q.out) :=
  Langlands.Global.measurable_comp_out Γ f hf hInv

omit [IsAffineHom G.X.hom] in
/-- Absolute integrability of the self-pairing puts the norm-one quotient
function in `L²`. -/
theorem memLp_two_of_integrable_selfPairing {f : Q → ℂ} (hf : Measurable f)
    (hi : Integrable (fun q => f q * star (f q)) ν) :
    MemLp f 2 ν := by
  have hnorm (q : Q) : ‖f q * star (f q)‖ = ‖f q‖ ^ 2 := by
    simp [pow_two]
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr (hi.norm.congr ?_)
  exact Filter.Eventually.of_forall hnorm

omit [IsAffineHom G.X.hom] in
set_option maxHeartbeats 1200000 in
/-- The norm-one Gram integral is exactly the canonical `L²` inner
product after transport along the quotient homeomorphism. -/
theorem exists_canonicalL2_pairing_of_normOne (hG : IsConnectedReductive G)
    {f g : Q → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∃ (F₀ G₀ : Lp ℂ 2 (canonicalMeasure F G)),
      (∀ᵐ q ∂ν, F₀ (canonicalNormOneQuotientHomeomorph F G hG q) = f q) ∧
      (∀ᵐ q ∂ν, G₀ (canonicalNormOneQuotientHomeomorph F G hG q) = g q) ∧
      inner ℂ F₀ G₀ = ∫ q, star (f q) * g q ∂ν := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let e := (canonicalNormOneQuotientHomeomorph F G hG).toMeasurableEquiv
  have he : MeasurePreserving e ν (canonicalMeasure F G) :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G hG
  let f' := f ∘ e.symm
  let g' := g ∘ e.symm
  let hf' : MemLp f' 2 (canonicalMeasure F G) := hf.comp_measurePreserving (he.symm e)
  let hg' : MemLp g' 2 (canonicalMeasure F G) := hg.comp_measurePreserving (he.symm e)
  have hF := he.quasiMeasurePreserving.ae_eq_comp hf'.coeFn_toLp
  have hG' := he.quasiMeasurePreserving.ae_eq_comp hg'.coeFn_toLp
  simp only [Function.comp_def, f', g', MeasurableEquiv.symm_apply_apply] at hF hG'
  refine ⟨hf'.toLp f', hg'.toLp g', hF, hG', ?_⟩
  rw [MeasureTheory.L2.inner_def, ← he.integral_comp' (fun y =>
    inner ℂ (hf'.toLp f' y) (hg'.toLp g' y))]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG'] with q hq hq'
  change hf'.toLp f' (e q) = f q at hq
  change hg'.toLp g' (e q) = g q at hq'
  rw [hq, hq', RCLike.inner_apply']
  rfl

end Langlands.Global.RestrictionSplitCentre
