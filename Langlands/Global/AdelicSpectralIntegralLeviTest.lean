import Langlands.Global.AdelicLeviConstantTermPairing
import Langlands.Global.EisensteinConstantTerm.Core
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Levi tests of a spectral integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "U" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "A" => AdelicGroupPoints F G
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G U
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G U
local notation "hΓU" => AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U
local notation "dU" => AdelicSubgroupPoints.normalizedHaarMeasure F G U
local notation "DU" => LeftCosetSpace.fundamentalDomain ΓU hΓU
local notation "M" => fam.M J
local notation "M₁" => normOneSubgroup F M
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "hΓM" => isDiscrete_rationalNormOneSubgroup F M
local notation "dM" => (Measure.haar : Measure M₁)
local notation "DM" => LeftCosetSpace.fundamentalDomain ΓM hΓM
local notation "ι" => map F M G (fam.l J ≫ fam.p J)

private local instance : IsClosed (AU : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
attribute [local instance] LeftCosetSpace.secondCountableTopology_subgroup

/-- The actual standard constant term is the integral over the rational
radical fundamental domain for normalized Haar measure. -/
theorem integral_radicalFundamentalDomain_eq (φ : ContinuousRationalFunctions F G) (g : A) :
    ∫ n in DU, evaluate F G φ (n.val * g) ∂dU = fam.constantTerm J (evaluate F G φ) g := by
  let e (n : AU) := evaluate F G φ (n.val * g)
  have hφc : Continuous (evaluate F G φ) := φ.property
  have hem : Measurable e := (hφc.comp
    (continuous_subtype_val.mul_const g)).measurable
  have he (r : AU) (hr : r ∈ ΓU) (n : AU) : e (r * n) = e n := by
    obtain ⟨q, rfl⟩ := hr
    change evaluate F G φ ((rational F G q.val * n.val) * g) = _
    rw [mul_assoc]
    exact φ.val.property q.val (n.val * g)
  change (∫ n in DU, e n ∂dU) = _
  rw [← integral_discreteQuotientMeasure_out ΓU hΓU dU e hem he]
  unfold LeftCosetSpace.discreteQuotientMeasure
  rw [← EisensteinConstantTerm.normalizedRationalQuotientHaarMeasure_eq_quotientMeasure U]
  rfl

/-- Integrate the invariant Levi pairing kernel over a measurable fundamental
domain for the norm-one rational Levi quotient. -/
theorem leviPairing_constantTerm_eq_integral_fundamentalDomain
    (φ : ContinuousRationalFunctions F G) (g : A) (ψ : AdelicGroupPoints F M → ℂ)
    (hψ : Measurable ψ) (hInv : IsLeftInvariantUnder F M (rationalSubgroup F M) ψ) :
    fam.leviPairing J (fam.constantTerm J (evaluate F G φ)) g ψ =
      ∫ m in DM, fam.constantTerm J (evaluate F G φ) (ι m.val * g) *
        starRingEnd ℂ (ψ m.val) ∂dM := by
  let test (m : M₁) := fam.constantTerm J (evaluate F G φ) (ι m.val * g) *
    starRingEnd ℂ (ψ m.val)
  have hSlice : Continuous (fun m : M₁ => ι m.val * g) :=
    ((ι).continuous.comp continuous_subtype_val).mul_const g
  have hmeas : Measurable test :=
    ((fam.continuous_constantTerm J φ).comp hSlice).measurable.mul
      (Complex.continuous_conj.measurable.comp (hψ.comp measurable_subtype_coe))
  have hinv (r : M₁) (hr : r ∈ ΓM) (m : M₁) : test (r * m) = test m := by
    obtain ⟨q, rfl⟩ := hr
    change fam.constantTerm J (evaluate F G φ) (ι (rational F M q * m.val) * g) *
      starRingEnd ℂ (ψ (rational F M q * m.val)) = _
    rw [map_mul, mul_assoc, fam.constantTerm_leviRational_mul J φ, hInv _ ⟨q, rfl⟩]
  exact integral_discreteQuotientMeasure_out ΓM hΓM dM test hmeas hinv

variable {X : Type*} [MeasurableSpace X]

/-- The joint kernel before taking the radical and Levi quotients. The
fundamental domains supply measurable representatives for integration. -/
def constantTermLeviTestKernel (E : X → ContinuousRationalFunctions F G) (b : X → ℂ)
    (g : A) (ψ : AdelicGroupPoints F M → ℂ) (x : M₁ × AU × X) : ℂ :=
  b x.2.2 * evaluate F G (E x.2.2) (x.2.1.val * (ι x.1.val * g)) *
    starRingEnd ℂ (ψ x.1.val)

/-- Taking the standard constant term and its Levi test commutes with the
spectral integral under joint integrability on the two fundamental domains. -/
theorem leviPairing_constantTerm_spectralIntegral (dτ : Measure X)
    [SFinite dτ] [SFinite ((dU).restrict DU)] [SFinite ((dM).restrict DM)]
    (E : X → ContinuousRationalFunctions F G) (φ : ContinuousRationalFunctions F G)
    (b : X → ℂ) (g : A) (ψ : AdelicGroupPoints F M → ℂ)
    (hψ : Measurable ψ) (hInv : IsLeftInvariantUnder F M (rationalSubgroup F M) ψ)
    (hφ : ∀ y, evaluate F G φ y = ∫ t, b t * evaluate F G (E t) y ∂dτ)
    (h : Integrable (fam.constantTermLeviTestKernel J E b g ψ)
      (((dM).restrict DM).prod (((dU).restrict DU).prod dτ))) :
    fam.leviPairing J (fam.constantTerm J (evaluate F G φ)) g ψ =
      ∫ t, b t * fam.leviPairing J (fam.constantTerm J (evaluate F G (E t))) g ψ ∂dτ := by
  let f := fam.constantTermLeviTestKernel J E b g ψ
  let νM := (dM).restrict DM
  let νU := (dU).restrict DU
  let a := (MeasurableEquiv.prodAssoc : (M₁ × AU) × X ≃ᵐ M₁ × AU × X)
  have ha : MeasurePreserving a ((νM.prod νU).prod dτ) (νM.prod (νU.prod dτ)) :=
    measurePreserving_prodAssoc νM νU dτ
  have hfa : Integrable (f ∘ a) ((νM.prod νU).prod dτ) := ha.integrable_comp_of_integrable h
  calc
    _ = ∫ m, ∫ u, ∫ t, f (m, u, t) ∂dτ ∂νU ∂νM := by
      rw [fam.leviPairing_constantTerm_eq_integral_fundamentalDomain J φ g ψ hψ hInv]
      apply integral_congr_ae (Eventually.of_forall fun m => ?_)
      rw [← fam.integral_radicalFundamentalDomain_eq J φ (ι m.val * g), ← integral_mul_const]
      apply integral_congr_ae (Eventually.of_forall fun u => ?_)
      rw [hφ, ← integral_mul_const]
      rfl
    _ = ∫ z, f z ∂νM.prod (νU.prod dτ) := by
      rw [integral_prod f h]
      apply integral_congr_ae
      filter_upwards [h.prod_right_ae] with m hm
      exact (integral_prod _ hm).symm
    _ = ∫ z, f (a z) ∂(νM.prod νU).prod dτ := (ha.integral_comp a.measurableEmbedding f).symm
    _ = ∫ t, ∫ z, f (z.1, z.2, t) ∂νM.prod νU ∂dτ :=
      integral_prod_symm (f ∘ a) hfa
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hfa.prod_left_ae] with t ht
      change Integrable (fun z : M₁ × AU => f (z.1, z.2, t)) (νM.prod νU) at ht
      rw [integral_prod _ ht, fam.leviPairing_constantTerm_eq_integral_fundamentalDomain J
        (E t) g ψ hψ hInv, ← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun m => ?_)
      simp only [f, constantTermLeviTestKernel, integral_mul_const, integral_const_mul]
      rw [fam.integral_radicalFundamentalDomain_eq J (E t) (ι m.val * g)]
      ring

end Langlands.Global.StandardParabolicFamily
