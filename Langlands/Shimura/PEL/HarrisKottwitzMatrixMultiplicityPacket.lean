import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityRepresentation

/-! # Restriction of matrix packet members to the distinguished multiplicity action -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean MeasureTheory MeasureTheory.Measure
open scoped Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "J" => harrisMatrixCompactComplement n d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "L₁" => HarrisUnitaryLieAlgebra n Unit
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "incL" => harrisFactorLieInclusion n d
local notation "prL" => harrisFactorLieProjection n d

/-- Inclusion of the distinguished factor's center into the full matrix center. -/
def harrisMatrixDistinguishedCenterInclusion : Subgroup.center U₁ →* Subgroup.center U :=
  ((inc).comp (Subgroup.center U₁).subtype).codRestrict (Subgroup.center U) fun z => by
    apply Subgroup.mem_center_iff.mpr
    intro g
    let e := harrisMatrixUnitaryProductEquiv n d
    let p := e.symm g
    have hg : g = inc p.1 * p.2.val := (e.apply_symm_apply g).symm
    change g * inc z.val = inc z.val * g
    calc
      g * inc z.val = inc p.1 * (p.2.val * inc z.val) := by rw [hg, mul_assoc]
      _ = inc p.1 * (inc z.val * p.2.val) := by
        rw [harrisMatrixCompactComplement_commute n d z.val p.2]
      _ = inc (p.1 * z.val) * p.2.val := by rw [map_mul, mul_assoc]
      _ = inc (z.val * p.1) * p.2.val := by rw [Subgroup.mem_center_iff.mp z.property p.1]
      _ = inc z.val * g := by rw [hg, map_mul, mul_assoc]

private theorem complement_lie (X : L) (Y : L₁) : ⁅X - incL (prL X), incL Y⁆ = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  change (X.matrices i - (incL (prL X)).matrices i) * (incL Y).matrices i -
    (incL Y).matrices i * (X.matrices i - (incL (prL X)).matrices i) = 0
  rw [harrisFactorLieInclusion_matrices, harrisFactorLieInclusion_matrices]
  by_cases hi : i = d
  · subst i
    simp
  · simp [Pi.single_eq_of_ne hi]

private theorem lift_comp_harrisFactorLieInclusion
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    UniversalEnvelopingAlgebra.lift ℂ (ξ.comp incL) =
      (UniversalEnvelopingAlgebra.lift ℂ ξ).comp (LieEnvelopingEquiv.map incL) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]

theorem hasCommonInfinitesimalCharacter_harrisMatrixFactor
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ξ' : L →ₗ⁅ℂ⁆ Module.End ℂ V'}
    (hξ : HasCommonInfinitesimalCharacter ξ ξ') :
    HasCommonInfinitesimalCharacter (ξ.comp incL) (ξ'.comp incL) := by
  intro z
  simpa only [lift_comp_harrisFactorLieInclusion, AlgHom.comp_apply,
    LieEnvelopingEquiv.centerMapOfComplement_val] using
    hξ (LieEnvelopingEquiv.centerMapOfComplement incL prL (complement_lie n d) z)

variable (R : HarrisMatrixRealRepresentation.{u,h} n I d) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
  (hτ : Continuous τ) (hτunitary : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ)
  (hτirreducible :
    ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
  (hM : Nontrivial (multiplicitySpace R.action (harrisMatrixCompactComplement n d) τ))
  {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]

local notation "M" => multiplicitySpace R.action J τ
local notation "α" => multiplicityAction R.action J τ inc (harrisMatrixCompactComplement_commute n d)
local notation "μlie" => harrisMatrixMultiplicityLie n d R τ

/-- A full signature matrix packet member gives a distinguished packet member
on its nonzero multiplicity space, with the restricted character tests. -/
def HarrisMatrixMultiplicityPacketStatement [Finite I] : Prop :=
  ∀ (ω : Measure U) (μ : Measure U₁) (ν : Measure J)
    (η : Subgroup.center U →* ℂˣ) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V₀),
    ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
    ∀ hR : IsHarrisMatrixPacketMember n I d ω η ξ R,
      IsHarrisMatrixPacketMember n Unit () μ (η.comp (harrisMatrixDistinguishedCenterInclusion n d))
        (ξ.comp incL)
        (harrisMatrixMultiplicityRepresentation n d R τ hτ hR.1.1 hτunitary hτirreducible hM)

theorem harrisMatrixMultiplicityPacket_statement [Finite I] :
    HarrisMatrixMultiplicityPacketStatement n d R τ hτ hτunitary hτirreducible hM (V₀ := V₀) := by
  intro ω μ ν η ξ hω hμ hν hR
  refine ⟨(harrisMatrixMultiplicityRepresentation_statement n d R τ hτ hR.1.1
      hτunitary hτirreducible hM ω μ ν hω hμ hν).mp hR.1, ?_, ?_⟩
  · intro z x
    change ↥M at x
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (α z.val x).val i = (η (harrisMatrixDistinguishedCenterInclusion n d z) : ℂ) • x.val i
    rw [multiplicityAction_apply]
    exact hR.2.1 (harrisMatrixDistinguishedCenterInclusion n d z) (x.val i)
  · intro z
    obtain ⟨c, hc, hcR⟩ := hasCommonInfinitesimalCharacter_harrisMatrixFactor n d hR.2.2 z
    refine ⟨c, hc, LinearMap.ext ?_⟩
    intro x
    change ↥(FiniteVectors.subrepresentation (harrisMatrixCompactAction n Unit () α)).toSubmodule at x
    apply ext_finiteCoord (harrisMatrixUnitaryProduct_factors n d)
    intro i
    let f := finiteCoord (π := R.action) (τ := τ)
      (hcomm := harrisMatrixCompactComplement_commute n d) (harrisMatrixUnitaryProduct_factors n d) i
    have hi := lift_intertwines (μlie) (R.lie.comp incL) f (fun _ _ => rfl) z.val x
    have hs := LinearMap.congr_fun hcR (f x)
    exact hi.trans (hs.trans (f.map_smul c x).symm)

end Langlands.Shimura.KottwitzReal
