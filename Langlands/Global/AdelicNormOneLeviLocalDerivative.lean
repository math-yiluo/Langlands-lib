import Langlands.Global.AdelicLocalL2DerivativeBoundOfSmoothFinite
import Langlands.Global.AdelicRadicalInvariantLeviMass
import Langlands.Global.AdelicSplitEquivariantNormOneLeviMass
import Langlands.Global.AdelicNormOneLeviSquareDensity
import Langlands.Global.AdelicSquareIntegrableHeightExpansion

/-! # Local norm-one Levi square bounds for derivatives of inducing forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open InfiniteAdelicGroupPoints (smoothModel)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "M₁" => normOneSubgroup F M
local notation "ι" => map F M G (fam.l J ≫ fam.p J)

variable {K : Subgroup (AdelicGroupPoints F G)}
variable (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

set_option maxHeartbeats 1200000 in
/-- On a compact family of right factors, the squared derivative evaluation at a
norm-one Levi point is bounded by a constant times the inducing square density
integrated over a fixed compact right translate of that point. -/
def NormOneLeviLocalDerivativeStatement : Prop :=
    IsMaximalCompactSubgroup F G K →
    ∀ φ : A → ℂ, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) φ →
    ∀ D : List (smoothModel F d), ∀ Ω : Set A, IsCompact Ω →
    ∃ (E : Set M₁) (C : ℝ≥0), IsCompact E ∧ ∀ m : M₁, ∀ g ∈ Ω,
      ‖adelicIteratedDirectionalValue hsmooth D φ ((map F M G (fam.l J ≫ fam.p J)) m.val * g)‖ₑ ^ 2 ≤
        (C : ℝ≥0∞) * (∫⁻ e in E, fam.normOneLeviSquareDensity J hK.isCompact φ (m * e)
          ∂(Measure.haar : Measure M₁))

set_option maxHeartbeats 1200000 in
/-- Combine the local derivative estimate with Iwasawa mass control and the
split-equivariant removal of the split-center variable. -/
theorem normOneLeviLocalDerivative :
    NormOneLeviLocalDerivativeStatement fam J hK rho hsmooth hcalc := by
  intro hKmax φ hφ D Ω hΩ
  obtain ⟨S, c₀, hS, hD⟩ := adelicLocalL2DerivativeBoundOfSmoothFinite F G fam.connectedReductive
    K hsmooth hcalc hKmax φ hφ.1.2.1 hφ.1.2.2.1 hφ.1.2.2.2.1 D
  let hKJ := fam.isIwasawaCompact_of_bot hK J
  let μLev := (Measure.haar : Measure (AdelicGroupPoints F M))
  let μ₁ := (Measure.haar : Measure M₁)
  let κ := compactHaarProbability F G K hK.isCompact
  have hcont : Continuous φ := hφ.1.2.1.1
  have hRad (u : AdelicGroupPoints F (fam.U J)) (x : A) :
      φ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * x) = φ x :=
    hφ.1.1 _ (Subgroup.mem_sup_left ⟨u, rfl⟩) x
  obtain ⟨E, c₁, hE, hB⟩ := fam.exists_lintegral_le_leviMass J K hKJ hS hΩ
  obtain ⟨E₁, c₂, hE₁, hB₁⟩ := fam.exists_leviMass_le_normOneMass J hE
  refine ⟨E₁, c₀ * c₁ * c₂, hE₁, fun m g hg => ?_⟩
  let q (k : K) (e : M₁) := ‖φ (ι (m * e).val * k.val)‖ₑ ^ 2
  have hq : Measurable (Function.uncurry q) := by
    unfold q Function.uncurry
    have h : Continuous (fun z : K × M₁ => φ (ι (m * z.2).val * z.1.val)) :=
      hcont.comp (((ι).continuous.comp
        (continuous_subtype_val.comp (continuous_const.mul continuous_snd))).mul
        (continuous_subtype_val.comp continuous_fst))
    exact h.measurable.enorm.pow_const 2
  have hqInt : Measurable (fun k : K => ∫⁻ e in E₁, q k e ∂μ₁) := hq.lintegral_prod_right'
  have hSwap : ∫⁻ k, ∫⁻ e in E₁, q k e ∂μ₁ ∂κ =
      ∫⁻ e in E₁, fam.normOneLeviSquareDensity J hK.isCompact φ (m * e) ∂μ₁ :=
    lintegral_lintegral_swap hq.aemeasurable
  calc
    ‖adelicIteratedDirectionalValue hsmooth D φ (ι m.val * g)‖ₑ ^ 2 ≤
        (c₀ : ℝ≥0∞) * ∫⁻ s in S, ‖φ (ι m.val * g * s)‖ₑ ^ 2 ∂(Measure.haar : Measure A) := hD _
    _ ≤ (c₀ : ℝ≥0∞) * ((c₁ : ℝ≥0∞) * ∫⁻ k : K, ∫⁻ e in E,
          ((fam.leviModulus J e : ℝ≥0∞))⁻¹ * ‖φ (ι (m.val * e) * k.val)‖ₑ ^ 2 ∂μLev ∂κ) :=
      mul_le_mul_right (hB φ hcont hRad m.val m.property g hg) _
    _ ≤ (c₀ : ℝ≥0∞) * ((c₁ : ℝ≥0∞) * ∫⁻ k : K, (c₂ : ℝ≥0∞) * ∫⁻ e in E₁, q k e ∂μ₁ ∂κ) := by
      refine mul_le_mul_right (mul_le_mul_right (lintegral_mono fun k => ?_) _) _
      exact hB₁ φ hcont hφ.2.1 m.val m.property k.val
    _ = ((c₀ * c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * ∫⁻ e in E₁,
          fam.normOneLeviSquareDensity J hK.isCompact φ (m * e) ∂μ₁ := by
      rw [lintegral_const_mul _ hqInt, hSwap, ENNReal.coe_mul, ENNReal.coe_mul]
      simp only [mul_assoc]

end Langlands.Global.StandardParabolicFamily
