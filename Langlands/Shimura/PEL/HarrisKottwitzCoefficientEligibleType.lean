import Langlands.Shimura.PEL.HarrisKottwitzMatrixEligibleType
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet
import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof
import Langlands.Shimura.Coefficients.AlgebraicTopology
import Langlands.Shimura.PEL.HarrisCoefficientCentralAction
import Langlands.Representation.Archimedean.EnvelopingLinearDual

/-!
# The dual coefficient representation gives an eligible compact-complement type

The contragredient of the coefficient representation `ξ = ℂ ⊗_L W` of the real similitude group
is transported to the signature unitary group `U` through the norm-one matrix chart
(`harrisCoefficientDualMatrixRepresentation`). For an irreducible coefficient representation
with central character `χ`, this representation satisfies the hypotheses of
`HarrisMatrixEligibleTypeExistenceStatement` with differential the negative-transpose action of
the coefficient Lie algebra through `normOneLieInclusion` and central character `χₘ(χ⁻¹)`, so it
yields an eligible compact-complement type (`harrisCoefficientEligibleType`).
-/

noncomputable section

open NumberField Algebra
open Langlands.Archimedean
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "chart" => harrisNormOneMatrixChart D C

/-- The real element of the chart preimage of a point of the signature unitary group. -/
theorem realElement_harrisNormOneMatrixChart_symm (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (g : U) :
    (((chart hr).symm g : G₁) : G).realElement =
      (D.realMatrixEquiv C).symm (harrisUnitaryMatrix g) := by
  apply (D.realMatrixEquiv C).injective
  rw [AlgEquiv.apply_symm_apply]
  have h := congrArg (fun y : HarrisRealGroup n I d => ((y.val.1 : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
    I → Matrix (Fin n) (Fin n) ℂ)) (harrisNormOneGroupChart_inclusion D C hr ((chart hr).symm g))
  have hg : harrisNormOneGroupChart D C hr ((chart hr).symm g) = g := (chart hr).apply_symm_apply g
  rw [hg] at h
  exact h.symm

/-- A tangent curve of the signature unitary group has, through the norm-one chart, a real
tangent vector `X'` of the similitude Lie algebra with zero multiplier differential; the
complexified tangent is `1 ⊗ X'`, and every real-linear image of the real element of the
chart curve has derivative the image of `X'`. -/
theorem unitaryTangent_harrisNormOneMatrixChart (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I} (hγ : IsHarrisUnitaryTangent γ X) :
    ∃ X' : D.realLieAlgebra,
      normOneLieInclusion D C X = (1 : ℂ) ⊗ₜ[ℝ] X' ∧ AlgebraInvolution.lieScalar X'.2 = 0 ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : B →ₗ[ℝ] V),
        HasDerivAt (fun t => f (((chart hr).symm (γ t) : G₁) : G).realElement) (f X') 0 := by
  let : Fintype I := Fintype.ofFinite I
  have hx : harrisUnitaryLieInclusion n I X ∈ harrisRealForm n I d := by
    change (0 : ℂ).im = 0 ∧ X.matrices + harrisArchimedeanInvolution n I d X.matrices =
      algebraMap ℝ (I → Matrix (Fin n) (Fin n) ℂ) (0 : ℂ).re
    refine ⟨rfl, ?_⟩
    rw [mem_harrisUnitaryLieModel_iff.mp hγ.mem_lieModel, add_neg_cancel, Complex.zero_re,
      map_zero]
  rw [← D.complexLieChartEquiv_image_realForm C] at hx
  obtain ⟨_, ⟨X', rfl⟩, hX⟩ := hx
  refine ⟨X', ?_, ?_, ?_⟩
  · change (D.complexLieChartEquiv C).symm (harrisUnitaryLieInclusion n I X) = _
    exact (D.complexLieChartEquiv C).symm_apply_eq.mpr hX.symm
  · have hf := congrArg HarrisLieAlgebra.factor hX
    rw [D.complexLieChartEquiv_tmul, one_smul] at hf
    exact Complex.ofReal_injective (show
      ((AlgebraInvolution.lieScalar X'.2 : ℝ) : ℂ) = (0 : ℝ) from hf)
  · intro V _ _ f
    have h : HasDerivAt (fun t => harrisUnitaryMatrix (γ t))
        (harrisUnitaryLieInclusion n I X).matrices 0 := hγ.hasDerivAt_matrix
    rw [← hX, D.complexLieChartEquiv_tmul, one_smul] at h
    let f' := (f.comp (D.realMatrixEquiv C).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
    have hf := f'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    change HasDerivAt (fun t => f ((D.realMatrixEquiv C).symm (harrisUnitaryMatrix (γ t))))
      (f ((D.realMatrixEquiv C).symm (D.realMatrixEquiv C X'))) 0 at hf
    rw [AlgEquiv.symm_apply_apply] at hf
    simp only [realElement_harrisNormOneMatrixChart_symm]
    exact hf

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Along a tangent curve `γ` of the signature unitary group with tangent `X`, the matrix
coefficients of the coefficient representation at the inverse chart points have derivative
`-φ(dρ(X) w)` at `0`, where `X` acts through the norm-one Lie inclusion. -/
theorem hasDerivAt_coefficientRepresentation_harrisNormOneMatrixChart_inv
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    {γ : ℝ → U} {X : HarrisUnitaryLieAlgebra n I} (hγ : IsHarrisUnitaryTangent γ X)
    (φ : ℂ ⊗[L] W →ₗ[ℂ] ℂ) (w : ℂ ⊗[L] W) :
    HasDerivAt
      (fun t => φ (D.coefficientRepresentation ρ ((((chart hr).symm (γ t) : G₁) : G)⁻¹) w))
      (-φ (D.coefficientLie ρ (normOneLieInclusion D C X) w)) 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  let g (t : ℝ) : G := (((chart hr).symm (γ t) : G₁) : G)
  let τ := (σ).baseChange ℝ
  obtain ⟨X', hX, hXν, hd⟩ := unitaryTangent_harrisNormOneMatrixChart D C hr hγ
  have hν (t : ℝ) :
      AlgebraInvolution.Points.multiplier σ ℝ (((chart hr).symm (γ t) : G₁) : G) = 1 := by
    have hk : (((chart hr).symm (γ t) : G₁) : G) ∈ ((σ).baseChange ℝ).multiplier.ker := by
      rw [← D.normOne_eq_multiplierKer C hr]
      exact ((chart hr).symm (γ t)).property
    exact MonoidHom.mem_ker.mp hk
  have hinv (t : ℝ) : ((g t)⁻¹).realElement = τ (g t).realElement := by
    have he := AlgebraInvolution.apply_of_mem_similitudes (g t)
    change τ (g t).realElement =
      (AlgebraInvolution.Points.multiplier σ ℝ (((chart hr).symm (γ t) : G₁) : G) : ℝ) •
        ((g t)⁻¹).realElement at he
    rw [hν, Units.val_one, one_smul] at he
    exact he.symm
  have hneg : τ (X' : B) = -(X' : B) := by
    have h := AlgebraInvolution.add_apply_eq_lieScalar X'.2
    rw [hXν, map_zero, add_eq_zero_iff_eq_neg] at h
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  have hXν' : AlgebraInvolution.lieScalar (-X').2 = 0 := by
    change τ.lieMultiplier D.injective_algebraMap_real (-X') = 0
    rw [map_neg]
    change -AlgebraInvolution.lieScalar X'.2 = 0
    rw [hXν, neg_zero]
  have h₀ : (g 0)⁻¹ = 1 := by
    change ((((chart hr).symm (γ 0) : G₁) : G))⁻¹ = 1
    rw [hγ.1, map_one]
    exact inv_one
  have htarget : -φ (D.coefficientLie ρ (normOneLieInclusion D C X) w) =
      φ (D.coefficientLie ρ ((1 : ℂ) ⊗ₜ[ℝ] (-X')) w) := by
    rw [hX, TensorProduct.tmul_neg, map_neg (D.coefficientLie ρ), LinearMap.neg_apply,
      map_neg φ]
  rw [htarget]
  apply D.hasDerivAt_pair_coefficientRepresentation ρ (Module.finBasis L (L ⊗[ℚ] A))
  apply D.coefficientCoordinateJet_of_hasDerivAt _ (-X') h₀
  · intro f
    convert hd ℂ (f.comp τ.linear) using 1
    · funext t
      change f ((g t)⁻¹).realElement = f (τ (g t).realElement)
      rw [hinv]
    · change f (-(X' : B)) = f (τ (X' : B))
      rw [hneg]
  · intro f
    have h := hd ℂ f
    have e : f (X' : B) = -f ((-X' : D.realLieAlgebra) : B) := by
      change f (X' : B) = -f (-(X' : B))
      rw [map_neg, neg_neg]
    rw [e] at h
    simpa only [inv_inv] using h
  · simp only [map_inv, hν, inv_one, Units.val_one, hXν', Complex.ofReal_one,
      Complex.ofReal_zero]
    exact hasDerivAt_const _ _

omit [IsScalarTower E F A] in
/-- The complexified algebraic coefficients of an irreducible coefficient representation are
nonzero. -/
theorem nontrivial_coefficient_of_isIrreducibleCoefficient
    (hirr : IsIrreducibleCoefficient D ρ) : Nontrivial (ℂ ⊗[L] W) := by
  let r : Representation ℂ (((σ).baseChange L).Points ℂ) (ℂ ⊗[L] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  have hs : IsSimpleOrder (Subrepresentation r) := hirr
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply (bot_ne_top : (⊥ : Subrepresentation r) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  exact Subsingleton.elim _ _

omit [IsScalarTower E F A] in
/-- The algebraic dual of the complexified coefficients of an irreducible coefficient
representation is nonzero. -/
theorem nontrivial_coefficientDual_of_isIrreducibleCoefficient
    (hirr : IsIrreducibleCoefficient D ρ) : Nontrivial (Module.Dual ℂ (ℂ ⊗[L] W)) := by
  have := nontrivial_coefficient_of_isIrreducibleCoefficient D ρ hirr
  infer_instance

omit [IsScalarTower E F A] in
/-- The matrix coefficients `g ↦ f(ξ(g) w)` of the coefficient representation are continuous on
the real points. -/
theorem continuous_coefficientRepresentation_apply [FiniteDimensional L W]
    (w : ℂ ⊗[L] W) (f : Module.Dual ℂ (ℂ ⊗[L] W)) :
    Continuous fun g : G => f (D.coefficientRepresentation ρ g w) := by
  let _ : Module.Finite ℚ A := D.finite_rat
  let V := ℂ ⊗[L] W
  let _ : TopologicalSpace V := moduleTopology ℂ V
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hchange : Continuous (AlgebraInvolution.pointsMap σ j) :=
    AlgebraInvolution.continuous_pointsMap σ j Complex.continuous_ofReal
  have htower : Continuous (AlgebraInvolution.towerPoints σ L ℂ) :=
    AlgebraInvolution.continuous_towerPoints σ L ℂ
  exact (IsModuleTopology.continuous_of_linearMap f).comp
    ((ρ.continuous_act w).comp (htower.comp hchange))

/-- The contragredient of the coefficient representation, transported to the signature unitary
group through the norm-one chart: `g` sends a linear form `f` to `f ∘ ξ(chart⁻¹(g)⁻¹)`. -/
def harrisCoefficientDualMatrixRepresentation (hr : 3 ≤ n ∨ ∃ i, i ≠ d) :
    U →* Module.End ℂ (Module.Dual ℂ (ℂ ⊗[L] W)) :=
  (Representation.dual (D.coefficientRepresentation ρ)).comp
    ((normOne σ).subtype.comp (chart hr).symm.toMonoidHom)

theorem harrisCoefficientDualMatrixRepresentation_apply (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (g : U)
    (f : Module.Dual ℂ (ℂ ⊗[L] W)) (w : ℂ ⊗[L] W) :
    harrisCoefficientDualMatrixRepresentation D C ρ hr g f w =
      f (D.coefficientRepresentation ρ ((((chart hr).symm g : G₁) : G)⁻¹) w) := rfl

local notation "coeff" => (coefficientDualLie D ρ).comp (normOneLieInclusion D C)
local notation "χₘ" => harrisNormOneMatrixCentralCharacter D C
local notation "πc" => harrisCoefficientDualMatrixRepresentation D C ρ

/-- A linear form on the dual of a finite-dimensional space is evaluation at a vector. -/
private theorem dual_dual_apply {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ℓ : Module.Dual ℂ (Module.Dual ℂ V)) (f : Module.Dual ℂ V) :
    ℓ f = f ((Module.evalEquiv ℂ V).symm ℓ) := by
  conv_lhs => rw [← (Module.evalEquiv ℂ V).apply_symm_apply ℓ]
  rfl

/-- The matrix coefficients of the transported dual coefficient representation are
continuous. -/
theorem continuous_harrisCoefficientDualMatrixRepresentation [FiniteDimensional L W]
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (v : Module.Dual ℂ (ℂ ⊗[L] W))
    (ℓ : Module.Dual ℂ (Module.Dual ℂ (ℂ ⊗[L] W))) :
    Continuous fun g : U => ℓ (πc hr g v) := by
  have hinv : (fun g : U => (((chart hr).symm g : G₁) : G)⁻¹) =
      fun g => (((chart hr).symm g⁻¹ : G₁) : G) := by
    funext g
    exact congrArg Subtype.val (map_inv (chart hr).symm g).symm
  have hc : Continuous fun g : U => (((chart hr).symm g : G₁) : G)⁻¹ := by
    rw [hinv]
    exact (continuous_subtype_val.comp (chart hr).symm.continuous).comp continuous_inv
  simp only [dual_dual_apply ℓ, harrisCoefficientDualMatrixRepresentation_apply]
  exact (continuous_coefficientRepresentation_apply D ρ _ v).comp hc

/-- Along tangent curves, the transported dual coefficient representation differentiates to the
negative-transpose action of the coefficient Lie algebra through the norm-one inclusion. -/
theorem hasDerivAt_harrisCoefficientDualMatrixRepresentation [FiniteDimensional L W]
    (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (γ : ℝ → U) (X : HarrisUnitaryLieAlgebra n I)
    (hγ : IsHarrisUnitaryTangent γ X) (v : Module.Dual ℂ (ℂ ⊗[L] W))
    (ℓ : Module.Dual ℂ (Module.Dual ℂ (ℂ ⊗[L] W))) :
    HasDerivAt (fun t => ℓ (πc hr (γ t) v)) (ℓ (coeff X v)) 0 := by
  simp only [dual_dual_apply ℓ]
  exact hasDerivAt_coefficientRepresentation_harrisNormOneMatrixChart_inv D C ρ hr hγ v _

/-- A central character of the coefficient representation gives the central character
`χₘ(χ⁻¹)` of the transported dual coefficient representation. -/
theorem harrisCoefficientDualMatrixRepresentation_center (hr : 3 ≤ n ∨ ∃ i, i ≠ d)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (z : Subgroup.center U) :
    πc hr z = ((χₘ hr χ⁻¹ z : ℂˣ) : ℂ) • 1 := by
  let z' : Subgroup.center G := (Subgroup.inclusion
    (show (Subgroup.center G ⊓ normOne σ : Subgroup G) ≤ Subgroup.center G from inf_le_left)
      (harrisNormOneMatrixCenterEquiv D C hr z))⁻¹
  have hz : χ z' = χₘ hr χ⁻¹ z := by
    rw [map_inv]
    rfl
  refine LinearMap.ext fun f => LinearMap.ext fun w => ?_
  change f (D.coefficientRepresentation ρ (z' : G) w) = ((χₘ hr χ⁻¹ z : ℂˣ) : ℂ) • f w
  rw [hχ z' w, map_smul, hz]

/-- For an irreducible coefficient representation, the centre of the enveloping algebra of the
norm-one Lie algebra acts by scalars through the dual coefficient action. -/
theorem hasCommonInfinitesimalCharacter_coefficientDual_normOne [FiniteDimensional L W]
    (hirr : IsIrreducibleCoefficient D ρ) :
    HasCommonInfinitesimalCharacter coeff coeff := by
  have hfull : HasCommonInfinitesimalCharacter (coefficientDualLie D ρ)
      (coefficientDualLie D ρ) := by
    intro z
    obtain ⟨c, hc⟩ := CentralSimpleUnitaryData.coefficientLie_central_scalar D C ρ hirr
      (envelopingTranspose_mem_center z.2)
    have h := lift_linearDualLie_eq_smul_one (D.coefficientLie ρ) z.val hc
    exact ⟨c, h, h⟩
  exact ((harrisNormOneInfinitesimalCharacter D C _ _).mp hfull).2

/-- For an irreducible coefficient representation, at every place `i` the centre of the
enveloping algebra of the `i`-th matrix factor acts by a scalar through the dual coefficient
action. -/
theorem exists_lift_coefficientDual_harrisMatrixPlace_eq_smul [FiniteDimensional L W]
    (hirr : IsIrreducibleCoefficient D ρ) (i : I)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ ((coeff).comp (harrisMatrixPlaceLie n I i)) z =
      c • 1 :=
  (hasCommonInfinitesimalCharacter_harrisMatrixPlace n I
    (hasCommonInfinitesimalCharacter_coefficientDual_normOne D C ρ hirr) i z).imp
    fun _ h => h.1

/-- **The dual coefficient gives an eligible type.** For an irreducible coefficient
representation with central character `χ`, there is an eligible compact-complement type for the
signature unitary group with central character `χₘ(χ⁻¹)` and infinitesimal data the dual
coefficient action through the norm-one inclusion. -/
def HarrisCoefficientEligibleTypeStatement [FiniteDimensional L W] : Prop :=
  ∀ (hr : 3 ≤ n ∨ ∃ i, i ≠ d) (χ : Subgroup.center G →* ℂˣ),
    IsIrreducibleCoefficient D ρ → HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    ∃ (m : ℕ) (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
      (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ),
      IsHarrisMatrixEligibleType n d (χₘ hr χ⁻¹) coeff τ dτ

theorem harrisCoefficientEligibleType [FiniteDimensional L W] :
    HarrisCoefficientEligibleTypeStatement D C ρ := by
  intro hr χ hirr hχ
  exact harrisMatrixEligibleTypeExistence_statement n d (πc hr) coeff (χₘ hr χ⁻¹)
    (nontrivial_coefficientDual_of_isIrreducibleCoefficient D ρ hirr)
    (continuous_harrisCoefficientDualMatrixRepresentation D C ρ hr)
    (hasDerivAt_harrisCoefficientDualMatrixRepresentation D C ρ hr)
    (harrisCoefficientDualMatrixRepresentation_center D C ρ hr hχ)
    (fun i _ z => exists_lift_coefficientDual_harrisMatrixPlace_eq_smul D C ρ hirr i z)

end Langlands.Shimura.KottwitzReal
