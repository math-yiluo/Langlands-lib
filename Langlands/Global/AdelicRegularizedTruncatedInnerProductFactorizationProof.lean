import Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationStatement
import Langlands.Global.AdelicTwistedPairingLeviFactorization
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic
import Langlands.Analysis.Meromorphic.ContinuationFactor
import Langlands.Analysis.Meromorphic.AffineDenominators

/-! # Factorization of the regularized integral `I_Q` through the Levi integral: proof

The module proves `RegularizedTruncatedInnerProductFactorizationStatement` (Lapid 2011, §7,
p.324): let `φ`, `ψ ∈ 𝒜_Q` be forms on which the split centre of `M_Q(𝔸)` acts by `a ↦ a^x`,
`a ↦ a^{x'}`, put `Λ = x + x̄' − 2ρ_Q` and `ex(H) = ⟨Λ + ω₀, H_Q⟩`, and suppose
`ex(α^∨) ≠ 0` for every `α ∈ Δ_0 ∖ Δ_0^Q`. Then a value `v` at `ω₀` of the meromorphic
continuation of the weighted full-Levi integral `leviTwistedTruncatedInnerProduct` gives the
value `(−1)^{|Δ_0 ∖ Δ_0^Q|} vol(𝔞_Q^G / L_Q) e^{ex(T − T_G)} ∏_α ex(α^∨)⁻¹ · v` of the
continuation of `I_Q(φ, ψ, τ̂_Q, T, ω)`, for every truncation parameter `T ∈ 𝔞_0`.
Here the Haar measure `μ₁` on `G(𝔸)¹` is compatible with the splitting `G(𝔸) = G(𝔸)¹ × 𝔞_G`,
the Haar measure on `M_Q(𝔸)` is Iwasawa-compatible with `K`, and the split-direction weight `β`
is continuous, compactly supported and of integral one. With these measures, the matching
central characters cancel the split-direction powers and this normalization recovers
Lapid's compact average of the norm-one Levi integral.

For `ω` in the region of convergence of the Levi integral with `Re ex_ω(α^∨) < 0` for all
`α ∈ Δ_0 ∖ Δ_0^Q`, every term of `I_Q` converges and is `coneFactor(ω)` times the corresponding
term of the Levi integral (`integrable_and_integral_twistedPairingIntegrand_term`, from
`Langlands.Global.AdelicTwistedPairingLeviFactorization`). The Levi integral only depends on the
restriction of `ω` to the kernel of the projection to `𝔞_Q`
(`leviTwistedPairingIntegrand_add_of_comp_levelProjection`), and a translation of `ω` by a
linear form on `𝔞_Q` moves it into the half space `Re ex_ω(α^∨) < 0`
(`exists_shift_coneExponent_re_neg`). The factor `coneFactor` is meromorphic in linear
coordinates, so `HasContinuationValue.mul_factor_of_shift` gives the statement. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct Classical CompactlySupported

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Analysis.Meromorphic

section Coordinates

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- For finitely many affine functions `ω ↦ c_j + L_j(ω)`, the set of the points at which they
all have negative real part is open in linear coordinates. -/
theorem isOpen_preimage_setOf_forall_re_affine_neg {κ : Type*} [Finite κ]
    (L : κ → X →ₗ[ℂ] ℂ) (c : κ → ℂ) {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] X) :
    IsOpen (e ⁻¹' {ω : X | ∀ j, (c j + L j ω).re < 0}) := by
  have h : e ⁻¹' {ω : X | ∀ j, (c j + L j ω).re < 0} =
      ⋂ j, {s : Fin n → ℂ | (c j + ((L j).comp e.toLinearMap) s).re < 0} := by
    ext s
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (Complex.continuous_re.comp
    (continuous_const.add (LinearMap.continuous_of_finiteDimensional _))) continuous_const

/-- A constant times the exponential of an affine function divided by a finite product of
affine functions, none identically zero, is meromorphic in linear coordinates, with domain of
holomorphy the set where no denominator vanishes. -/
theorem isMeromorphicInCoordinatesOn_const_mul_cexp_div_prod [FiniteDimensional ℂ X]
    {κ : Type*} (S : Finset κ) (L : κ → X →ₗ[ℂ] ℂ) (c : κ → ℂ) (L₀ : X →ₗ[ℂ] ℂ)
    (c₀ C C' : ℂ) (h : ∀ j ∈ S, ∃ ω, c j + L j ω ≠ 0) :
    IsMeromorphicInCoordinatesOn
      (fun ω => C * (C' * Complex.exp (c₀ + L₀ ω) / ∏ j ∈ S, (c j + L j ω)))
      (⋂ j ∈ S, {ω : X | c j + L j ω ≠ 0}) := by
  have hprod := isMeromorphicInCoordinatesOn_finsetProd S
    (f := fun j ω => (c j + L j ω)⁻¹) (U := fun j => {ω : X | c j + L j ω ≠ 0})
    fun j hj => isMeromorphicInCoordinatesOn_inv_affine (L j) (c j) (h j hj)
  have h1 := ((isMeromorphicInCoordinatesOn_const (X := X) (C * C')).mul
    (isMeromorphicInCoordinatesOn_cexp_affine L₀ c₀)).mul hprod
  have hf : ((fun _ : X => C * C') * fun ω => Complex.exp (c₀ + L₀ ω)) *
      (fun ω => ∏ j ∈ S, (c j + L j ω)⁻¹) =
      fun ω => C * (C' * Complex.exp (c₀ + L₀ ω) / ∏ j ∈ S, (c j + L j ω)) := by
    funext ω
    simp only [Pi.mul_apply, Finset.prod_inv_distrib]
    ring
  rw [hf, univ_inter, univ_inter] at h1
  exact h1

end Coordinates

end Langlands.Analysis.Meromorphic

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

variable {m n : ℕ}

/-! ### The Levi integrand and the exponent under translations of `ω` -/

include hν in
/-- **The Levi integrand only sees `ω` on the kernel of the projection to `𝔞_Q`.** For a linear
form `ξ` on `𝔞_0` that factors through the projection to `𝔞_Q`, the integrand of the `R`-term of
the Levi integral is the same at `ω + ξ` and at `ω`: it depends on `ω` through
`ω(H_R − H_Q)`, and `(H_R − H_Q)_Q = 0`. -/
theorem leviTwistedPairingIntegrand_add_of_comp_levelProjection {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf) (Tp : V T)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (ω : V T →ₗ[ℝ] ℂ) {ξ : V T →ₗ[ℝ] ℂ}
    (hξ : ∀ v, ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ v)
    (φ ψ : Points → ℂ) (k : K)
    (mm : AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))) :
    leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' (ω + ξ) φ ψ k mm =
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ k mm := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have h0 : ∀ H : V T, ξ (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) H -
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H) = 0 := by
    intro H
    rw [← hξ, map_sub, levelProjection_nested hG hi D hν (Finset.coe_subset.mpr hRQ) hSQΔ,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ
        (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hSQΔ H), sub_self,
      map_zero]
  rw [leviTwistedPairingIntegrand_eq_mul_cexp hG hi D hK hρ Tp e β x x' SR (ω + ξ),
    leviTwistedPairingIntegrand_eq_mul_cexp hG hi D hK hρ Tp e β x x' SR ω,
    LinearMap.add_apply, h0, add_zero]

/-- The exponent is affine in `ω`: `ex_{ω + ξ}(v) = ex_ω(v) + ξ(v_Q)`. -/
theorem coneExponent_add (SQ : Finset Roots) (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω ξ : V T →ₗ[ℝ] ℂ)
    (v : V T) :
    coneExponent hG hi D SQ J x x' (ω + ξ) v =
      coneExponent hG hi D SQ J x x' ω v +
        ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) := by
  rw [coneExponent_apply, coneExponent_apply, LinearMap.add_apply]
  ring

include hν in
/-- The region of convergence of the Levi integral is invariant under the translations by
linear forms on `𝔞_0` that factor through the projection to `𝔞_Q`. -/
theorem isLeviTwistedTruncatedInnerProductConvergent_add {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots)))) (Tp : V T)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (φ ψ : Points → ℂ) {ω ξ : V T →ₗ[ℝ] ℂ}
    (hξ : ∀ v, ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ v)
    (hω : IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω) :
    IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ
      (ω + ξ) := by
  intro SR hSR
  refine (hω SR hSR).congr (Filter.Eventually.of_forall fun z => ?_)
  exact (leviTwistedPairingIntegrand_add_of_comp_levelProjection hG hi hν D hK hρ
    (Finset.mem_powerset.mp hSR) hSQ Tp e β x x' ω hξ φ ψ z.1 z.2.out).symm

include hν in
/-- The Levi integral has the same value at `ω + ξ` and at `ω`, for a linear form `ξ` on `𝔞_0`
that factors through the projection to `𝔞_Q`. -/
theorem leviTwistedTruncatedInnerProduct_add {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots)))) (Tp : V T)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : (Fin n → ℝ) → ℝ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (φ ψ : Points → ℂ) (ω : V T →ₗ[ℝ] ℂ) {ξ : V T →ₗ[ℝ] ℂ}
    (hξ : ∀ v, ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ v) :
    leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ (ω + ξ) =
      leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω := by
  unfold leviTwistedTruncatedInnerProduct
  refine Finset.sum_congr rfl fun SR hSR => ?_
  simp only [leviTwistedPairingIntegrand_add_of_comp_levelProjection hG hi hν D hK hρ
    (Finset.mem_powerset.mp hSR) hSQ Tp e β x x' ω hξ φ ψ]

/-- **The factor is meromorphic in linear coordinates**, with domain of holomorphy the set of
the `ω` at which no `ex_ω(α^∨)`, `α ∈ Δ_0 ∖ Δ_0^Q`, vanishes, provided none of these affine
functions of `ω` vanishes identically. -/
theorem isMeromorphicInCoordinatesOn_coneFactor [FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ)]
    (SQ : Finset Roots) (J : Set Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (c : Fin m → V T)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (Tp : V T)
    (h : ∀ α ∈ Δf \ SQ, ∃ ω : V T →ₗ[ℝ] ℂ,
      coneExponent hG hi D SQ J x x' ω (corootVector D α) ≠ 0) :
    IsMeromorphicInCoordinatesOn (fun ω => coneFactor hG hi D SQ J e c x x' Tp ω)
      (⋂ α ∈ Δf \ SQ, {ω : V T →ₗ[ℝ] ℂ |
        coneExponent hG hi D SQ J x x' ω (corootVector D α) ≠ 0}) :=
  isMeromorphicInCoordinatesOn_const_mul_cexp_div_prod (Δf \ SQ)
    (fun α => evalAt (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (corootVector D α)))
    (fun α => complexParameterPairing F _
      (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
      (toCharacterDual F i ν J (corootVector D α)))
    (evalAt (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (Tp - ArthurRelative.levelProjection hG hi ν D Δ Tp)))
    (complexParameterPairing F _
      (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
      (toCharacterDual F i ν J (Tp - ArthurRelative.levelProjection hG hi ν D Δ Tp)))
    _ _ h

/-- The half space `Re ex_ω(α^∨) < 0`, `α ∈ Δ_0 ∖ Δ_0^Q`, is open in linear coordinates. -/
theorem isOpen_preimage_setOf_coneExponent_re_neg (SQ : Finset Roots) (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) {n' : ℕ}
    (e' : (Fin n' → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)) :
    IsOpen (e' ⁻¹' {ω : V T →ₗ[ℝ] ℂ | ∀ α : ↥(Δf \ SQ),
      (coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re < 0}) :=
  isOpen_preimage_setOf_forall_re_affine_neg
    (fun α : ↥(Δf \ SQ) => evalAt (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (corootVector D α.1)))
    (fun α => complexParameterPairing F _
      (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
      (toCharacterDual F i ν J (corootVector D α.1))) e'

include hν in
/-- **Translation into the half space.** For every `ω` there is a linear form `ξ` on `𝔞_0`
that factors through the projection to `𝔞_Q` such that `Re ex_{ω + ξ}(α^∨) < 0` for all
`α ∈ Δ_0 ∖ Δ_0^Q`: take `ξ = −t ∑_β ϖ_β(·_Q)`, the sum over `β ∈ Δ_0 ∖ Δ_0^Q`, with `t` large;
`∑_β ϖ_β((α^∨)_Q) = 1`. -/
theorem exists_shift_coneExponent_re_neg {SQ : Finset Roots} (hSQ : SQ ⊆ Δf) (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ) :
    ∃ ξ : V T →ₗ[ℝ] ℂ,
      (∀ v, ξ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ v) ∧
      ∀ α : ↥(Δf \ SQ),
        (coneExponent hG hi D SQ J x x' (ω + ξ) (corootVector D α.1)).re < 0 := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hΔfΔ : ((Δf : Finset Roots) : Set Roots) ⊆ Δ := coe_simpleFinset_subset hG hi
  have hidem : ∀ v, ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v := fun v =>
    ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ
      (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hSQΔ v)
  -- the real linear form `∑_β ϖ_β(·_Q)`
  let ξ₀ : V T →ₗ[ℝ] ℝ := ∑ β : ↥(Δf \ SQ),
    (ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) β.1).comp
      (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots))
  have hξ₀ : ∀ v, ξ₀ v = ∑ β : ↥(Δf \ SQ),
      ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) β.1
        (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) := fun v => by
    simp only [ξ₀, LinearMap.sum_apply, LinearMap.comp_apply]
  have hξ₀π : ∀ v, ξ₀ (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = ξ₀ v :=
    fun v => by rw [hξ₀, hξ₀]; simp only [hidem]
  have hξ₀α : ∀ α : ↥(Δf \ SQ), ξ₀ (corootVector D α.1) = 1 := by
    intro α
    have hαΔf : α.1 ∈ Δf := (Finset.mem_sdiff.mp α.2).1
    have hαrel : α.1 ∈ relativeRoots i :=
      simpleRelativeRoots_subset_relativeRoots i ν ((mem_simpleFinset hG hi).mp hαΔf)
    have hcv : corootVector D α.1 = D.realCoroot ⟨α.1, hαrel⟩ := by
      simp only [corootVector, hαrel, ↓reduceDIte]
    rw [hξ₀, Finset.sum_eq_single α]
    · rw [ArthurRelative.weight_levelProjection_of_not_mem hG hi D hν
        (Finset.coe_subset.mpr hSQ) hΔfΔ (Finset.mem_coe.mpr hαΔf)
        (fun h => (Finset.mem_sdiff.mp α.2).2 (Finset.mem_coe.mp h)), hcv,
        ArthurRelative.weight_coroot hG hi D hν hΔfΔ (Finset.mem_coe.mpr hαΔf) ⟨α.1, hαrel⟩
          (Finset.mem_coe.mpr hαΔf), ite_eq_left rfl]
    · intro β _ hβα
      have hβΔf : β.1 ∈ Δf := (Finset.mem_sdiff.mp β.2).1
      rw [ArthurRelative.weight_levelProjection_of_not_mem hG hi D hν
        (Finset.coe_subset.mpr hSQ) hΔfΔ (Finset.mem_coe.mpr hβΔf)
        (fun h => (Finset.mem_sdiff.mp β.2).2 (Finset.mem_coe.mp h)), hcv,
        ArthurRelative.weight_coroot hG hi D hν hΔfΔ (Finset.mem_coe.mpr hβΔf) ⟨α.1, hαrel⟩
          (Finset.mem_coe.mpr hαΔf), ite_eq_right fun h => hβα (Subtype.ext h)]
    · intro h
      exact absurd (Finset.mem_univ α) h
  set t : ℝ := 1 + ∑ α : ↥(Δf \ SQ),
    |(coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re| with ht
  refine ⟨(-t) • (Complex.ofRealCLM.toLinearMap.comp ξ₀), fun v => ?_, fun α => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, hξ₀π]
  · rw [coneExponent_add, Complex.add_re]
    have h1 : (((-t) • (Complex.ofRealCLM.toLinearMap.comp ξ₀))
        (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (corootVector D α.1))).re =
        -t := by
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, hξ₀π, hξ₀α]
      simp
    rw [h1]
    have h2 : |(coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re| ≤
        ∑ α : ↥(Δf \ SQ), |(coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re| :=
      Finset.single_le_sum (f := fun α : ↥(Δf \ SQ) =>
        |(coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
    have h3 := le_abs_self (coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re
    linarith

/-! ### The split centre of `G` and the terms of `I_Q` -/

include hG hi hν in
/-- **A split component of `G` with coordinates.** For a basis `c` of `𝔞_G` there are a split
component `a₀ : A₀ → G` of `G` that factors through the maximal split torus, a trivialization
of `A₀`, and a basis `b` of `𝔞_G` with `b_r = c_r`, such that the restriction of rational
characters to `A₀` is injective with image of finite index. The split component is the one of the
top parabolic subgroup of the canonical standard parabolic family. -/
theorem exists_centralSplitData {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hcspan : Submodule.span ℝ (Set.range c) = relativeCentralDirections i) :
    ∃ (A₀ : CommGroupScheme (Spec (CommRingCat.of F))) (a₀ : A₀.toGrp ⟶ G)
      (_ : IsSplitComponent a₀) (f₀ : A₀ ⟶ T)
      (_ : Mono (CommGroupScheme.groupHom f₀).hom.hom.left)
      (_ : CommGroupScheme.groupHom f₀ ≫ i = a₀)
      (b : Basis (Fin m) ℝ (relativeCentralDirections i)) (I₀ : Type) (_ : Fintype I₀)
      (_ : A₀.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I₀)
      (_ : Function.Injective (characterRestrict a₀))
      (_ : (characterRestrict a₀).range.FiniteIndex), ∀ r, (b r : V T) = c r := by
  have ha₀ : IsSplitComponent ((𝓕).a (𝓕).top ≫ ((𝓕).l (𝓕).top ≫ (𝓕).p (𝓕).top)) :=
    (𝓕).isSplitComponent_topSplitComponent
  have hf₀ : CommGroupScheme.groupHom ((𝓕).f (𝓕).top) ≫ i =
      (𝓕).a (𝓕).top ≫ ((𝓕).l (𝓕).top ≫ (𝓕).p (𝓕).top) :=
    ((𝓕).isCompatible (𝓕).top).factor_comp
  have hmono : Mono (CommGroupScheme.groupHom ((𝓕).f (𝓕).top)).hom.hom.left := by
    have := ha₀.1.isSplitSubtorus.mono
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) hf₀)
  obtain ⟨I₀, hfin, ⟨e₀⟩⟩ := ha₀.1.1.1
  obtain ⟨hres, hfi⟩ := characterRestriction F G hG ((𝓕).A (𝓕).top) _ ha₀
  refine ⟨(𝓕).A (𝓕).top, _, ha₀, (𝓕).f (𝓕).top, hmono, hf₀,
    (Basis.span hc).map (LinearEquiv.ofEq _ _ hcspan), I₀, Fintype.ofFinite I₀, e₀, hres, hfi,
    fun r => ?_⟩
  simp [Basis.span_apply]

include hν in
set_option maxHeartbeats 800000 in
/-- **The `R`-term of `I_Q` and the `R`-term of the Levi integral.** Let `R ⊆ Q` be standard
parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ`, `ψ` continuous functions on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` on which the split centre of `M_Q(𝔸)` acts by `a ↦ a^x`, `a ↦ a^{x'}`,
and let the measures `μ₁` on `G(𝔸)¹` and `μ_M` on `M_Q(𝔸)` be normalized as in
`RegularizedTruncatedInnerProductFactorizationStatement`. Let `ω ∈ 𝔞_{0,ℂ}^*` with
`Re ex_ω(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q`. If the integrand of the `R`-term of the Levi
integral is integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`, then the integrand of the `R`-term of
`I_Q(φ, ψ, τ̂_Q, T, ω)` is integrable on `R(F) \ G(𝔸)¹`, and its integral is `coneFactor` times
the `R`-term of the Levi integral. -/
theorem integrable_and_integral_twistedPairingIntegrand_term
    {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F
        (Standard.leviScheme i ν (SQ : Set Roots)), ∀ g : Points,
        φ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) *
            φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F
        (Standard.leviScheme i ν (SQ : Set Roots)), ∀ g : Points,
        ψ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) *
            ψ g)
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hcspan : Submodule.span ℝ (Set.range c) = relativeCentralDirections i)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → Points)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • c r))
    (hCc : ∀ f : C_c(Points, ℂ), ∫ g, f g ∂(Measure.haar : Measure Points) =
      ∫ y, ∫ x, f ((x : Points) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))))
    (hμMh : μM.IsHaarMeasure)
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact
      (Standard.parabolicHom i ν (SQ : Set Roots))
      (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) μM)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    {β : (Fin n → ℝ) → ℝ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hz : ∀ α : ↥(Δf \ SQ),
      (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1)).re < 0)
    (hInt : Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
        leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ z.1 z.2.out)
      ((compactHaarProbability F G K hK.isCompact).prod
        (leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM))) :
    Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR : Set Roots)) =>
        twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
          ((q.out : normOneSubgroup F G) : Points))
        (parabolicNormOneQuotientMeasure i ν (SR : Set Roots) μ₁) ∧
      ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR : Set Roots)),
          twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points)
          ∂(parabolicNormOneQuotientMeasure i ν (SR : Set Roots) μ₁) =
        coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp ω *
          ∫ k : K, ∫ q, leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ k q.out
            ∂(leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM)
            ∂(compactHaarProbability F G K hK.isCompact) := by
  have := hμMh
  obtain ⟨A₀, a₀, ha₀, f₀, hmono, hf₀, b, I₀, hI₀, e₀, hres, hfi, hbc⟩ :=
    exists_centralSplitData hG hi hν hc hcspan
  have := hmono
  have := hfi
  have hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots) := by
    rw [coe_simpleFinset hG hi, hcspan, ← ArthurRelative.aSpace_simpleRelativeRoots hG hi hν]
  have hs' : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • (b r : V T)) := by
    intro y χ
    have h : ∑ r, y r • (b r : V T) = ∑ r, y r • c r :=
      Finset.sum_congr rfl fun r _ => by rw [hbc]
    rw [h]
    exact hs y χ
  have hpt : ∀ z : K × LeftCosetSpace
      (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)),
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β x x' ω φ ψ z.1 z.2.out =
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out))) : ℂ) *
          parameterPower F _ (-(x + parameterConj F _ x'))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
              (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) z.2.out))
            (z.1 : Points) := fun z => by
    simp only [leviTwistedPairingIntegrand, leviPairingKernel]
    ring
  obtain ⟨h1, h2⟩ := integrable_and_integral_twistedPairingIntegrand_of_eq hG hi hν D hK hρ ha₀
    f₀ hf₀ b e₀ hres hRQ hSQ Tp ω hφc hψc hφinv hψinv (SQ : Set Roots)
    (finsetIndex_val_eq hG hi hν hSQ).symm x x' hφx hψx hc hspan hbc μ₁ s hs' hCc μM hμMh hμM e
    hβm hβ1 hz (hInt.congr (Filter.Eventually.of_forall hpt))
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  rw [← integral_prod _ hInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hpt z).symm)

include hν in
/-- **Factorization on the common region of convergence.** With the objects and normalizations
of `RegularizedTruncatedInnerProductFactorizationStatement`, let `ω` lie in the region of
convergence of the Levi integral and satisfy `Re ex_ω(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q`. Then
all terms of `twistedTruncatedInnerProduct` converge absolutely and their sum equals
`coneFactor(ω)` times `leviTwistedTruncatedInnerProduct` with the weight of integral one.
The proof sums `integrable_and_integral_twistedPairingIntegrand_term` over `R ⊆ Q`. -/
theorem twistedTruncatedInnerProduct_eq_coneFactor_mul
    {SQ : Finset Roots} (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F
        (Standard.leviScheme i ν (SQ : Set Roots)), ∀ g : Points,
        φ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) *
            φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F
        (Standard.leviScheme i ν (SQ : Set Roots)), ∀ g : Points,
        ψ (map F _ G (Standard.parabolicHom i ν (SQ : Set Roots))
            (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν (SQ : Set Roots)) a) *
            ψ g)
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hcspan : Submodule.span ℝ (Set.range c) = relativeCentralDirections i)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (s : (Fin m → ℝ) → Points)
    (hs : ∀ (y : Fin m → ℝ) (χ : rationalCharacters G), characterLog F G (s y) χ =
      pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ r, y r • c r))
    (hCc : ∀ f : C_c(Points, ℂ), ∫ g, f g ∂(Measure.haar : Measure Points) =
      ∫ y, ∫ x, f ((x : Points) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ)))
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))))
    (hμMh : μM.IsHaarMeasure)
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact
      (Standard.parabolicHom i ν (SQ : Set Roots))
      (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) μM)
    (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    {β : (Fin n → ℝ) → ℝ} (hβm : Measurable β) (hβ1 : ∫ y, β y = 1)
    (hz : ∀ α : ↥(Δf \ SQ),
      (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1)).re < 0)
    (hω : IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω) :
    IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SQ Tp φ ψ ω ∧
      twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SQ Tp φ ψ ω =
        coneFactor hG hi D SQ (SQ : Set Roots) e c x x' Tp ω *
          leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β x x' φ ψ ω := by
  have hterm := fun SR (hSR : SR ∈ SQ.powerset) =>
    integrable_and_integral_twistedPairingIntegrand_term hG hi hν D hK hρ
      (Finset.mem_powerset.mp hSR) hSQ Tp ω hφc hψc hφinv hψinv x x' hφx hψx hc hcspan μ₁ s hs
      hCc μM hμMh hμM e hβm hβ1 hz (hω SR hSR)
  refine ⟨fun SR hSR => (hterm SR hSR).1, ?_⟩
  simp only [twistedTruncatedInnerProduct, leviTwistedTruncatedInnerProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun SR hSR => (hterm SR hSR).2

end Langlands.Global.ArthurTruncation

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces Langlands.Analysis.Meromorphic

set_option maxHeartbeats 1600000 in
/-- **Lapid 2011, §7 (p.324), in the weighted full-Levi normalization.** On the region of convergence
of `leviTwistedTruncatedInnerProduct` with the weight of integral one
intersected with the half space `Re ex_ω(α^∨) < 0`, every term of `I_Q` converges and is
`coneFactor(ω)` times the corresponding term of the Levi integral
(`integrable_and_integral_twistedPairingIntegrand_term`); the region of convergence of the Levi
integral is invariant under the translations by linear forms on `𝔞_Q`, which move every `ω` into
the half space; and `coneFactor` is meromorphic in linear coordinates, holomorphic at `ω₀`. The
statement follows from `HasContinuationValue.mul_factor_of_shift`. -/
theorem regularizedTruncatedInnerProductFactorization :
    RegularizedTruncatedInnerProductFactorizationStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hK hKpos N d rho hsmooth hrho m c hc
    hcspan μ₁ hμ₁ s hs hCc Kinf S μM hμMh hμM n e β hβc hβs hβ1 x x' φ ψ hφ hψ hφx hψx Tp ω₀ Λ ex
    hex v hv
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hμ₁
  have := hμMh
  have hSQ : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have hv' := (hasRegularizedLeviTruncatedInnerProduct_iff hG hi D hK₀ hρ μM Tp e β x x' φ ψ ω₀
    v).mp hv
  obtain ⟨I', U', W', hI', -⟩ := id hv'
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := hI'.1
  -- the factor is meromorphic in linear coordinates and holomorphic at `ω₀`
  have hfac := isMeromorphicInCoordinatesOn_coneFactor hG hi D S.1 S.roots e c x x' Tp
    (fun α hα => ⟨ω₀, hex α hα⟩)
  have hω₀ : ω₀ ∈ ⋂ α ∈ simpleFinset ν hG hi \ S.1, {ω : V T →ₗ[ℝ] ℂ |
      coneExponent hG hi D S.1 S.roots x x' ω (corootVector D α) ≠ 0} :=
    Set.mem_iInter₂.mpr fun α hα => hex α hα
  -- the translations by linear forms on `𝔞_Q`
  have hN : ∀ ξ ∈ {ξ : V T →ₗ[ℝ] ℂ |
        ∀ w, ξ (ArthurRelative.levelProjection hG hi ν D S.roots w) = ξ w},
      ∀ ω ∈ {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β x x'
        φ ψ ω},
      ω + ξ ∈ {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β x
        x' φ ψ ω} := fun ξ hξ ω hω =>
    isLeviTwistedTruncatedInnerProductConvergent_add hG hi hν D hK₀ hρ hSQ μM Tp e β x x' φ ψ
      hξ hω
  have hZN : ∀ ω : V T →ₗ[ℝ] ℂ, ∃ ξ ∈ {ξ : V T →ₗ[ℝ] ℂ |
        ∀ w, ξ (ArthurRelative.levelProjection hG hi ν D S.roots w) = ξ w},
      ω + ξ ∈ {ω : V T →ₗ[ℝ] ℂ | ∀ α : ↥(simpleFinset ν hG hi \ S.1),
        (coneExponent hG hi D S.1 S.roots x x' ω (corootVector D α.1)).re < 0} := by
    intro ω
    obtain ⟨ξ, hξ, hneg⟩ := exists_shift_coneExponent_re_neg hG hi hν D hSQ S.roots x x' ω
    exact ⟨ξ, hξ, hneg⟩
  -- the terms
  have hB : ∀ ω ∈ {ω | IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e
        β x x' φ ψ ω},
      ω ∈ {ω : V T →ₗ[ℝ] ℂ | ∀ α : ↥(simpleFinset ν hG hi \ S.1),
        (coneExponent hG hi D S.1 S.roots x x' ω (corootVector D α.1)).re < 0} →
      ω ∈ {ω | IsTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ μ₁ S.1 Tp φ ψ ω} ∧
        twistedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ S.1 Tp φ ψ ω =
          coneFactor hG hi D S.1 S.roots e c x x' Tp ω *
            leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω :=
    fun ω hω hz => twistedTruncatedInnerProduct_eq_coneFactor_mul hG hi hν D hK₀ hρ hSQ Tp ω hφc
      hψc hφ.1 hψ.1 x x' hφx hψx hc hcspan μ₁ s hs hCc μM hμMh hμM e hβc.measurable hβ1 hz hω
  have h := HasContinuationValue.mul_factor_of_shift
    (isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct hG hi hν D hK₀ hρ μM Tp e β x x' hSQ
      φ ψ) hfac
    (fun n' e' => isOpen_preimage_setOf_coneExponent_re_neg hG hi D S.1 S.roots x x' e') _ hN
    hZN hB hω₀ hv'
  have hval : coneFactor hG hi D S.1 S.roots e c x x' Tp ω₀ * v =
      (-1 : ℂ) ^ (simpleFinset ν hG hi \ S.1).card * (corootCovolume hG hi ν D S e c : ℂ) *
          Complex.exp (ex (Tp - ArthurRelative.levelProjection hG hi ν D
            (simpleRelativeRoots i ν) Tp)) /
          (∏ α ∈ simpleFinset ν hG hi \ S.1, ex (corootVector D α)) * v := by
    have hexdef : ∀ H, ex H = coneExponent hG hi D S.1 S.roots x x' ω₀ H := fun H => rfl
    simp only [hexdef, coneFactor, corootCovolume]
    ring
  rw [← hval]
  exact (hasRegularizedTruncatedInnerProduct_iff hG hi D hK₀ hρ μ₁ S.1 Tp φ ψ ω₀ _).mpr h

end Langlands.Global
