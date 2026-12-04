import Langlands.Global.AdelicSplitComponentCorootCoordinates
import Langlands.Analysis.ParallelepipedChangeOfVariables

/-! # The weight of the cone integral over `𝔞_Q` in coroot coordinates

For a standard parabolic subgroup `Q` (`Δ_0^Q = SQ`), the factor in the factorization of
`I_Q` through the Levi integral comes from the integral of `e^{⟨Λ + ω, X⟩} τ̂_Q(X − T)` over
`X ∈ 𝔞_Q^G`; each convergent half-line integral contributes one minus sign. Lapid 2011, §7
(p.324), states the resulting factor without the sign `(−1)^{dim 𝔞_Q^G}` for the signed
summands `(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)`. In the coroot coordinates of the module
`Langlands.Global.AdelicSplitComponentCorootCoordinates` the cut-off `τ̂_Q(H − T)` is the condition
`ϖ_α(H) > ϖ_α(T)` for `α ∈ Δ_0 ∖ Δ_0^Q` (`tauHat_eq_ite_weight`), and a linear form `L` that
factors through the projection to `𝔞_Q` satisfies
`∑_α L(α^∨) ϖ_α(H) = L(H) − L(H_G)` (`sum_apply_corootVector_mul_weight`).

The module defines the exponent `ex(H) = ⟨Λ, H_Q⟩ + ω(H_Q)`, `Λ = x + x̄' − 2ρ_Q`
(`coneExponent`), the weight `Θ` on `ℝ^n ≅ 𝔞_Q` built from it (`coneWeight`), the central factor
`E` (`centralFactor`) and the factor of the factorization (`coneFactor`). It proves the pointwise
identity that splits the integrand of `I_Q` into `Θ` and the Levi integrand
(`coneWeight_splitting`) and computes `∫ Θ = coneFactor · ∫ θ`
(`integrable_and_integral_coneWeight_eq`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Analysis

/-- A product of exponentials on half-lines: `∏_α 1[w_α > a_α] e^{z_α w_α}` is
`e^{∑_α z_α w_α}` if `w_α > a_α` for all `α`, and `0` otherwise. -/
theorem prod_indicator_Ioi_cexp {κ : Type*} [Fintype κ] (a w : κ → ℝ) (z : κ → ℂ) :
    ∏ α, (Ioi (a α)).indicator (fun t : ℝ => Complex.exp (z α * t)) (w α) =
      (if ∀ α, a α < w α then (1 : ℂ) else 0) * Complex.exp (∑ α, z α * w α) := by
  by_cases h : ∀ α, a α < w α
  · rw [ite_eq_left h, one_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun α _ => indicator_of_mem (h α) _
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨α, hα⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ α) (indicator_of_notMem hα _)

/-- If `e^{r₂} = 1`, then
`e^{−2r₁} e^{o₁} / e^{p₂ + o₂} = e^{(p₁ − 2r₁ + o₁) − (p₂ − 2r₂ + o₂)} e^{−p₁}`. -/
theorem cexp_factorization_identity {p₁ p₂ r₁ r₂ o₁ o₂ : ℂ} (hr : Complex.exp r₂ = 1) :
    Complex.exp (-(r₁ + r₁)) * Complex.exp o₁ / Complex.exp (p₂ + o₂) =
      Complex.exp ((p₁ - (r₁ + r₁) + o₁) - (p₂ - (r₂ + r₂) + o₂)) * Complex.exp (-p₁) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  have h : (p₁ - (r₁ + r₁) + o₁) - (p₂ - (r₂ + r₂) + o₂) + -p₁ =
      (-(r₁ + r₁) + o₁ - (p₂ + o₂)) + r₂ + r₂ := by ring
  rw [h, Complex.exp_add, Complex.exp_add, hr, mul_one, mul_one]

/-- There is a measurable integrable function on `ℝ^m` with integral `1`: the indicator of the
unit cube. -/
theorem exists_measurable_integrable_integral_eq_one (m : ℕ) :
    ∃ θ : (Fin m → ℝ) → ℂ, Measurable θ ∧ Integrable θ ∧ ∫ y, θ y = 1 := by
  have hvol : volume (Icc (0 : Fin m → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  refine ⟨(Icc (0 : Fin m → ℝ) 1).indicator fun _ => (1 : ℂ),
    measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, hvol]
    simp

end Langlands.Analysis

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F] {P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]

/-- **The exponents of the factorization.** Let `x`, `x'` be complex parameters of `P`,
`Λ = x + x̄' − 2ρ_P`, and `lam`, `lamG ∈ Hom(X^*(P), ℝ)` with `e^{⟨ρ_P, lamG⟩} = 1`. Then
`e^{⟨−2ρ_P, lam⟩} e^{o₁} / e^{⟨x + x̄', lamG⟩ + o₂} =
e^{(⟨Λ, lam⟩ + o₁) − (⟨Λ, lamG⟩ + o₂)} e^{⟨−(x + x̄'), lam⟩}`. -/
theorem cexp_modulus_mul_div_eq (x x' : ComplexCharacterParameter F P)
    (lam lamG : RealCharacterDual F P) (o₁ o₂ : ℂ)
    (hρ : Complex.exp (complexParameterPairing F P (halfModulusParameter F P) lamG) = 1) :
    Complex.exp (complexParameterPairing F P (-modulusParameter F P) lam) * Complex.exp o₁ /
        Complex.exp (complexParameterPairing F P (x + parameterConj F P x') lamG + o₂) =
      Complex.exp
          ((complexParameterPairing F P
              (x + parameterConj F P x' - (2 : ℂ) • halfModulusParameter F P) lam + o₁) -
            (complexParameterPairing F P
              (x + parameterConj F P x' - (2 : ℂ) • halfModulusParameter F P) lamG + o₂)) *
        Complex.exp (complexParameterPairing F P (-(x + parameterConj F P x')) lam) := by
  have hmod : complexParameterPairing F P (-modulusParameter F P) lam =
      -(complexParameterPairing F P (halfModulusParameter F P) lam +
        complexParameterPairing F P (halfModulusParameter F P) lam) := by
    have h := congrArg (fun q => complexParameterPairing F P q lam)
      (InducedInnerProductIntegrable.neg_modulus_add_half_add_half (F := F) (P := P))
    simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at h
    linear_combination h
  have hΛ : ∀ v : RealCharacterDual F P, complexParameterPairing F P
      (x + parameterConj F P x' - (2 : ℂ) • halfModulusParameter F P) v =
      complexParameterPairing F P (x + parameterConj F P x') v -
        (complexParameterPairing F P (halfModulusParameter F P) v +
          complexParameterPairing F P (halfModulusParameter F P) v) := fun v => by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, two_mul]
  have hneg : complexParameterPairing F P (-(x + parameterConj F P x')) lam =
      -complexParameterPairing F P (x + parameterConj F P x') lam := by
    rw [map_neg, LinearMap.neg_apply]
  rw [hmod, hΛ lam, hΛ lamG, hneg]
  exact Langlands.Analysis.cexp_factorization_identity hρ

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi

include hν in
/-- **Linear forms on `𝔞_Q` in coroot coordinates.** Let `L` be a real linear form on `𝔞_0`
with values in `ℂ` that factors through the projection to `𝔞_Q`. Then
`∑_{α ∈ Δ_0 ∖ Δ_0^Q} L(α^∨) ϖ_α(H) = L(H) − L(H_G)` for `H ∈ 𝔞_0`: the vector
`∑_α ϖ_α(H) (α^∨)_Q` is `H_Q − H_G`. -/
theorem sum_apply_corootVector_mul_weight {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (L : V T →ₗ[ℝ] ℂ)
    (hL : ∀ v, L (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) = L v) (H : V T) :
    ∑ α : ↥(Δf \ SQ), L (corootVector D α.1) *
        ((ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 H : ℝ) : ℂ) =
      L H - L (ArthurRelative.levelProjection hG hi ν D ((Δf : Finset Roots) : Set Roots) H) := by
  have hsplit := ArthurRelative.splitCoordinateVector_weightCoordinates hG hi D hν hSQ
    (coe_simpleFinset_subset hG hi) H
  rw [ArthurRelative.splitCoordinateVector_apply] at hsplit
  have h := congrArg L hsplit
  rw [map_sum, map_sub, hL] at h
  rw [← h]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα : α.1 ∈ relativeRoots i :=
    simpleRelativeRoots_subset_relativeRoots i ν
      ((mem_simpleFinset hG hi).mp (Finset.mem_sdiff.mp α.2).1)
  have hcv : corootVector D α.1 = D.realCoroot ⟨α.1, hα⟩ := by
    simp only [corootVector, hα, ↓reduceDIte]
  rw [map_smul, hL, hcv, ArthurRelative.weightCoordinates_apply, Complex.real_smul, mul_comm]

/-- **The cut-off `τ̂_Q` in coroot coordinates.** `τ̂_Q(H − T) = 1` if `ϖ_α(H) > ϖ_α(T)` for all
`α ∈ Δ_0 ∖ Δ_0^Q`, and `0` otherwise. -/
theorem tauHat_eq_ite_weight (SQ : Finset Roots) (H Tp : V T) :
    ((ArthurRelative.tauHat hG hi ν D (SQ : Set Roots) Δ (H - Tp) : ℤ) : ℂ) =
      if ∀ α : ↥(Δf \ SQ),
          ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp <
            ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 H
        then (1 : ℂ) else 0 := by
  rw [coe_simpleFinset hG hi, ArthurRelative.tauHat_eq hG hi D _ (subset_refl Δ)]
  have hiff : (∀ β ∈ Δ \ (SQ : Set Roots), 0 < ArthurRelative.weight hG hi ν D Δ β (H - Tp)) ↔
      ∀ α : ↥(Δf \ SQ), ArthurRelative.weight hG hi ν D Δ α.1 Tp <
        ArthurRelative.weight hG hi ν D Δ α.1 H := by
    constructor
    · intro h α
      have hα := Finset.mem_sdiff.mp α.2
      have h1 := h α.1 ⟨(mem_simpleFinset hG hi).mp hα.1, hα.2⟩
      rw [map_sub] at h1
      linarith
    · intro h β hβ
      have h1 := h ⟨β, Finset.mem_sdiff.mpr ⟨(mem_simpleFinset hG hi).mpr hβ.1, hβ.2⟩⟩
      rw [map_sub]
      linarith
  by_cases hc : ∀ α : ↥(Δf \ SQ), ArthurRelative.weight hG hi ν D Δ α.1 Tp <
      ArthurRelative.weight hG hi ν D Δ α.1 H
  · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), Int.cast_one]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mp h)), Int.cast_zero]

variable {m n : ℕ}

include hν in
/-- **The integral of the cone weight over `ℝ^n ≅ 𝔞_Q`.** Let `A` be the isomorphism
`corootCentreEquiv : ℝ^{Δ_0 ∖ Δ_0^Q} × ℝ^m ≃ ℝ^n` for a basis `c` of `𝔞_G`. For `a_α ∈ ℝ`,
`z_α ∈ ℂ` with `Re z_α < 0` and `θ` integrable on `ℝ^m`, the function
`Θ(Y) = ∏_α 1[s_α > a_α] e^{z_α s_α} · θ(s|_{ℝ^m})`, `s = A⁻¹ Y`, is integrable on `ℝ^n` and
`∫ Θ = vol · ∏_α (−e^{z_α a_α} / z_α) · ∫ θ`, where `vol` is the volume of the parallelepiped
spanned by the coordinates of the images of the coroots `α^∨` and of the `c_r` (the
parallelepiped of `corootCovolume`). -/
theorem integrable_and_integral_coneWeight {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (a : ↥(Δf \ SQ) → ℝ) {z : ↥(Δf \ SQ) → ℂ} (hz : ∀ α, (z α).re < 0)
    {θ : (Fin m → ℝ) → ℂ} (hθ : Integrable θ) :
    Integrable (fun Y : Fin n → ℝ =>
        (∏ α, (Ioi (a α)).indicator (fun t : ℝ => Complex.exp (z α * t))
          ((corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm Y (Sum.inl α))) *
        θ (fun r => (corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm Y (Sum.inr r))) ∧
      ∫ Y : Fin n → ℝ,
        (∏ α, (Ioi (a α)).indicator (fun t : ℝ => Complex.exp (z α * t))
          ((corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm Y (Sum.inl α))) *
        θ (fun r => (corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm Y (Sum.inr r)) =
        ((volume (parallelepiped fun b : ↥(Δf \ SQ) ⊕ Fin m =>
            parameterCoordinates F _ e (toCharacterDual F i ν J
              (Sum.elim (fun α : ↥(Δf \ SQ) => corootVector D α.1) c b)))).toReal : ℂ) *
          ((∏ α, (-Complex.exp (z α * a α) / z α)) * ∫ y, θ y) := by
  have h := Langlands.Analysis.integrable_and_integral_orthant_exp_comp_symm
    (corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan) a hz hθ
  have hvec : (fun b : ↥(Δf \ SQ) ⊕ Fin m =>
      corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan (Pi.single b (1 : ℝ))) =
      fun b => parameterCoordinates F _ e (toCharacterDual F i ν J
        (Sum.elim (fun α : ↥(Δf \ SQ) => corootVector D α.1) c b)) :=
    funext fun b => corootCentreEquiv_single hG hi hν D hSQ J hJ e hc hspan b
  rw [hvec] at h
  exact h

/-! ### The exponent, the cone weight and the splitting identity -/

/-- The linear form `ex(H) = ⟨Λ, H_Q⟩ + ω(H_Q)` on `𝔞_0`, for `Λ = x + x̄' − 2ρ_Q`: `⟨Λ, H_Q⟩`
pairs `Λ` with the image of `H` in `Hom(X^*(Q), ℝ)`, and `H_Q` is the projection of `H` to
`𝔞_Q`. Here `Δ_0^Q = SQ` and the parabolic subgroup is the standard one of a set `J` of
characters. -/
def coneExponent [IsAffine G.X.left] (SQ : Finset Roots) (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ) :
    V T →ₗ[ℝ] ℂ :=
  (complexParameterPairing F _
      (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)).comp
    (toCharacterDual F i ν J) +
  ω.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots))

theorem coneExponent_apply [IsAffine G.X.left] (SQ : Finset Roots) (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (H : V T) :
    coneExponent hG hi D SQ J x x' ω H =
      complexParameterPairing F _ (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
          (toCharacterDual F i ν J H) +
        ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H) :=
  rfl

/-- The central factor `E(y) = e^{⟨x + x̄', w_Q⟩ + ω(w)}`, `w = ∑_r y_r c_r ∈ 𝔞_G`. -/
def centralFactor (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (c : Fin m → V T) (y : Fin m → ℝ) : ℂ :=
  Complex.exp (complexParameterPairing F _ (x + parameterConj F _ x')
      (toCharacterDual F i ν J (∑ r, y r • c r)) + ω (∑ r, y r • c r))

theorem centralFactor_ne_zero (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (c : Fin m → V T) (y : Fin m → ℝ) : centralFactor J x x' ω c y ≠ 0 :=
  Complex.exp_ne_zero _

/-- The central factor is a measurable function of `y`. -/
theorem measurable_centralFactor (J : Set Roots)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (c : Fin m → V T) : Measurable (centralFactor J x x' ω c) := by
  have h : centralFactor J x x' ω c = fun y => Complex.exp
      ((((complexParameterPairing F _ (x + parameterConj F _ x')).comp
        (toCharacterDual F i ν J) + ω).comp (Fintype.linearCombination ℝ c)) y) := by
    funext y
    simp only [centralFactor, LinearMap.comp_apply, LinearMap.add_apply,
      Fintype.linearCombination_apply]
  rw [h]
  exact (Complex.continuous_exp.comp (LinearMap.continuous_of_finiteDimensional _)).measurable

/-- **The factor of the factorization.**
`vol · (−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex(T − T_G)} / ∏_α ex(α^∨)`, where `vol` is the volume of the
parallelepiped of `corootCovolume` and `ex = coneExponent`. -/
def coneFactor [IsAffine G.X.left] (SQ : Finset Roots) (J : Set Roots)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (c : Fin m → V T)
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ) : ℂ :=
  ((volume (parallelepiped fun b : ↥(Δf \ SQ) ⊕ Fin m =>
      parameterCoordinates F _ e (toCharacterDual F i ν J
        (Sum.elim (fun α : ↥(Δf \ SQ) => corootVector D α.1) c b)))).toReal : ℂ) *
    ((-1 : ℂ) ^ (Δf \ SQ).card *
        Complex.exp (coneExponent hG hi D SQ J x x' ω
          (Tp - ArthurRelative.levelProjection hG hi ν D Δ Tp)) /
      ∏ α ∈ Δf \ SQ, coneExponent hG hi D SQ J x x' ω (corootVector D α))

include hν in
/-- The factor does not vanish at `ω` when no `ex(α^∨)`, `α ∈ Δ_0 ∖ Δ_0^Q`, vanishes: the
parallelepiped is spanned by a basis of `ℝ^n`, the images of the coordinate vectors under
`corootCentreEquiv`, so its volume is positive. -/
theorem coneFactor_ne_zero [IsAffine G.X.left] {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ)
    (hne : ∀ α ∈ Δf \ SQ, coneExponent hG hi D SQ J x x' ω (corootVector D α) ≠ 0) :
    coneFactor hG hi D SQ J e c x x' Tp ω ≠ 0 := by
  have hpos := Langlands.Analysis.volume_parallelepiped_linearEquiv_pos
    (corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan)
  have hvec : (fun b : ↥(Δf \ SQ) ⊕ Fin m =>
      corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan (Pi.single b (1 : ℝ))) =
      fun b => parameterCoordinates F _ e (toCharacterDual F i ν J
        (Sum.elim (fun α : ↥(Δf \ SQ) => corootVector D α.1) c b)) :=
    funext fun b => corootCentreEquiv_single hG hi hν D hSQ J hJ e hc hspan b
  rw [hvec] at hpos
  unfold coneFactor
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Complex.exp_ne_zero _)) (Finset.prod_ne_zero_iff.mpr hne))

/-- **The cone weight.** The function
`Θ(Y) = ∏_α 1[s_α > ϖ_α(T)] e^{ex(α^∨) s_α} · θ(s|_{ℝ^m})`, `s = A⁻¹ Y`, on `ℝ^n ≅ 𝔞_Q`, where
`A` is `corootCentreEquiv`, `α` runs over `Δ_0 ∖ Δ_0^Q` and `ex = coneExponent`. -/
def coneWeight [IsAffine G.X.left] {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (Tp : V T) (θ : (Fin m → ℝ) → ℂ) (Y : Fin n → ℝ) : ℂ :=
  (∏ α : ↥(Δf \ SQ),
      (Ioi (ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp)).indicator
        (fun t : ℝ => Complex.exp (coneExponent hG hi D SQ J x x' ω (corootVector D α.1) * t))
        ((corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm Y (Sum.inl α))) *
    θ (fun r => (corootCentreEquiv hG hi hν D hSQ J hJ e hc hspan).symm Y (Sum.inr r))

include hν in
/-- **The splitting identity.** Let `H ∈ 𝔞_0` and `y ∈ ℝ^m` with `∑_r y_r c_r = H_G`, and suppose
`e^{⟨ρ_Q, H_G⟩} = 1`. Then for every `κ ∈ ℂ`
`e^{⟨−2ρ_Q, H⟩} · (κ e^{ω(H_Q)} τ̂_Q(H − T)) · θ(y) / E(y) = Θ(Y(H)) · (e^{⟨−(x + x̄'), H⟩} κ)`,
where `Y(H) ∈ ℝ^n` are the coordinates of the image of `H` in `Hom(X^*(Q), ℝ)`, `E` is
`centralFactor` and `Θ` is `coneWeight`. -/
theorem coneWeight_splitting [IsAffine G.X.left] {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (Tp H : V T) (y : Fin m → ℝ)
    (hy : ∑ r, y r • c r =
      ArthurRelative.levelProjection hG hi ν D ((Δf : Finset Roots) : Set Roots) H)
    (hρ : Complex.exp (complexParameterPairing F _
      (halfModulusParameter F (Standard.parabolicScheme i ν J))
      (toCharacterDual F i ν J (∑ r, y r • c r))) = 1)
    (θ : (Fin m → ℝ) → ℂ) (κ : ℂ) :
    Complex.exp (complexParameterPairing F _
          (-modulusParameter F (Standard.parabolicScheme i ν J)) (toCharacterDual F i ν J H)) *
        (κ * Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)) *
          (ArthurRelative.tauHat hG hi ν D (SQ : Set Roots) Δ (H - Tp) : ℂ)) *
        (θ y / centralFactor J x x' ω c y) =
      coneWeight hG hi hν D hSQ J hJ e hc hspan x x' ω Tp θ
          (parameterCoordinates F _ e (toCharacterDual F i ν J H)) *
        (Complex.exp (complexParameterPairing F _ (-(x + parameterConj F _ x'))
          (toCharacterDual F i ν J H)) * κ) := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hsymm := corootCentreEquiv_symm_apply hG hi hν D hSQ J hJ e hc hspan H y hy
  subst hJ
  -- the linear form factors through the projection to `𝔞_Q`
  have hL : ∀ v, coneExponent hG hi D SQ (SQ : Set Roots) x x' ω
      (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) =
      coneExponent hG hi D SQ (SQ : Set Roots) x x' ω v := fun v => by
    rw [coneExponent_apply, coneExponent_apply, toCharacterDual_levelProjection hG hi hν D hSQΔ,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ
        (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hSQΔ v)]
  have hKLI := sum_apply_corootVector_mul_weight hG hi hν D hSQ
    (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω) hL H
  -- the projection to `𝔞_G` is fixed by the projection to `𝔞_Q`
  have hG0 : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (∑ r, y r • c r) =
      ∑ r, y r • c r := by
    rw [hy]
    refine ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ
      ((mem_rootAnnihilator _ _).mpr fun α hα => ?_)
    exact (mem_rootAnnihilator _ _).mp (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D
      hν (coe_simpleFinset_subset hG hi) H) α (hSQ hα)
  have hkey := cexp_modulus_mul_div_eq x x' (toCharacterDual F i ν (SQ : Set Roots) H)
    (toCharacterDual F i ν (SQ : Set Roots) (∑ r, y r • c r))
    (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)) (ω (∑ r, y r • c r)) hρ
  have hsum : Complex.exp (∑ α : ↥(Δf \ SQ),
      coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1) *
        ((ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 H : ℝ) : ℂ)) =
      Complex.exp ((complexParameterPairing F _
          (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
            (toCharacterDual F i ν (SQ : Set Roots) H) +
          ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)) -
        (complexParameterPairing F _
          (x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _)
            (toCharacterDual F i ν (SQ : Set Roots) (∑ r, y r • c r)) + ω (∑ r, y r • c r))) := by
    rw [hKLI, ← hy, coneExponent_apply, coneExponent_apply, hG0]
  unfold coneWeight centralFactor
  rw [hsymm]
  simp only [Sum.elim_inl, Sum.elim_inr, ArthurRelative.weightCoordinates_apply]
  rw [Langlands.Analysis.prod_indicator_Ioi_cexp, hsum, tauHat_eq_ite_weight hG hi D SQ H Tp]
  linear_combination (κ * (if ∀ α : ↥(Δf \ SQ),
      ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp <
        ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 H
    then (1 : ℂ) else 0) * θ y) * hkey

/-- The cone weight is measurable when `θ` is. -/
theorem measurable_coneWeight [IsAffine G.X.left] {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (Tp : V T) {θ : (Fin m → ℝ) → ℂ} (hθm : Measurable θ) :
    Measurable (coneWeight hG hi hν D hSQ J hJ e hc hspan x x' ω Tp θ) :=
  Langlands.Analysis.measurable_orthant_exp_comp_symm _ _ _ hθm

include hν in
/-- **The product of the one-dimensional integrals.** With `ex = coneExponent`,
`∏_α (−e^{ex(α^∨) ϖ_α(T)} / ex(α^∨)) = (−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex(T − T_G)} / ∏_α ex(α^∨)`,
the products over `α ∈ Δ_0 ∖ Δ_0^Q`: `∑_α ex(α^∨) ϖ_α(T) = ex(T) − ex(T_G)`. -/
theorem prod_neg_cexp_coneExponent_div [IsAffine G.X.left] {SQ : Finset Roots} (hSQ : SQ ⊆ Δf)
    (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (Tp : V T) :
    ∏ α : ↥(Δf \ SQ),
        (-Complex.exp (coneExponent hG hi D SQ J x x' ω (corootVector D α.1) *
            ((ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp : ℝ) : ℂ)) /
          coneExponent hG hi D SQ J x x' ω (corootVector D α.1)) =
      (-1 : ℂ) ^ (Δf \ SQ).card *
          Complex.exp (coneExponent hG hi D SQ J x x' ω
            (Tp - ArthurRelative.levelProjection hG hi ν D Δ Tp)) /
        ∏ α ∈ Δf \ SQ, coneExponent hG hi D SQ J x x' ω (corootVector D α) := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  subst hJ
  have hL : ∀ v, coneExponent hG hi D SQ (SQ : Set Roots) x x' ω
      (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) =
      coneExponent hG hi D SQ (SQ : Set Roots) x x' ω v := fun v => by
    rw [coneExponent_apply, coneExponent_apply, toCharacterDual_levelProjection hG hi hν D hSQΔ,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ
        (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hSQΔ v)]
  have hKLI := sum_apply_corootVector_mul_weight hG hi hν D hSQ
    (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω) hL Tp
  have h1 : ∀ α : ↥(Δf \ SQ),
      -Complex.exp (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1) *
          ((ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp : ℝ) : ℂ)) /
        coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1) =
      (-1 : ℂ) * (Complex.exp (coneExponent hG hi D SQ (SQ : Set Roots) x x' ω
          (corootVector D α.1) *
          ((ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp : ℝ) : ℂ)) /
        coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α.1)) := fun α => by
    ring
  rw [Finset.prod_congr rfl fun α _ => h1 α, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, Finset.prod_div_distrib, ← Complex.exp_sum, hKLI,
    ← map_sub, coe_simpleFinset hG hi, mul_div_assoc,
    Finset.prod_coe_sort (Δf \ SQ)
      (fun α => coneExponent hG hi D SQ (SQ : Set Roots) x x' ω (corootVector D α))]

include hν in
/-- **The integral of the cone weight.** If `Re ex(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q` and `θ`
is integrable on `ℝ^m`, the cone weight `Θ` is integrable on `ℝ^n` and
`∫ Θ = coneFactor · ∫ θ`, with
`coneFactor = vol · (−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex(T − T_G)} / ∏_α ex(α^∨)`. -/
theorem integrable_and_integral_coneWeight_eq [IsAffine G.X.left] {SQ : Finset Roots}
    (hSQ : SQ ⊆ Δf) (J : Set Roots) (hJ : J = (SQ : Set Roots))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) (ω : V T →ₗ[ℝ] ℂ)
    (Tp : V T)
    (hz : ∀ α : ↥(Δf \ SQ), (coneExponent hG hi D SQ J x x' ω (corootVector D α.1)).re < 0)
    {θ : (Fin m → ℝ) → ℂ} (hθ : Integrable θ) :
    Integrable (coneWeight hG hi hν D hSQ J hJ e hc hspan x x' ω Tp θ) ∧
      ∫ Y, coneWeight hG hi hν D hSQ J hJ e hc hspan x x' ω Tp θ Y =
        coneFactor hG hi D SQ J e c x x' Tp ω * ∫ y, θ y := by
  obtain ⟨h1, h2⟩ := integrable_and_integral_coneWeight hG hi hν D hSQ J hJ e hc hspan
    (fun α : ↥(Δf \ SQ) =>
      ArthurRelative.weight hG hi ν D ((Δf : Finset Roots) : Set Roots) α.1 Tp) hz hθ
  rw [prod_neg_cexp_coneExponent_div hG hi hν D hSQ J hJ x x' ω Tp] at h2
  refine ⟨h1, h2.trans ?_⟩
  unfold coneFactor
  ring

end Langlands.Global.ArthurTruncation
