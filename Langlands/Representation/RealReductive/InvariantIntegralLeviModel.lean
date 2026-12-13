import Langlands.Representation.RealReductive.InvariantIntegralConvergence
import Langlands.Representation.RealReductive.InvariantIntegralLeviChart
import Langlands.Representation.RealReductive.InvariantIntegralLocalModel
import Langlands.Representation.RealReductive.LeviConnectedRealPoints
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.ConstantTermFamily
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionStatement
import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer
import Langlands.Representation.RealReductive.CartanCuspidalParabolic

/-!
# Local models of the invariant integral from the Levi reduction

Let `𝔥` be a θ-stable Cartan subalgebra, `P = MAN` a parabolic pair with split component
`𝔞 = 𝔥 ∩ 𝔭`, `Φ` a positive system of the roots of `𝔥`, and `L = P.leviGroup` with compact
Cartan subalgebra `B = P.leviCartan 𝔥` and positive system `S = P.fullLeviPositiveSystem Φ`.
Suppose that a function `F` on the ρ-cover `H̃` is given at the regular points by the formula of
the Levi reduction (Wallach 1988, 7.4.10, printed pp. 249–250),
`F(h, z) = c · (z e^{−ρ(Y)} / w) · E((t, w), Y)` for `h = t · exp Y`,
where `E` is a family of functions on the ρ-cover `T̃` of the Cartan subgroup of `L`,
parametrized by `Y ∈ 𝔞 ∩ ⁰𝔤` and jointly smooth at the points of `T̃` where no noncompact
imaginary root character of `L` is `1`.

In the exponential chart at a point `x₀ = (t₀ exp Y₀, z₀)` where no noncompact imaginary root
character of `G` is `1`, the chart identity `(t₀ exp Y₀) exp Y' = (t₀ exp Y'_𝔨) exp (Y₀ + Y'_𝔭)`
turns this formula into
`F(x₀ exp~ Y') = c · (z₀ e^{ρ_Φ(Y')} e^{−ρ(Y₀ + Y'_𝔭)} / (w₀ e^{ρ_S(Y'_𝔨)})) ·
  E((t₀, w₀) exp~ Y'_𝔨, Y₀ + Y'_𝔭)`
at the regular points of the chart, and the right side is smooth on the open set of the chart
where no noncompact imaginary root character is `1` (`exists_localModel_of_levi`).
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Topology
open Filter Set MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

open RealReductiveGroup

/-- A linear map out of a finite-dimensional normed space is smooth. -/
private theorem contDiff_linearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    ContDiff ℝ ∞ f :=
  (LinearMap.toContinuousLinearMap f).contDiff

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- **Local models from the Levi reduction.** If `F` is given at the regular points by the
formula `F(h, z) = c · (z e^{−ρ(Y)} / w) · E((t, w), Y)` of the Levi reduction, for every
decomposition `h = t · exp Y`, and the family `E` is jointly smooth at the points where no
noncompact imaginary root character of `L` is `1`, then at every point `x₀` where no
noncompact imaginary root character of `G` is `1` there is an open neighbourhood `Ω` of `0` in
the exponential chart and a function smooth on `Ω` that agrees with `Y ↦ F (x₀ · exp~ Y)` at
the regular points of `Ω`. -/
theorem exists_localModel_of_levi (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    {F : R.rhoCover 𝔥 Φ → ℂ} (c : ℂ)
    (E : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) →
      P.splitZeroPart → ℂ)
    (hE : ∀ y ∈ P.leviGroup.rhoCoverNoncompactRegularSet (P.leviCartan 𝔥)
        (P.fullLeviPositiveSystem Φ), ∀ a₀ : P.splitZeroPart,
      ContDiffAt ℝ ∞
        (fun p : P.leviGroup.cartanZeroLieAlgebra (P.leviCartan 𝔥) × P.splitZeroPart =>
          P.leviGroup.rhoCoverExtend (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)
            (fun y => E y p.2)
            (P.leviGroup.rhoCoverCurve (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)
              (y : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) × ℂˣ) p.1)) (0, a₀))
    (hF : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ,
      ∀ (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (Y : P.splitZeroPart),
        ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
            R.zeroGroup) = (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) :
              R.zeroGroup) →
      ∀ (w : ℂˣ) (hw : (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥)
          (P.fullLeviPositiveSystem Φ)),
        F x = c * (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) *
            (Real.exp (-P.rho (Y : P.splitPart)) : ℂ) / (w : ℂ)) * E ⟨(t, w), hw⟩ Y)
    (x₀ : R.rhoCover 𝔥 Φ) (hx₀ : x₀ ∈ R.rhoCoverNoncompactRegularSet 𝔥 Φ) :
    ∃ Ω : Set (R.cartanZeroLieAlgebra 𝔥), IsOpen Ω ∧ (0 : _) ∈ Ω ∧
      ∃ g : R.cartanZeroLieAlgebra 𝔥 → ℂ, ContDiffOn ℝ ∞ g Ω ∧
        ∀ Y ∈ Ω, x₀ * R.rhoCoverExp hR h𝔥 hΦ Y ∈ R.rhoCoverRegularSet 𝔥 Φ →
          F (x₀ * R.rhoCoverExp hR h𝔥 hΦ Y) = g Y := by
  classical
  have hRL : P.leviGroup.IsConnectedRealPoints :=
    P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR
  have hB : P.leviGroup.IsThetaStableCartan (P.leviCartan 𝔥) :=
    (P.leviCartan_isElliptic h𝔥 hSplit).1
  have hS : P.leviGroup.IsCartanPositiveSystem (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) :=
    P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit zeroLeviLieAlgebraStatement hΦ
  obtain ⟨t₀, Y₀, he₀⟩ := P.exists_leviZeroToSlice_mul_splitZeroExp h𝔥 hSplit hR
    (x₀ : R.cartanSubgroup 𝔥 × ℂˣ).1
  obtain ⟨w₀, hw₀⟩ : ∃ w : ℂˣ,
      (t₀, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      ((P.leviGroup.rhoSquareCharacter (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) t₀ :
        ℂˣ) : ℂ) (n := 2) (by norm_num)
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h := hz.symm
      rw [zero_pow two_ne_zero] at h
      exact Units.ne_zero _ h
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  let y₀ : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) := ⟨(t₀, w₀), hw₀⟩
  let kp := P.cartanCompactProj h𝔥 hSplit
  let lev : R.cartanZeroLieAlgebra 𝔥 →
      P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) :=
    fun Y' => y₀ * P.leviGroup.rhoCoverExp hRL hB hS (kp Y')
  let spl : R.cartanZeroLieAlgebra 𝔥 → P.splitZeroPart :=
    fun Y' => Y₀ + P.cartanSplitProj h𝔥 hSplit Y'
  have he : ∀ Y', ((P.leviZeroToSlice
      (((lev Y' : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)) :
        P.leviGroup.cartanSubgroup (P.leviCartan 𝔥) × ℂˣ).1 : P.leviGroup.zeroGroup) *
        P.splitZeroExp (spl Y') : P.leviSlice) : R.zeroGroup) =
      (((x₀ * R.rhoCoverExp hR h𝔥 hΦ Y' : R.rhoCover 𝔥 Φ) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) := by
    intro Y'
    have h1 := P.leviChart_mul_cartanZeroExp h𝔥 hSplit (t₀ : P.leviGroup.zeroGroup) Y₀ Y'
    rw [he₀] at h1
    exact h1.symm
  have hreg : ∀ Y' ∈ chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥),
      lev Y' ∈ P.leviGroup.rhoCoverNoncompactRegularSet (P.leviCartan 𝔥)
        (P.fullLeviPositiveSystem Φ) := by
    intro Y' hY'
    have hx : x₀ * R.rhoCoverExp hR h𝔥 hΦ Y' ∈ R.rhoCoverNoncompactRegularSet 𝔥 Φ :=
      (mul_rhoCoverExp_mem_iff hR h𝔥 hΦ x₀ _ Y').2 hY'
    exact P.mem_leviRhoCoverNoncompactRegularSet h𝔥 hSplit hR hx (he Y') (lev Y').2
  let A : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] ℂ :=
    R.rhoFunctional 𝔥 Φ ∘ₗ R.cartanZeroToCartan 𝔥
  let A' : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] ℂ :=
    P.leviGroup.rhoFunctional (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) ∘ₗ
      P.leviGroup.cartanZeroToCartan (P.leviCartan 𝔥) ∘ₗ kp
  refine ⟨chartRegular x₀ (R.IsNoncompactImaginaryCartanRoot 𝔥), isOpen_chartRegular x₀ _, ?_,
    fun Y' => c * ((((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) * Complex.exp (A Y')) *
      (Real.exp (-P.rho (spl Y' : P.splitPart)) : ℂ) / ((w₀ : ℂ) * Complex.exp (A' Y'))) *
      E (lev Y') (spl Y'), ?_, ?_⟩
  · refine (mul_rhoCoverExp_mem_iff hR h𝔥 hΦ x₀ _ 0).1 ?_
    rw [rhoCoverExp_zero hR h𝔥 hΦ, mul_one]
    exact hx₀
  · intro Y' hY'
    apply ContDiffAt.contDiffWithinAt
    have hspl : ContDiff ℝ ∞ spl := contDiff_const.add (contDiff_linearMap _)
    have hpre : ContDiff ℝ ∞ fun Y' : R.cartanZeroLieAlgebra 𝔥 =>
        c * ((((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) * Complex.exp (A Y')) *
          (Real.exp (-P.rho (spl Y' : P.splitPart)) : ℂ) / ((w₀ : ℂ) * Complex.exp (A' Y'))) := by
      have hden : ContDiff ℝ ∞ fun Y' : R.cartanZeroLieAlgebra 𝔥 =>
          (w₀ : ℂ) * Complex.exp (A' Y') :=
        contDiff_const.mul (contDiff_linearMap A').cexp
      have hinv := hden.inv fun Y'' => mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)
      have hnum : ContDiff ℝ ∞ fun Y' : R.cartanZeroLieAlgebra 𝔥 =>
          (((x₀ : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) * Complex.exp (A Y')) *
            (Real.exp (-P.rho (spl Y' : P.splitPart)) : ℂ) := by
        refine (contDiff_const.mul (contDiff_linearMap A).cexp).mul ?_
        refine Complex.ofRealCLM.contDiff.comp ?_
        have hrho : (fun Y' : R.cartanZeroLieAlgebra 𝔥 => P.rho (spl Y' : P.splitPart)) =
            fun Y' => P.rho (Y₀ : P.splitPart) +
              (P.rho ∘ₗ P.splitZeroPart.subtype ∘ₗ P.cartanSplitProj h𝔥 hSplit) Y' := by
          funext Y'
          simp [spl, map_add]
        have hrho' : ContDiff ℝ ∞ fun Y' : R.cartanZeroLieAlgebra 𝔥 =>
            P.rho (spl Y' : P.splitPart) := by
          rw [hrho]
          exact contDiff_const.add (contDiff_linearMap _)
        exact hrho'.neg.exp
      simp only [div_eq_mul_inv]
      exact contDiff_const.mul (hnum.mul hinv)
    refine hpre.contDiffAt.mul ?_
    have h1 := contDiffAt_mul_rhoCoverExp_prod hRL hB hS hE y₀ (hreg Y' hY') (spl Y')
    exact h1.comp Y' ((contDiff_linearMap kp).prodMk hspl).contDiffAt
  · intro Y' _ hx
    rw [hF _ hx _ (spl Y') (he Y') _ (lev Y').2]
    rfl

/-- **Smoothness across the walls of the compact imaginary roots, from the Levi reduction.**
Let `P` be a parabolic pair with split component `𝔥 ∩ 𝔭` and `Φ` a positive system adapted to
`P`. Given integrability of the regular orbital weight, the joint smooth extension
of parametrized invariant integrals on compact Cartan
subgroups (`ParametricCompactCartanInvariantIntegralStatement`), the continuity of the
constant term (`ConstantTermContinuityStatement`) and the reduction to the Levi factor
(`InvariantIntegralLeviReductionStatement`), the invariant integral `F_f` of a Schwartz
function extends from the regular set to a function smooth on the set where no noncompact
imaginary root character is `1`. -/
theorem exists_noncompactRegular_smooth_of_levi
    (h0 : RegularOrbitalWeightIntegrableStatement R)
    (h1' : ParametricCompactCartanInvariantIntegralStatement.{u, v})
    (h2i : ConstantTermContinuityStatement.{u, v})
    (h2ii : InvariantIntegralLeviReductionStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    {f : R.zeroGroup → ℂ} (hf : R.schwartzSpace d f) :
    ∃ E : R.rhoCover 𝔥 Φ → ℂ,
      R.IsRhoCoverSmoothOn 𝔥 Φ (R.rhoCoverNoncompactRegularSet 𝔥 Φ) E ∧
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, E x = R.invariantIntegral 𝔥 Φ ν f x := by
  classical
  have hRL : P.leviGroup.IsConnectedRealPoints :=
    P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR
  have hBe := P.leviCartan_isElliptic h𝔥 hSplit
  have hS : P.leviGroup.IsCartanPositiveSystem (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) :=
    P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit zeroLeviLieAlgebraStatement hΦ
  obtain ⟨dL⟩ := P.leviGroup.nonempty_iwasawaCoordinates
  have : LocallyCompactSpace P.leviGroup.zeroGroup := P.leviGroup.locallyCompactSpace_zeroGroup
  let μL : Measure P.leviGroup.zeroGroup := Measure.haar
  obtain ⟨μT, _, _, νL, hcL⟩ := exists_isCompatible_cartanSubgroup hRL hBe.1 μL
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  have : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  have : LocallyCompactSpace G := R.locallyCompactSpace
  have hN : IsClosed (P.nilradicalSubgroup : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  have : LocallyCompactSpace P.nilradicalSubgroup := hN.locallyCompactSpace
  let μN : Measure P.nilradicalSubgroup := Measure.haar
  obtain ⟨c, -, hcF⟩ := h2ii 𝔸 G R 𝔥 h𝔥 P hSplit Φ hΦ hadapt μ μH ν hc μL μT νL hcL μN
  obtain ⟨hu1, hu2, hu3⟩ := P.constantTerm_family_hypotheses h2i d dL μN hf
  obtain ⟨EL, hELs, hELe⟩ := (h1' 𝔸 P.leviSubgroup P.leviGroup hRL (P.leviCartan 𝔥) hBe
    (P.fullLeviPositiveSystem Φ) hS dL μL μT νL hcL).2.2 P.splitZeroPart _ hu1 hu2 hu3
  have hELe0 : ∀ y ∈ P.leviGroup.rhoCoverRegularSet (P.leviCartan 𝔥)
      (P.fullLeviPositiveSystem Φ), ∀ a : P.splitZeroPart,
      EL y a = P.leviGroup.invariantIntegral (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) νL
        (fun m : P.leviGroup.zeroGroup =>
          P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp a))
        y := by
    intro y hy a
    simpa only [iteratedFDeriv_zero_apply] using hELe y hy 0 Fin.elim0 a
  have hF : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ,
      ∀ (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (Y : P.splitZeroPart),
        ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
            R.zeroGroup) = (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) :
              R.zeroGroup) →
      ∀ (w : ℂˣ) (hw : (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥)
          (P.fullLeviPositiveSystem Φ)),
        R.invariantIntegral 𝔥 Φ ν f x = (c : ℂ) * (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) *
            (Real.exp (-P.rho (Y : P.splitPart)) : ℂ) / (w : ℂ)) * EL ⟨(t, w), hw⟩ Y := by
    intro x hx t Y he w hw
    have hfc := continuous_of_isSmoothOnZeroGroup (connectedRealPointsInnerType _ _ R hR) hf.1
    have hint := integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet hR h0 h𝔥 hΦ
      d μ μH ν hc hf hx
    rw [(hcF f hfc x hx hint t Y he).2 w hw,
      hELe0 _ (P.mem_leviRhoCoverRegularSet h𝔥 hSplit hR hx he hw)]
  have hU : R.rhoCoverRegularSet 𝔥 Φ ⊆ R.rhoCoverNoncompactRegularSet 𝔥 Φ :=
    fun x hx α hα _ => hx α hα
  obtain ⟨hsm, heq⟩ := regularExtension_of_localModel hR h𝔥 hΦ hU
    (fun x₀ hx₀ => P.exists_localModel_of_levi hR h𝔥 hSplit hΦ (c : ℂ) EL hELs hF x₀ hx₀)
  exact ⟨_, hsm, heq⟩

end ParabolicPair

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- **Smoothness of the invariant integral across the walls of the compact imaginary roots**
(Wallach 1988, 7.4.10, printed pp. 249–250; Bouaziz 1994, 3.3.1), from the Levi reduction:
for a θ-stable Cartan subalgebra `𝔥` and any positive system `P`, the invariant integral of a
Schwartz function extends from the regular set to a function smooth on the set where no
noncompact imaginary root character is `1`. The parabolic pair with split component `𝔥 ∩ 𝔭`
and a positive system adapted to it come from a split-regular element of `𝔥 ∩ 𝔭`; the result
for that positive system is transferred to `P`. -/
theorem exists_noncompactRegular_smooth_invariantIntegral
    (h0 : RegularOrbitalWeightIntegrableStatement R)
    (h1' : ParametricCompactCartanInvariantIntegralStatement.{u, v})
    (h2i : ConstantTermContinuityStatement.{u, v})
    (h2ii : InvariantIntegralLeviReductionStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace d f) :
    ∃ E : R.rhoCover 𝔥 P → ℂ,
      R.IsRhoCoverSmoothOn 𝔥 P (R.rhoCoverNoncompactRegularSet 𝔥 P) E ∧
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 P, E x = R.invariantIntegral 𝔥 P ν f x := by
  obtain ⟨A, hAp, hReg⟩ := exists_cartan_splitRegular h𝔥
  obtain ⟨Q, -, hQA, hQsplit⟩ := exists_cuspidalParabolic_of_cartan_splitRegular h𝔥 hAp hReg
  obtain ⟨Φ, hΦ, -, hΦA⟩ := exists_adapted_cartanPositiveSystem h𝔥 hP A hReg
  have hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((Q.regularElement : Q.splitPart) : 𝔸) → 0 < (α H₀).re := by
    intro α hα hni H₀ hH₀
    have h : H₀ = A := Subtype.ext (Subtype.ext (hH₀.trans hQA))
    rw [h]
    exact hΦA α hα hni
  exact exists_isRhoCoverSmoothOn_transfer hR h𝔥 hΦ hP ν f
    (fun x hx => rhoCoverTransferMap_mem_rhoCoverNoncompactRegularSet h𝔥 hΦ hP hx)
    (Q.exists_noncompactRegular_smooth_of_levi h0 h1' h2i h2ii hR h𝔥 hQsplit hΦ hadapt d μ μH ν
      hc hf)

/-- The set where no imaginary root character is `1` lies in the set where no noncompact
imaginary root character is `1`. -/
theorem rhoCoverImaginaryRegularSet_subset_noncompactRegularSet (P : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    R.rhoCoverImaginaryRegularSet 𝔥 P ⊆ R.rhoCoverNoncompactRegularSet 𝔥 P :=
  fun _ hx α hα hn => hx α hα hn.1

end RealReductiveGroup

end Langlands.RealReductive

end
