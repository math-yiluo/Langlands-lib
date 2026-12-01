import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement
import Langlands.LocalField.Normalization.Proof

/-! # The comparison of gamma factors on `Ω` from the comparison of zeta quotients

The module proves that `DivisionOutsideComponentsZetaComparisonStatement` implies
`DivisionOutsideComponentsGammaComparisonStatement`
(`divisionOutsideComponentsGammaComparison_of_zetaComparison`). The proposition
`DivisionOutsideComponentsGammaComparisonReductionStatement` states this implication, and
`divisionOutsideComponentsGammaComparisonReduction` proves it.

If a nonzero rational function `R` of `q^(-s)` and a rational function `R'` satisfy the gamma
functional equation `R'(q^(-(1 - s))) = γ(q^(-s)) R(q^(-s))` (with scalar `1`), then for all large
real `t` the value `γ(q^(-t))` is the quotient `R'(q^(-(1 - t))) / R(q^(-t))`
(`GammaFunctionalEquation.eventually_eval_eq_div`): the finitely many real `t` at which `R`
vanishes or one of the three denominators vanishes are eventually avoided. A local gamma factor
`gam` of a summand `T` at a finite place `w` (`IsMemberGammaFactor`) comes with an additive Haar
measure for which it satisfies this functional equation for every pair of continued zeta integrals
of `T` at `w`; so `gam(q_w^(-t))` is eventually the zeta quotient of any such pair with nonzero
continuation (`IsMemberGammaFactor.exists_eventually_eval_eq_div`). Choosing these measures at the
places of `Ω` (and `0` elsewhere) gives a family of measures indexed by all finite places
(`exists_placeMeasures_eventually_eval_eq_div`). Applying the zeta comparison to these families for
`T` and for `T₁` and replacing each zeta quotient by the corresponding gamma factor gives the
comparison of the products of gamma factors. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.RankinSelberg

open Polynomial

/-- A finite set of real numbers is eventually avoided along `atTop`. -/
theorem eventually_atTop_not_mem_of_finite {S : Set ℝ} (hS : S.Finite) :
    ∀ᶠ t : ℝ in Filter.atTop, t ∉ S := by
  obtain ⟨M, hM⟩ := hS.bddAbove
  filter_upwards [Filter.eventually_gt_atTop M] with t ht hmem
  exact absurd (hM hmem) (not_le.mpr ht)

/-- If `G` is the gamma factor of one functional equation with scalar `1` and nonzero
continuation `R`, then for all large real `t` its value at `q^(-t)` is the quotient of the
dual continuation at `q^(-(1 - t))` by the continuation at `q^(-t)`. -/
theorem GammaFunctionalEquation.eventually_eval_eq_div {q : ℕ} (hq : 1 < q)
    {G R Rdual : RatFunc ℂ} (hR : R ≠ 0) (h : GammaFunctionalEquation q 1 0 G R Rdual) :
    ∀ᶠ t : ℝ in Filter.atTop,
      G.eval (RingHom.id ℂ) (spectralPoint q t) =
        Rdual.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ))) /
          R.eval (RingHom.id ℂ) (spectralPoint q t) := by
  have hnum : R.num ≠ 0 := RatFunc.num_ne_zero hR
  have hbad : ({t : ℝ | R.denom.eval (spectralPoint q t) = 0} ∪
      {t | R.num.eval (spectralPoint q t) = 0} ∪
      {t | G.denom.eval (spectralPoint q t) = 0} ∪
      {t | Rdual.denom.eval (spectralPoint q (1 - (t : ℂ))) = 0}).Finite :=
    (((finite_spectralPoint_roots hq (RatFunc.denom_ne_zero R)).union
      (finite_spectralPoint_roots hq hnum)).union
      (finite_spectralPoint_roots hq (RatFunc.denom_ne_zero G))).union
      (finite_reflected_spectralPoint_roots hq (RatFunc.denom_ne_zero Rdual))
  filter_upwards [eventually_atTop_not_mem_of_finite hbad] with t ht
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨⟨⟨hden, hnum0⟩, hG⟩, hdual⟩ := ht
  have hReval : RatFunc.eval (RingHom.id ℂ) (spectralPoint q t) R ≠ 0 := by
    simpa only [RatFunc.eval, eval₂_id] using div_ne_zero hnum0 hden
  have key := h t hden hdual hG
  simp only [Units.val_one, pow_zero, one_mul] at key
  rw [key, mul_div_assoc, div_self hReval, mul_one]

end Langlands.RankinSelberg

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.RankinSelberg

-- The statements used here write the proof of `Module.Free E A` inside `Module.finBasis E A` in
-- different but equal ways. Keeping the unit group scheme opaque lets unification compare the
-- bases (equal by proof irrelevance) instead of unfolding the scheme; the instances below replace
-- the ones found through the unfolding.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionGammaUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionGammaUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

section Place

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]
  (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))

/-- A local gamma factor `gam` of `T` at the finite place `w` has an additive Haar measure on
`E_w ⊗[E] A` such that, for every pair `R`, `R'` of continued zeta integrals of `T` at `w` for
this measure with `R ≠ 0`, the value `gam(q_w^(-t))` is `R'(q_w^(-(1 - t))) / R(q_w^(-t))` for
all large real `t`. -/
theorem IsMemberGammaFactor.exists_eventually_eval_eq_div {w : Langlands.Global.FinitePlace E}
    {ψ : UnitaryAdditiveCharacter (FiniteCompletion E w)} {n : ℕ}
    {T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    {gam : RatFunc ℂ} (hgam : IsMemberGammaFactor hG' w ψ n T gam) :
    ∃ meas : @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w),
      IsPlaceAddHaarMeasure w meas ∧
      ∀ R R' : RatFunc ℂ, R ≠ 0 → IsMemberZetaPair hG' w ψ n T meas R R' →
        ∀ᶠ t : ℝ in Filter.atTop,
          gam.eval (RingHom.id ℂ)
              (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
            R'.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
                  (1 - (t : ℂ))) /
              R.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) := by
  obtain ⟨meas, hHaar, hG⟩ := hgam
  refine ⟨meas, hHaar, fun R R' hR hpair => ?_⟩
  obtain ⟨Φ, f, hf, h1, h2⟩ := hpair
  exact GammaFunctionalEquation.eventually_eval_eq_div
    (CompletionPadic.topologicalData w).residueCardinality_gt_one hR (hG Φ f hf R R' h1 h2)

/-- Local gamma factors `gam w` of `T` at the places `w ∈ Ω` give a family of measures `meas w`,
additive Haar measures at the places of `Ω`, such that at every `w ∈ Ω` the value
`gam w (q_w^(-t))` is eventually the zeta quotient `R'(q_w^(-(1 - t))) / R(q_w^(-t))` of any pair
`R`, `R'` of continued zeta integrals of `T` at `w` for `meas w` with `R ≠ 0`. Outside `Ω` the
measures are `0`. -/
theorem exists_placeMeasures_eventually_eval_eq_div (Ω : Finset (Langlands.Global.FinitePlace E))
    (ψ : ∀ w : Langlands.Global.FinitePlace E, UnitaryAdditiveCharacter (FiniteCompletion E w))
    (n : ℕ)
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (gam : Langlands.Global.FinitePlace E → RatFunc ℂ)
    (hgam : ∀ w ∈ Ω, IsMemberGammaFactor hG' w (ψ w) n T (gam w)) :
    ∃ meas : ∀ w : Langlands.Global.FinitePlace E,
        @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w),
      (∀ w ∈ Ω, IsPlaceAddHaarMeasure w (meas w)) ∧
      ∀ w ∈ Ω, ∀ R R' : RatFunc ℂ, R ≠ 0 → IsMemberZetaPair hG' w (ψ w) n T (meas w) R R' →
        ∀ᶠ t : ℝ in Filter.atTop,
          (gam w).eval (RingHom.id ℂ)
              (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
            R'.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
                  (1 - (t : ℂ))) /
              R.eval (RingHom.id ℂ)
                (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) := by
  classical
  choose m hm hev using fun w (hw : w ∈ Ω) =>
    IsMemberGammaFactor.exists_eventually_eval_eq_div hG' (hgam w hw)
  refine ⟨fun w => if hw : w ∈ Ω then m w hw else 0, fun w hw => ?_,
    fun w hw R R' hR hpair => ?_⟩
  · dsimp only
    rw [dite_eq_left hw]
    exact hm w hw
  · dsimp only at hpair
    rw [dite_eq_left hw] at hpair
    exact hev w hw R R' hR hpair

end Place

/-- **The comparison of zeta quotients on `Ω` implies the comparison of gamma factors on `Ω`.**
Given the nonzero local gamma factors `gam w` of `T` and `gam₁ w` of `T₁` at the places `w ∈ Ω`,
choose for them families of additive Haar measures for which they satisfy the local functional
equations (`exists_placeMeasures_eventually_eval_eq_div`), apply
`DivisionOutsideComponentsZetaComparisonStatement` to these measures, and replace each local zeta
quotient in the resulting identity by the gamma factor it eventually equals. -/
theorem divisionOutsideComponentsGammaComparison_of_zetaComparison
    (h : DivisionOutsideComponentsZetaComparisonStatement) :
    DivisionOutsideComponentsGammaComparisonStatement := by
  intro E _ _ r A _ _ _ hcen hrank hdiv hG' Ω s χ H _ _ _ σ hσ ψ T T₁ gam gam₁ hT hT₁
    hgam hgam₁
  have hm₀ := exists_placeMeasures_eventually_eval_eq_div hG' Ω ψ (r + 1) T gam
    fun w hw => (hgam w hw).2
  have hm₁ := exists_placeMeasures_eventually_eval_eq_div hG' Ω ψ (r + 1) T₁ gam₁
    fun w hw => (hgam₁ w hw).2
  obtain ⟨m₀, hH₀, hev₀⟩ := hm₀
  obtain ⟨m₁, hH₁, hev₁⟩ := hm₁
  have hzeta := h E r A hcen hrank hdiv hG' Ω s χ H σ hσ ψ T T₁ m₀ m₁ hT hT₁ hH₀ hH₁
  obtain ⟨R, R', R₁, R₁', c, hc, hR, hR₁, hprod⟩ := hzeta
  refine ⟨c, hc, ?_⟩
  have hall : ∀ᶠ t : ℝ in Filter.atTop, ∀ w ∈ Ω,
      (gam w).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
        (R' w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
              (1 - (t : ℂ))) /
          (R w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) ∧
      (gam₁ w).eval (RingHom.id ℂ)
          (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) =
        (R₁' w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality
              (1 - (t : ℂ))) /
          (R₁ w).eval (RingHom.id ℂ)
            (spectralPoint (CompletionPadic.topologicalData w).residueCardinality t) := by
    rw [Filter.eventually_all_finset]
    intro w hw
    exact (hev₀ w hw (R w) (R' w) (hR w hw).1 (hR w hw).2).and
      (hev₁ w hw (R₁ w) (R₁' w) (hR₁ w hw).1 (hR₁ w hw).2)
  filter_upwards [hall, hprod] with t ht hprodt
  rw [Finset.prod_congr rfl fun w hw => (ht w hw).1,
    Finset.prod_congr rfl fun w hw => (ht w hw).2]
  exact hprodt

/-- **The reduction of the comparison of gamma factors on `Ω` to the comparison of zeta
quotients**, as a proposition: `DivisionOutsideComponentsZetaComparisonStatement` implies
`DivisionOutsideComponentsGammaComparisonStatement`. It is proved by
`divisionOutsideComponentsGammaComparisonReduction`. -/
def DivisionOutsideComponentsGammaComparisonReductionStatement : Prop :=
  DivisionOutsideComponentsZetaComparisonStatement →
    DivisionOutsideComponentsGammaComparisonStatement

/-- `DivisionOutsideComponentsGammaComparisonReductionStatement` holds, by
`divisionOutsideComponentsGammaComparison_of_zetaComparison`. -/
theorem divisionOutsideComponentsGammaComparisonReduction :
    DivisionOutsideComponentsGammaComparisonReductionStatement :=
  divisionOutsideComponentsGammaComparison_of_zetaComparison

end Langlands.Automorphic.DivisionHeckeClass
