import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientVectors
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Nonzero cohomology from a nonzero Euler–Poincaré trace

Let `σ = harrisArchimedeanInvolution n I d`, with unitary group `U(n - 1, 1) × ∏_{i ≠ d} U(n)`
for `n ≥ 1`, and let `W` be a finite-dimensional coefficient system with irreducible
differential, split at the distinguished factor `d` as `W ≅ M ⊗ S` (`M` an irreducible
representation of the factors away from `d`, `S` its multiplicity space, a representation of the
factor at `d`). For a `(𝔤, K₀,∞)`-module `V`, the cohomology of `V ⊗ W` is that of the
one-factor pair with coefficients in `Hom_{K'}(M^*, V) ⊗ S`
(`harrisCoefficientHomCohomologyEquiv`).

This file draws the consequence used at the archimedean place of Clozel's descent: if
`Hom_{K'}(M^*, V)` is the `(𝔤, K)`-module of `K`-finite vectors of a unitary representation `P`
of the factor at `d` (`NoncompactRepresentation`) whose Euler–Poincaré characteristic with
coefficients in `S` is nonzero, then `V ⊗ W` has nonzero cohomology. With a function `f` whose
traces are a nonzero multiple of these characteristics, a nonzero trace `tr P(f)` suffices. It
also records the properties of the real-place pair of `NoncompactPlacePair` as one predicate
and applies that input to the coefficient system `S`.

See `HarrisUnitaryEulerPoincareCohomology.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.Shimura.ClozelRealPlace

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
  Langlands.Analysis.OperatorIdeals

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Traces and Euler–Poincaré characteristics -/

/-- The trace in `HasTrace` is determined by the action, the measure, the function and the
operator `B`: the integrals determine the operator. -/
theorem HasTrace.unique {X : Type*} [MeasurableSpace X] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {action : X → V →L[ℂ] V} {μ : Measure X}
    {f : X → ℂ} {B : V →L[ℂ] V} {t t' : ℂ} (h : HasTrace action μ f B t)
    (h' : HasTrace action μ f B t') : t = t' := by
  obtain ⟨T, -, hT, hTx⟩ := h
  obtain ⟨T', -, hT', hT'x⟩ := h'
  have hTT : T = T' := ContinuousLinearMap.ext fun x => (hTx x).2.trans (hT'x x).2.symm
  rw [← hT, ← hT', hTT]

variable {n : ℕ}

/-- If `tr P(f) = c · EP(P ⊗ W)` and `tr P(f) = t` with `t ≠ 0`, then `EP(P ⊗ W) ≠ 0`. -/
theorem NoncompactRepresentation.eulerPoincare_ne_zero_of_hasTrace
    {P : NoncompactRepresentation n} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ξK : Representation ℂ (noncompactInvolution n).unitary W}
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W}
    {μU : Measure (noncompactInvolution n).unitary} {f : (noncompactInvolution n).unitary → ℂ}
    {c t : ℂ} (hc : HasTrace P.action μU f 1 (c * P.eulerPoincare ξK ξ))
    (ht : HasTrace P.action μU f 1 t) (ht0 : t ≠ 0) : P.eulerPoincare ξK ξ ≠ 0 := by
  intro h
  apply ht0
  rw [← hc.unique ht, h, mul_zero]

/-- **A nonzero Euler–Poincaré characteristic gives nonzero cohomology.** If
`∑_{i ≤ 2(n - 1)} (-1)^i dim H^i(𝔤, K; P ⊗ W) ≠ 0`, then `H^i(𝔤, K; P ⊗ W) ≠ 0` for some
`i ≤ 2(n - 1)`. -/
theorem NoncompactRepresentation.exists_nontrivial_of_eulerPoincare_ne_zero
    (P : NoncompactRepresentation n) {W : Type} [AddCommGroup W] [Module ℂ W]
    {ξK : Representation ℂ (noncompactInvolution n).unitary W}
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : P.eulerPoincare ξK ξ ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial (harrisUnitaryTensorCohomology
      (noncompactFinite n P.action).toRepresentation P.lie ξK ξ i) := by
  obtain ⟨i, hi, hnt⟩ := (harrisUnitaryPair n Unit ()).exists_nontrivial_cohomology_of_sum_ne_zero
    _ _ (Finset.range (2 * (n - 1) + 1)) h
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hnt⟩

/-! ## The pair at a place of signature `(n - 1, 1)` -/

/-- The properties of a pair `(φ, f)` at a place of signature `(n - 1, 1)`, for the weight `κ`
and the coefficient system `(ξK, ξ)`, that `NoncompactPlacePair` provides: `φ` and `f` are smooth
and compactly supported and bi-finite under `U(n)` and `K = U(n - 1) × U(1)`; the twisted traces
of `φ` detect the infinitesimal character of highest weight `(-w₀κ, κ)`; `tr P(f) = c · EP(P ⊗ ξ)`
for a constant `c ≠ 0` and every `P`; `φ` and `f` are associated; and the twisted orbital
integrals of `φ` have the properties of Lemme 4.5. -/
def IsNoncompactPlaceTestPair (κ : Fin n → ℤ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ (noncompactInvolution n).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W)
    (μG : Measure (ComplexGroup n)) (μU : Measure (noncompactInvolution n).unitary)
    (φ : ComplexGroup n → ℂ) (f : (noncompactInvolution n).unitary → ℂ) : Prop :=
  IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ ∧
    IsBiFinite (compactInvolution n).unitary φ ∧
    IsTestFunction
      (fun u : (noncompactInvolution n).unitary => ((u : ComplexGroup n) : MatrixAlgebra n)) f ∧
    IsBiFinite (harrisUnitaryK n Unit ()) f ∧
    HasTwistedTracesOfWeight (noncompactInvolution n) μG (baseChangeWeight κ) φ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ P : NoncompactRepresentation n,
      HasTrace P.action μU f 1 (c * P.eulerPoincare ξK ξ)) ∧
    IsAssociated (noncompactInvolution n) μG μU φ f ∧
    HasEllipticTwistedOrbitalIntegrals (noncompactInvolution n) μG φ

/-- `NoncompactPlacePair` provides a pair with the properties `IsNoncompactPlaceTestPair`. -/
theorem NoncompactPlacePair.exists_testPair (hpair : NoncompactPlacePair n) (hn : 1 ≤ n)
    {κ : Fin n → ℤ} (hκ : StrictAnti κ) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ξK : Representation ℂ (noncompactInvolution n).unitary W}
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hirr : IsIrreducibleLieRepresentation ξ) (hhw : IsHarrisUnitaryHighestWeight ξ (fun _ => κ))
    (hdiff : IsHarrisUnitaryDifferential ξK ξ)
    (μG : Measure (ComplexGroup n)) (μU : Measure (noncompactInvolution n).unitary)
    [IsHaarMeasure μG] [IsHaarMeasure μU] :
    ∃ (φ : ComplexGroup n → ℂ) (f : (noncompactInvolution n).unitary → ℂ),
      IsNoncompactPlaceTestPair κ ξK ξ μG μU φ f :=
  hpair hn κ hκ W ξK ξ inferInstance hirr hhw hdiff μG μU inferInstance inferInstance

/-- If `f` has the trace property of a test pair for `(ξK, ξ)` and `tr P(f) = t ≠ 0`, then
`H^i(𝔤, K; P ⊗ ξ) ≠ 0` for some `i ≤ 2(n - 1)`. -/
theorem IsNoncompactPlaceTestPair.exists_nontrivial_of_hasTrace {κ : Fin n → ℤ} {W : Type}
    [AddCommGroup W] [Module ℂ W] {ξK : Representation ℂ (noncompactInvolution n).unitary W}
    {ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W} {μG : Measure (ComplexGroup n)}
    {μU : Measure (noncompactInvolution n).unitary} {φ : ComplexGroup n → ℂ}
    {f : (noncompactInvolution n).unitary → ℂ} (hpair : IsNoncompactPlaceTestPair κ ξK ξ μG μU φ f)
    (P : NoncompactRepresentation n) {t : ℂ} (ht : HasTrace P.action μU f 1 t) (ht0 : t ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial (harrisUnitaryTensorCohomology
      (noncompactFinite n P.action).toRepresentation P.lie ξK ξ i) := by
  obtain ⟨c, -, hc⟩ := hpair.2.2.2.2.2.1
  exact P.exists_nontrivial_of_eulerPoincare_ne_zero
    (P.eulerPoincare_ne_zero_of_hasTrace (hc P) ht ht0)

end Langlands.Shimura.ClozelRealPlace

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The product of the real factors -/

section Product

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (harrisUnitaryK n I d) V}
  {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
  (hGK : (harrisUnitaryPair n I d).IsGKModule ρ π)
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
  (M : Subrepresentation (harrisFactorComplementRep ξK)) (hM : IsAtom M)

include hirr hM in
/-- The real-place pair at `d` applies to the multiplicity space `S` of an irreducible
representation `M` of the factors away from `d` in `W`, with the component at `d` of the
highest weight of `ξ`. -/
theorem NoncompactPlacePair.exists_testPair_harrisFactorMultiplicity
    (hpair : NoncompactPlacePair n) (hn : 1 ≤ n) {κ : I → Fin n → ℤ} (hκd : StrictAnti (κ d))
    (hκ : IsHarrisUnitaryHighestWeight ξ κ)
    (μG : Measure (ComplexGroup n)) (μU : Measure (noncompactInvolution n).unitary)
    [IsHaarMeasure μG] [IsHaarMeasure μU] :
    ∃ (φ : ComplexGroup n → ℂ) (f : (noncompactInvolution n).unitary → ℂ),
      IsNoncompactPlaceTestPair (κ d) (harrisFactorMultiplicityK M)
        (harrisFactorMultiplicityLie M hξ) μG μU φ f :=
  hpair.exists_testPair hn hκd (harrisFactorMultiplicity_isIrreducible M hξ hirr hM)
    (harrisFactorMultiplicity_highestWeight M hξ hirr hM hκ)
    (isHarrisUnitaryDifferential_harrisFactorMultiplicity M hξ hM) μG μU

include hirr hM in
/-- **Nonzero cohomology of the product from the factor at `d`.** Let `V` be a
`(𝔤, K₀,∞)`-module and let `Hom_{K'}(M^*, V)` be identified, as a `(𝔤𝔩_n(ℂ), K₁)`-module, with
the `K₁`-finite vectors of a unitary representation `P` of `U(n - 1, 1)`. If
`EP(P ⊗ S) ≠ 0`, then `H^i(𝔤, K₀,∞; V ⊗ W) ≠ 0` for some `i ≤ 2(n - 1)`. -/
theorem exists_nontrivial_harrisUnitaryTensorCohomology_of_eulerPoincare
    (P : NoncompactRepresentation n)
    (e : coefficientIntertwiners (noncompactFinite n P.action).toRepresentation P.lie
      (harrisCoefficientHomK ρ M) (harrisCoefficientHomLie M hGK.2.2.2))
    (he : Function.Bijective e.1)
    (hEP : P.eulerPoincare (harrisFactorMultiplicityK M) (harrisFactorMultiplicityLie M hξ) ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i) := by
  obtain ⟨i, hi, hnt⟩ := P.exists_nontrivial_of_eulerPoincare_ne_zero hEP
  refine ⟨i, hi, ?_⟩
  let E := (harrisUnitaryPair n Unit ()).cohomologyEquivOfBijective
    (tensorRightCoefficientIntertwiners
      ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype)
      (harrisFactorMultiplicityLie M hξ) e)
    ((LinearEquiv.ofBijective e.1 he).rTensor (harrisFactorMultiplicity M)).bijective i
  have : Nontrivial ((harrisUnitaryPair n Unit ()).tensorCohomology (harrisCoefficientHomK ρ M)
      (harrisCoefficientHomLie M hGK.2.2.2)
      ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype)
      (harrisFactorMultiplicityLie M hξ) i) := E.injective.nontrivial
  exact (nontrivial_harrisUnitaryTensorCohomology_iff_hom hGK hξ hirr M hM i).mpr this

include hirr hM in
/-- **Nonzero cohomology of the product from a nonzero trace.** In the situation of
`exists_nontrivial_harrisUnitaryTensorCohomology_of_eulerPoincare`, let `(φ, f)` be a test pair
for the coefficient system `S` of the factor at `d`. If `tr P(f) = t ≠ 0`, then
`H^i(𝔤, K₀,∞; V ⊗ W) ≠ 0` for some `i ≤ 2(n - 1)`. -/
theorem exists_nontrivial_harrisUnitaryTensorCohomology_of_hasTrace {κ : Fin n → ℤ}
    {μG : Measure (ComplexGroup n)} {μU : Measure (noncompactInvolution n).unitary}
    {φ : ComplexGroup n → ℂ} {f : (noncompactInvolution n).unitary → ℂ}
    (hpair : IsNoncompactPlaceTestPair κ (harrisFactorMultiplicityK M)
      (harrisFactorMultiplicityLie M hξ) μG μU φ f)
    (P : NoncompactRepresentation n)
    (e : coefficientIntertwiners (noncompactFinite n P.action).toRepresentation P.lie
      (harrisCoefficientHomK ρ M) (harrisCoefficientHomLie M hGK.2.2.2))
    (he : Function.Bijective e.1) {t : ℂ} (ht : HasTrace P.action μU f 1 t) (ht0 : t ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i) := by
  obtain ⟨c, -, hc⟩ := hpair.2.2.2.2.2.1
  exact exists_nontrivial_harrisUnitaryTensorCohomology_of_eulerPoincare hGK hξ hirr M hM P e he
    (P.eulerPoincare_ne_zero_of_hasTrace (hc P) ht ht0)

end Product

end Langlands.Shimura
