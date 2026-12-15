import Langlands.Endoscopy.Parameter.OrderTransport

/-! # Cancellation of the underlying Weil epsilon value -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open Langlands.Endoscopy.LocalFactor Langlands.LocalFactor.WeilDeligne VirtualRepresentation

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {n : ℕ}
  (c : weilSubgroup F E ≃* weilSubgroup F E)
  (hc : ∀ w, normCharacter F E (c w) = normCharacter F E w)

theorem quotientValue_conjugate (A : Pair.{u,v} F E) (Φ : GeometricFrobenius F E) (z : ℂ) :
    quotientValue F E (conjugatePair F E c hc A) Φ z = quotientValue F E A Φ z := by
  have hi : (inertia F E).comap c.toMonoidHom = inertia F E := by
    ext g
    change baseDegree F E (c g) = 1 ↔ baseDegree F E g = 1
    rw [degree_eq_of_normCharacter_eq F E (hc g)]
  have hr := Transport.quotientCorrectionValue_restrict c A (inertia F E) Φ.val
    (spectralParameter (residueCardinality F E) (residueCardinality_pos F E) z)
  simp only [hi] at hr
  exact hr.trans (quotientValue_eq_of_frobenius F E A Φ ⟨c Φ.val, (hc Φ.val).trans Φ.property⟩ z)

variable (φ φ' : LRep nonarchimedean (weilSubgroup F E) n)

/-- The factor left in modified gamma after removing the epsilon value of the underlying
Weil representation. This retains the determinant correction for monodromy. -/
def monodromyFactor : ℂ → ℂ :=
  let A := artinFactorPair.{u,v} F E φ
  let Φ := parameterFrobenius F E
  arthurGamma (pairL F E A Φ) (fun z => quotientValue F E A Φ z)

include hc in
theorem monodromyFactor_conjugate (h : ∀ w d, φ'.val (w,d) = φ.val (c w,d)) :
    monodromyFactor.{u,v} F E φ' = monodromyFactor.{u,v} F E φ := by
  let f := artinConjugateEquiv.{u,v} F E c hc φ φ' h
  unfold monodromyFactor
  apply congrArg₂ arthurGamma
  · rw [pairL_eq_of_equiv F E f, pairL_conjugate]
  · funext z
    rw [quotientValue_eq_of_equiv F E f, quotientValue_conjugate]

theorem monodromyFactor_congr (g : ComplexGL n) (hg : ∀ t, g * φ.val t = φ'.val t * g) :
    monodromyFactor.{u,v} F E φ = monodromyFactor.{u,v} F E φ' := by
  let f := artinFactorEquiv.{u,v} F E φ φ' g hg
  unfold monodromyFactor
  apply congrArg₂ arthurGamma
  · exact pairL_eq_of_equiv F E f _
  · funext z
    rw [quotientValue_eq_of_equiv F E f]

variable (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

theorem normalizedGamma_factor (z : ℂ) :
    let t := normalizedSystem.{u,v} F
    normalizedGamma.{u,v} F E φ ψ μ z =
      (conditionalDeligneValue F t.val.1 t.val.2 t.property E ψ μ
        (underlyingClass F E (artinFactorPair.{u,v} F E φ) (artinFactorPair_continuous F E φ)) z : ℂ) *
      monodromyFactor.{u,v} F E φ z := by
  simp only [normalizedGamma, parameterGamma, modifiedGamma, arthurGamma, monodromyFactor,
    conditionalEpsilonValue, Units.val_mul, mul_assoc, mul_div_assoc]

/-- Intertwining the infinitesimal parameters cancels the common epsilon value at every
argument, without requiring nonvanishing of either chosen L-function representative. -/
theorem normalizedGamma_div (g : ComplexGL n)
    (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E φ' w * g) (z : ℂ) :
    normalizedGamma.{u,v} F E φ ψ μ z / normalizedGamma.{u,v} F E φ' ψ μ z =
      monodromyFactor.{u,v} F E φ z / monodromyFactor.{u,v} F E φ' z := by
  have he : underlyingClass F E (artinFactorPair.{u,v} F E φ) (artinFactorPair_continuous F E φ) =
      underlyingClass F E (artinFactorPair.{u,v} F E φ') (artinFactorPair_continuous F E φ') :=
    ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _ (artinFactorWeilEquiv F E φ φ' g hg)
  rw [normalizedGamma_factor, normalizedGamma_factor, he, mul_div_mul_left _ _ (Units.ne_zero _)]

theorem monodromyFactor_reindex {m : ℕ} (ψ : LRep nonarchimedean (weilSubgroup F E) m) (e : Fin m ≃ Fin n)
    (he : ∀ t i j, (ψ.val t).val i j = (φ.val t).val (e i) (e j)) :
    monodromyFactor.{u,v} F E ψ = monodromyFactor.{u,v} F E φ := by
  have h : m = n := Fin.equiv_iff_eq.mp ⟨e⟩
  subst m
  let g : ComplexGL n := Units.map Matrix.permMatrixHom (toUnits (e : Equiv.Perm (Fin n)))
  apply monodromyFactor_congr F E ψ φ g
  intro t
  apply Units.ext
  change e.symm.toPEquiv.toMatrix * (ψ.val t).val = (φ.val t).val * e.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [he]

include hc in
theorem artinLambda_conjugate (h : ∀ w d, φ'.val (w,d) = φ.val (c w,d))
    (w : weilSubgroup F E) : artinLambda F E φ' w = artinLambda F E φ (c w) := by
  have hw : (geometricNorm F E).norm (c w) = (geometricNorm F E).norm w := by
    apply Complex.ofReal_injective
    rw [← geometricNorm_spec, ← geometricNorm_spec]
    exact congrArg Units.val (hc w)
  have hd : (geometricNorm F E).diagonal (c w) = (geometricNorm F E).diagonal w := by
    have he : (geometricNorm F E).half (c w) = (geometricNorm F E).half w :=
      congrArg Real.sqrt hw
    apply Subtype.ext
    have hdg (g : weilSubgroup F E) : ((geometricNorm F E).diagonal g).val =
        !![((geometricNorm F E).half g : ℂ), 0; 0, ((geometricNorm F E).half g : ℂ)⁻¹] :=
      Matrix.SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr ((geometricNorm F E).positive g)).ne')
    rw [hdg, hdg, he]
  have ha : (artinNorm F E).diagonal (c w) = (artinNorm F E).diagonal w := by
    apply mul_right_cancel (b := normReversal)
    rw [← normReversal_diagonal, ← normReversal_diagonal, hd]
  change φ'.val (w, (artinNorm F E).diagonal w) = φ.val (c w, (artinNorm F E).diagonal (c w))
  rw [ha, h]

include hc in
/-- Simultaneous Weil precomposition preserves the ratio when the two infinitesimal
parameters are equivalent. The additive character and measure need not be transported. -/
theorem normalizedGamma_div_conjugate (ρ ρ' : LRep nonarchimedean (weilSubgroup F E) n)
    (hρ : ∀ w d, ρ.val (w,d) = φ.val (c w,d))
    (hρ' : ∀ w d, ρ'.val (w,d) = φ'.val (c w,d))
    (g : ComplexGL n) (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E φ' w * g)
    (z : ℂ) :
    normalizedGamma.{u,v} F E ρ ψ μ z / normalizedGamma.{u,v} F E ρ' ψ μ z =
    normalizedGamma.{u,v} F E φ ψ μ z / normalizedGamma.{u,v} F E φ' ψ μ z := by
  have hr (w) : g * artinLambda F E ρ w = artinLambda F E ρ' w * g := by
    rw [artinLambda_conjugate F E c hc φ ρ hρ, artinLambda_conjugate F E c hc φ' ρ' hρ', hg]
  rw [normalizedGamma_div F E ρ ρ' ψ μ g hr, normalizedGamma_div F E φ φ' ψ μ g hg,
    monodromyFactor_conjugate F E c hc φ ρ hρ, monodromyFactor_conjugate F E c hc φ' ρ' hρ']

end Langlands.Endoscopy.Parameter
