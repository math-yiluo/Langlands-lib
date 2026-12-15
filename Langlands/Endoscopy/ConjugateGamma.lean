import Langlands.Endoscopy.MonodromyGamma
import Langlands.LocalFactor.WeilDeligneTransport

/-! # Conjugation and the modified gamma quotient for Weil–Deligne pairs -/

noncomputable section
open Filter Topology
open Langlands.LocalFactor Langlands.LocalFactor.WeilDeligne
namespace Langlands.Endoscopy.LocalFactor

universe u v
open CommonClosure CommonClosureSpectral CommonClosureWeilDeligne CommonClosureGammaAnalytic
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
  (c : weilSubgroup F E ≃* weilSubgroup F E)
  (hc : ∀ g, normCharacter F E (c g) = normCharacter F E g)

/-- Precompose the Weil action by a norm-preserving automorphism, retaining
monodromy and the original norm character. -/
def conjugatePair (A : Pair.{u,v} F E) : Pair.{u,v} F E where
  toFiniteRepresentation := FiniteRepresentation.restrict c.toMonoidHom A.toFiniteRepresentation
  monodromy := A.monodromy
  nilpotent := A.nilpotent
  covariance g := by
    change A.representation (c g) * A.monodromy * A.representation (c g⁻¹) =
      (normCharacter F E g : ℂ) • A.monodromy
    rw [map_inv, ← hc g]
    exact A.covariance (c g)

/-- The complex representative of the local L-factor of a pair. -/
def pairL (A : Pair.{u,v} F E) (Φ : GeometricFrobenius F E) : ℂ → ℂ :=
  weilDeligneL _ (card_gt_one F E) A (inertia F E) Φ.val

theorem pairL_dual (A : Pair.{u,v} F E)
    (f : WeilDeligneRepresentation.Equiv A.dual (conjugatePair F E c hc A))
    (Φ : GeometricFrobenius F E) : pairL F E A.dual Φ = pairL F E A Φ := by
  have hi : (inertia F E).comap c.toMonoidHom = inertia F E := by
    ext g
    change baseDegree F E (c g) = 1 ↔ baseDegree F E g = 1
    rw [degree_eq_of_normCharacter_eq F E (hc g)]
  have hr := Transport.eulerPolynomial_restrict c A (inertia F E) Φ.val
  simp only [hi] at hr
  have he : WeilDeligne.eulerPolynomial A.dual (inertia F E) Φ.val =
      WeilDeligne.eulerPolynomial A (inertia F E) Φ.val := by
    rw [eulerPolynomial_eq_of_equiv (inertia F E) f]
    refine hr.trans ?_
    unfold WeilDeligne.eulerPolynomial
    have hΦ : c Φ.val * Φ.val⁻¹ ∈ inertia F E :=
      frobenius_coset F E Φ ⟨c Φ.val, (hc Φ.val).trans Φ.property⟩
    rw [kernelOperator_eq_of_coset A (inertia F E) hΦ]
  unfold WeilDeligne.eulerPolynomial at he
  funext s
  simp only [pairL, weilDeligneL, spectralL, spectralReciprocal, spectralDenominator, he]

variable (e : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,v} F)
  (hε : NonabelianSystem.IsSystem F e ε) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- Arthur's modified gamma on the common closure, with the actual
quotient-corrected epsilon supplied by the system. -/
def modifiedGamma (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (Φ : GeometricFrobenius F E) : ℂ → ℂ :=
  arthurGamma (pairL F E A Φ) (fun s => conditionalEpsilonValue F e ε hε E ψ μ A hA Φ s)

/-- Weil–Deligne form of the sign comparison, conditional on the Euler
factorization and the analytic two-factor lemma. -/
theorem modifiedGamma_sign (hfactor : WDCorrectionSubquotientStatement.{0,u,max u v})
    (hsign : GammaSignStatement) (A B : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (fA : WeilDeligneRepresentation.Equiv A.dual (conjugatePair F E c hc A))
    (fB : WeilDeligneRepresentation.Equiv B.dual (conjugatePair F E c hc B))
    (f : FiniteRepresentation.Equiv A.toFiniteRepresentation B.toFiniteRepresentation)
    (Φ : GeometricFrobenius F E) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      a = (-1 : ℂ) ^ ((meromorphicOrderAt (fun s => pairL F E A Φ (1 + s)) 0).untop₀ -
        (meromorphicOrderAt (fun s => pairL F E B Φ (1 + s)) 0).untop₀) ∧
      ExtendsAtZero (fun s => modifiedGamma F E e ε hε ψ μ A hA Φ s /
        modifiedGamma F E e ε hε ψ μ B hB Φ s) a := by
  refine hsign (pairL F E A Φ) (pairL F E B Φ) (pairL F E A.dual Φ) (pairL F E B.dual Φ)
    (fun s => conditionalEpsilonValue F e ε hε E ψ μ A hA Φ s)
    (fun s => conditionalEpsilonValue F e ε hε E ψ μ B hB Φ s)
    (shifted_meromorphic _ _ (card_gt_one F E) 1 0) (shifted_finiteOrder _ _ (card_gt_one F E) 1 0)
    (shifted_meromorphic _ _ (card_gt_one F E) 1 0) (shifted_finiteOrder _ _ (card_gt_one F E) 1 0)
    ?_ ?_
  · rw [pairL_dual F E c hc A fA, pairL_dual F E c hc B fB]
    exact Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  · apply Eventually.and
    · simp only [pairL, ordinaryGamma_weilDeligneL]
      exact gammaExpression_eq_of_underlyingEquiv F E e ε hε ψ μ hfactor hA hB f Φ 0
    · apply ordinaryGamma_eventually_ne_zero
      exact Eventually.of_forall fun s => (conditionalEpsilonValue F e ε hε E ψ μ A hA Φ s).ne_zero

end Langlands.Endoscopy.LocalFactor
