import Langlands.Endoscopy.Parameter.GammaProduct

/-! # Descent of modified gamma factors and L-orders to GL parameter classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}
  (φ φ' : LRep nonarchimedean (weilSubgroup F E) N)

/-- The intertwiner on the entire Langlands group induces an equivalence including monodromy. -/
def artinFactorEquiv (g : ComplexGL N) (hg : ∀ x, g * φ.val x = φ'.val x * g) :
    WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E φ) (artinFactorPair.{u,v} F E φ') :=
  (WeilDeligneRepresentation.dualEquiv (wdPairEquiv (geometricNorm F E) φ (wdCoordinates.{max u v} N)
    (normCharacter F E).toMonoidHom (geometricNorm_spec F E) φ' g hg)).symm

theorem pairL_eq_of_equiv {A B : Pair.{u,v} F E} (f : WeilDeligneRepresentation.Equiv A B)
    (Φ : GeometricFrobenius F E) : pairL F E A Φ = pairL F E B Φ := by
  have he := WeilDeligne.eulerPolynomial_eq_of_equiv (inertia F E) f Φ.val
  unfold WeilDeligne.eulerPolynomial at he
  funext s
  simp only [pairL, weilDeligneL, spectralL, spectralReciprocal, spectralDenominator, he]

theorem artinOrder_congr (g : ComplexGL N) (hg : ∀ x, g * φ.val x = φ'.val x * g) :
    artinOrder.{u,v} F E φ = artinOrder.{u,v} F E φ' := by
  unfold artinOrder
  rw [pairL_eq_of_equiv F E (artinFactorEquiv.{u,v} F E φ φ' g hg)]

/-- The order is determined by the conjugacy class. -/
def classOrder : LClass nonarchimedean (weilSubgroup F E) N → ℤ :=
  Quotient.lift (artinOrder.{u,v} F E) (by
    rintro X Y ⟨g,hg⟩
    exact artinOrder_congr F E X Y g hg)

variable (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

theorem normalizedGamma_congr (g : ComplexGL N) (hg : ∀ x, g * φ.val x = φ'.val x * g) :
    normalizedGamma.{u,v} F E φ ψ μ = normalizedGamma.{u,v} F E φ' ψ μ := by
  let t := normalizedSystem.{u,v} F
  let f := artinFactorEquiv.{u,v} F E φ φ' g hg
  have he := funext (conditionalEpsilonValue_eq_of_equiv F t.val.1 t.val.2 t.property E ψ μ
    (artinFactorPair_continuous F E φ) (artinFactorPair_continuous F E φ') f (parameterFrobenius F E))
  unfold normalizedGamma parameterGamma modifiedGamma
  exact congrArg₂ arthurGamma (pairL_eq_of_equiv F E f (parameterFrobenius F E))
    (funext fun s => congrArg Units.val (congrFun he s))

/-- The normalized modified gamma factor on GL parameter classes. -/
def classGamma : LClass nonarchimedean (weilSubgroup F E) N → ℂ → ℂ :=
  Quotient.lift (fun X => normalizedGamma.{u,v} F E X ψ μ) (by
    rintro X Y ⟨g,hg⟩
    exact normalizedGamma_congr F E X Y ψ μ g hg)

theorem classGamma_apply : classGamma.{u,v} F E ψ μ (lClassOf φ) =
    normalizedGamma.{u,v} F E φ ψ μ := rfl

theorem classOrder_apply : classOrder.{u,v} F E (lClassOf φ) = artinOrder.{u,v} F E φ := rfl

end Langlands.Endoscopy.Parameter
