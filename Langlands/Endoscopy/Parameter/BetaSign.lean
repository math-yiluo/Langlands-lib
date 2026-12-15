import Langlands.Endoscopy.Parameter.InfinitesimalPairs
import Langlands.Endoscopy.Parameter.PairClasses
import Langlands.Endoscopy.Parameter.ParityMatrix

/-! # The signed gamma product and its value in terms of orders -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.QuadraticWeilLift
open Filter _root_.Topology LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {t : ℕ}
  {d : Fin t → ℕ} (s : QuadraticWeilLift F E)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
  (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))

/-- The pair count together with the sum of the pairwise order differences. -/
def betaExponent : ℤ := s.infinitesimalPairs Y + s.classSum.{u,v} Y

/-- The signed product on Arthur classes. -/
def signedProduct (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ s.infinitesimalPairs Y * s.classProduct.{u,v} ψ μ Y z

theorem betaExponent_independent (r : QuadraticWeilLift F E) (e : Equiv.Perm (Fin t)) :
    r.betaExponent.{u,v} (d := d ∘ e) (fun i => Y (e i)) = s.betaExponent.{u,v} Y := by
  unfold betaExponent
  rw [s.infinitesimalPairs_independent Y r e, s.classSum_independent Y r e]

theorem signedProduct_independent (r : QuadraticWeilLift F E)
    (ψ' : AdditiveCharacter F E) (μ' : HaarMeasure F E) (e : Equiv.Perm (Fin t)) :
    r.signedProduct.{u,v} ψ' μ' (d := d ∘ e) (fun i => Y (e i)) = s.signedProduct.{u,v} ψ μ Y := by
  funext z
  unfold signedProduct
  rw [s.infinitesimalPairs_independent Y r e, s.classProduct_independent ψ μ Y r ψ' μ' e]

theorem signedProduct_order {a : ℂ}
    (h : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    ExtendsAtZero (s.signedProduct.{u,v} ψ μ Y) ((-1 : ℂ) ^ s.betaExponent.{u,v} Y) := by
  obtain ⟨g,hg,v,eg⟩ := s.classProduct_order.{u,v} ψ μ Y parityMatrix h
  refine ⟨fun z => (-1 : ℂ) ^ s.infinitesimalPairs Y * g z, analyticAt_const.mul hg, ?_, ?_⟩
  · dsimp only
    rw [v, betaExponent, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  filter_upwards [eg] with z hz
  rw [signedProduct, hz]

theorem signedProduct_apply (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) :
    s.signedProduct.{u,v} ψ μ (fun i => aClassOf (X i)) =
      s.betaProduct.{u,v} ψ μ (s.weilPairCount (d := d)) X := rfl

/-- A conditional identification of the comparison scalar with the order sign. -/
theorem beta_eq_sign_of_comparison
    (P : (∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) → Prop)
    (β : (∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) → ℂ)
    (hne : ∀ X, P X → β X ≠ 0)
    (base : ∀ X, P X → (∀ i, TemperedA (X i)) →
      β X = (-1 : ℂ) ^ s.infinitesimalPairs (fun i => aClassOf (X i)))
    (step : ∀ X, P X → ¬(∀ i, TemperedA (X i)) →
      ∃ k, ¬TemperedA (X k) ∧ P (diagonalAt X k) ∧
        ExtendsAtZero (s.transitionProduct.{u,v} X ψ μ k) (β (diagonalAt X k) / β X))
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (hX : P X)
    {a : ℂ} (hp : ∀ i, HasParity s.aData (X i).val a) :
    β X = (-1 : ℂ) ^ s.betaExponent.{u,v} (fun i => aClassOf (X i)) := by
  have h := s.signedProduct_order.{u,v} ψ μ (fun i => aClassOf (X i))
    (a := a) (fun i => ⟨X i,rfl,hp i⟩)
  rw [signedProduct_apply] at h
  exact (s.betaProduct_of_comparison ψ μ (s.weilPairCount (d := d)) X P β hne base step hX).unique h

end Langlands.Endoscopy.Parameter.QuadraticWeilLift
