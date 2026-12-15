import Langlands.Endoscopy.Parameter.NormalizedGamma

/-! # Special values of finite products of modified gamma quotients -/

noncomputable section
namespace Langlands.Endoscopy.LocalFactor
open Filter

/-- A finite product of extended quotients has the product of the continued values. -/
theorem ExtendsAtZero.prod {ι : Type*} (I : Finset ι) {f : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ I, ExtendsAtZero (f i) (a i)) :
    ExtendsAtZero (fun s => ∏ i ∈ I, f i s) (∏ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨_, analyticAt_const, rfl, EventuallyEq.rfl⟩
  | @insert i I hi ih =>
    obtain ⟨g,hg,eg,fg⟩ := h i (Finset.mem_insert_self i I)
    obtain ⟨k,hk,ek,fk⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨fun z => g z * k z, hg.mul hk, ?_, ?_⟩
    · simp only [eg, ek, Finset.prod_insert hi]
    · filter_upwards [fg,fk] with z hz hw
      change (∏ j ∈ I, f j z) = k z at hw
      rw [Finset.prod_insert hi, hz, hw]

theorem ExtendsAtZero.sign_prod {ι : Type*} (I : Finset ι) {f : ι → ℂ → ℂ} {d : ι → ℤ}
    (h : ∀ i ∈ I, ExtendsAtZero (f i) ((-1 : ℂ) ^ d i)) :
    ExtendsAtZero (fun s => ∏ i ∈ I, f i s) ((-1 : ℂ) ^ (∑ i ∈ I, d i)) := by
  classical
  have e : (-1 : ℂ) ^ (∑ i ∈ I, d i) = ∏ i ∈ I, (-1 : ℂ) ^ d i := by
    clear h
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
        zpow_add₀ (by simp : (-1 : ℂ) ≠ 0), ih]
  rw [e]
  exact ExtendsAtZero.prod I (a := fun i => (-1 : ℂ) ^ d i) h

end Langlands.Endoscopy.LocalFactor

namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N)

/-- Signed order at one of the L-factor used in the modified gamma function. -/
def artinOrder : ℤ :=
  (meromorphicOrderAt (fun s => pairL F E (artinFactorPair.{u,v} F E φ)
    (parameterFrobenius F E) (1+s)) 0).untop₀

theorem artinOrder_finite (Φ : GeometricFrobenius F E) :
    meromorphicOrderAt (fun s => pairL F E (artinFactorPair.{u,v} F E φ) Φ (1+s)) 0 ≠ ⊤ :=
  shifted_finiteOrder _ _ (card_gt_one F E) 1 0

theorem artinOrder_eq (Φ : GeometricFrobenius F E) :
    artinOrder.{u,v} F E φ =
      (meromorphicOrderAt (fun s => pairL F E (artinFactorPair.{u,v} F E φ) Φ (1+s)) 0).untop₀ := by
  unfold artinOrder pairL weilDeligneL
  rw [WeilDeligne.kernelOperator_eq_of_coset _ _ (frobenius_coset F E Φ (parameterFrobenius F E))]

variable (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- The explicit exponent in Lemma 1.7.3, allowing ordinary or conjugate duality. -/
theorem normalizedGamma_order (hfactor : WDCorrectionSubquotientStatement.{0,u,max u v})
    (hsign : GammaSignStatement) (c : MulAut (weilSubgroup F E))
    (hc : ∀ w, normCharacter F E (c w) = normCharacter F E w)
    (φ' : LRep nonarchimedean (weilSubgroup F E) N)
    (B₁ : ConjugatePairing.{u,v} F E c φ) (B₂ : ConjugatePairing.{u,v} F E c φ')
    (g : ComplexGL N) (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E φ' w * g) :
    ExtendsAtZero (fun z => normalizedGamma.{u,v} F E φ ψ μ z / normalizedGamma.{u,v} F E φ' ψ μ z)
      ((-1 : ℂ) ^ (artinOrder.{u,v} F E φ - artinOrder.{u,v} F E φ')) := by
  let t := normalizedSystem.{u,v} F
  obtain ⟨a, _, rfl, he⟩ := modifiedGamma_sign F E c hc t.val.1 t.val.2 t.property ψ μ hfactor hsign
    (artinFactorPair F E φ) (artinFactorPair F E φ')
    (artinFactorPair_continuous F E φ) (artinFactorPair_continuous F E φ')
    (B₁.toFactorEquiv F E c hc φ) (B₂.toFactorEquiv F E c hc φ')
    (artinFactorWeilEquiv F E φ φ' g hg) (parameterFrobenius F E)
  exact he

/-- The exponent adds over a finite family. Dimensions can vary with the index. -/
theorem normalizedGamma_product_order (hfactor : WDCorrectionSubquotientStatement.{0,u,max u v})
    (hsign : GammaSignStatement) (c : MulAut (weilSubgroup F E))
    (hc : ∀ w, normCharacter F E (c w) = normCharacter F E w)
    {ι : Type*} (I : Finset ι) {d : ι → ℕ}
    (X Y : ∀ i, LRep nonarchimedean (weilSubgroup F E) (d i))
    (h : ∀ i ∈ I, Nonempty (ConjugatePairing.{u,v} F E c (X i)) ∧
      Nonempty (ConjugatePairing.{u,v} F E c (Y i)) ∧
      ∃ g : ComplexGL (d i), ∀ w, g * artinLambda F E (X i) w = artinLambda F E (Y i) w * g) :
    ExtendsAtZero (fun z => ∏ i ∈ I, normalizedGamma.{u,v} F E (X i) ψ μ z /
      normalizedGamma.{u,v} F E (Y i) ψ μ z)
      ((-1 : ℂ) ^ (∑ i ∈ I, (artinOrder.{u,v} F E (X i) - artinOrder.{u,v} F E (Y i)))) := by
  apply ExtendsAtZero.sign_prod I (f := fun i z => normalizedGamma.{u,v} F E (X i) ψ μ z /
    normalizedGamma.{u,v} F E (Y i) ψ μ z)
  intro i hi
  obtain ⟨⟨b₁⟩, ⟨b₂⟩, g, hg⟩ := h i hi
  exact normalizedGamma_order F E (X i) ψ μ hfactor hsign c hc (Y i) b₁ b₂ g hg

end Langlands.Endoscopy.Parameter
