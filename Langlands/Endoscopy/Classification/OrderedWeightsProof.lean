import Langlands.Endoscopy.Classification.OrderedWeights

/-! # Evaluating ordered coset coefficients on measured orbital rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis PrincipalCuts Filter
open scoped Classical TensorProduct
universe u v w i g r o a

namespace LocalGroup.Cut
attribute [local instance high] LocalGroup.conjugation
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    (K : OpenSubgroup H.toSubgroup) (z h : C.M)

/-- The labels on both sides induce a single functional on the quotient coefficients. -/
private theorem labelFunctional {v : Orbit (L.acted H) 1 → ℂ} {w : Orbit C.leviGroup 1 → ℂ}
    (hc : C.CosetLabels K z h v w) :
    ∃ φ : C.Coefficients K z h →ₗ[ℂ] ℂ,
      (∀ R (A : Ambient H R), φ (C.ambientWeights K z h A) = A.eval v) ∧
      (∀ R (A : OnLevi C R), φ (C.leviWeights K z h A) = A.eval w) := by
  let f : C.Symbol → ℂ := fun s => s.elim 0 (Sum.elim v w)
  have hrel : ∀ a b, C.incidence K z h a b → f a = f b := by
    rintro (_|⟨x|y⟩) (_|⟨p|q⟩) hr <;> try contradiction
    · exact hc.1 x hr
    · exact hc.2.2 x q hr.1 hr.2
    · exact hc.2.1 y hr
  let φ := Finsupp.linearCombination ℂ (Quot.lift f hrel)
  have hcol (s : C.Symbol) : φ (C.column K z h s) = f s := by
    simp only [φ, column, map_sub, Finsupp.linearCombination_single, one_smul]
    exact sub_zero _
  refine ⟨φ, ?_, ?_⟩
  · intro R A
    unfold ambientWeights Measured.vector Measured.eval Measured.sum
    simp only [map_sum, map_smul, hcol, smul_eq_mul]
    rfl
  · intro R A
    unfold leviWeights Measured.vector Measured.eval Measured.sum
    simp only [map_sum, map_smul, hcol, smul_eq_mul]
    rfl

/-- At a strict coset the functional computes the orbital integrals of all measured rows. -/
private theorem cosetFunctional
    (ho : Descent.StrictOrbitStatement.{g,g}) (hs : OrderedStrictStatement.{g})
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f)
    (hc : IsCompact {m : C.M | m.val ∈ T.K}) (n : ℕ)
    (ha : C.StrictCoset T.K (b.val ^ n) h) :
    ∃ φ : C.Coefficients T.K (b.val ^ n) h →ₗ[ℂ] ℂ,
      (∀ R (A : Ambient H R), φ (C.ambientWeights T.K (b.val ^ n) h A) =
        L.orbital R (C.liftedCoset T n h)) ∧
      (∀ R (A : OnLevi C R), φ (C.leviWeights T.K (b.val ^ n) h A) =
        C.leviGroup.orbital R (C.baseCoset T hc h)) := by
  obtain ⟨v, w, h₁, h₂, h₃⟩ := hs ho C T hc n h ha
  obtain ⟨φ, hv, hw⟩ := C.labelFunctional T.K (b.val ^ n) h h₁
  exact ⟨φ, fun R A => (hv R A).trans (h₂ R A).symm, fun R A => (hw R A).trans (h₃ R A).symm⟩

end LocalGroup.Cut

namespace PacketTable.Transfers
open LocalGroup

private def productEval {M N : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] (φ : M →ₗ[ℂ] ℂ) (ψ : N →ₗ[ℂ] ℂ) :
    M ⊗[ℂ] N →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map φ ψ)

private theorem productEval_apply {M N : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] (φ : M →ₗ[ℂ] ℂ) (ψ : N →ₗ[ℂ] ℂ) (m : M) (n : N) :
    productEval φ ψ (m ⊗ₜ[ℂ] n) = φ m * ψ n := by
  simp [productEval]

/-- The source and ordered tensor identities imply the orbital identities at the same levels. -/
theorem orderedWeights : OrderedWeightsStatement.{u,v,w,i,g,r,o,a} := by
  intro ho hs W _ _ K B D x s Y p hw
  obtain ⟨A, b, d, e, χ, c, hb, h₁, h₂⟩ := hw
  refine ⟨b, d, e, χ, c, hb, ?_, ?_⟩
  · intro f hf
    obtain ⟨T, hc, ht, he⟩ := h₁ f hf
    refine ⟨T, hc, ht, ?_⟩
    intro m hm
    filter_upwards [he m hm] with n hn
    obtain ⟨φ, hA, hL⟩ := (Y.ambient.cut p).cosetFunctional m ho hs T hc n hn.1
    intro δ
    simpa only [Finsupp.sum, map_sum, map_smul, hA, hL, smul_eq_mul]
      using congrArg φ (hn.2 δ)
  · intro z f h
    obtain ⟨T, U, hc, hc', he⟩ := h₂ z f h
    refine ⟨T, U, hc, hc', ?_⟩
    intro m l hm hl
    filter_upwards [he m l hm hl] with n hn
    obtain ⟨φ, hp, hP⟩ := (Y.pos.cut (Y.rows.target p z).1).cosetFunctional m ho hs T hc n hn.1
    obtain ⟨ψ, hn', hN⟩ := (Y.neg.cut (Y.rows.target p z).2).cosetFunctional l ho hs U hc' n hn.2.1
    intro δ
    simpa only [Finsupp.sum, map_sum, map_smul, productEval_apply, hp, hP, hn', hN,
      smul_eq_mul, OrderedOrbits.target, Distribution.tensor_apply_tensor]
      using congrArg (productEval φ ψ) (hn.2.2 δ)

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
