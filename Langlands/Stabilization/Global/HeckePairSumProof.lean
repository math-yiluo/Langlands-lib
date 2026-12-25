import Langlands.Stabilization.Global.HeckePairSum

/-! # Proof of the fixed-radius sum of selected twisted terms -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup

universe u k v w

/-- The selected height-zero terms at radius `t` and the iterated sums of the
parts over the shell both have sum the invariant distribution on the test, and
this value is the shell piece of the semi-finite trace. -/
theorem heckePairSum : HeckePairSumStatement.{u,k,v,w} := by
  intro hFR hRG hU hL F _ _ X _ _ A _ _ _ _ _ κ H _ _ V J K ram I S d hS f φ hP t L hA
  -- The fixed-radius statement for the pair dictionary at the level of `f`.
  obtain ⟨hinj, hsum⟩ := hFR J.twist.smooth X.U.K V J.K J.level J.pairs H.B (H.terms V)
    (H.test (includeLevel f))
  have hbound := labelTraceBound_of_components J.labels X.U.K V H.B (H.terms V)
    (H.test (includeLevel f)) (hA.mainBound f) (hA.properBound f)
  obtain ⟨-, hterm⟩ := hsum hbound J.norms.imaginarySize t
  -- Reindex the coefficients by the pairs at radius `t`.
  let e : {a : J.pairs // J.radius a = t} ≃
      {a // a ∈ J.pairs ∧ J.norms.imaginarySize a.1 = t} :=
    { toFun := fun a => ⟨a.val.val, a.val.prop, a.prop⟩
      invFun := fun a => ⟨⟨a.val, a.prop.1⟩, a.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hjoint : HasSum (fun a : {a : J.pairs // J.radius a = t} => H.joint J f a.val)
      (L (includeLevel f)) := by
    rw [hA.trace f]
    have h := e.hasSum_iff.2 hterm
    exact h
  -- Send a pair to its infinitesimal character on the shell and its outside character.
  let g : Shell J.norms t × K.Character V → ℂ := fun p => S.trace (S.part d V p.1.val p.2) φ
  let e₂ : {a : J.pairs // J.radius a = t} → Shell J.norms t × K.Character V :=
    fun a => (⟨a.val.val.1, a.prop⟩, hP.character a.val)
  have he₂ : Function.Injective e₂ := by
    intro a b h
    have h₁ : a.val.val.1 = b.val.val.1 := congrArg (fun p => p.1.val) h
    have h₂ : hP.character a.val = hP.character b.val := congrArg Prod.snd h
    have hl : J.label a.val = J.label b.val := by
      rw [← hP.label a.val, ← hP.label b.val, h₁, h₂]
    exact Subtype.ext (Subtype.ext (hinj hl))
  have hzero : ∀ p, p ∉ Set.range e₂ → g p = 0 := by
    rintro ⟨ν, c⟩ hp
    apply hP.outside ν.val c
    rintro ⟨a, ha₁, ha₂⟩
    apply hp
    have hat : J.radius a = t := by
      show J.norms.imaginarySize a.val.1 = t
      rw [ha₁]
      exact ν.prop
    exact ⟨⟨a, hat⟩, Prod.ext (Subtype.ext ha₁) ha₂⟩
  have hcomp : g ∘ e₂ = fun a => H.joint J f a.val :=
    funext fun a => (hP.joint a.val).symm
  have hg : HasSum g (L (includeLevel f)) := by
    rw [← he₂.hasSum_iff hzero, hcomp]
    exact hjoint
  -- The inner sums over outside characters and the iterated sum.
  obtain ⟨-, -, hR⟩ := hRG hU hL S J.norms d hS φ
  obtain ⟨-, hV, -⟩ := hR t
  obtain ⟨hfib, hiter⟩ := hV V hP.good hP.unit
  have hν : HasSum (fun ν : Shell J.norms t => S.traceAt d ν.val φ) (L (includeLevel f)) :=
    hg.prod_fiberwise hfib
  have heq : L (includeLevel f) = piece S J.norms d t φ := hν.tsum_eq.symm
  refine ⟨?_, ?_, heq⟩
  · rw [← heq]
    exact hjoint
  · rw [heq]
    exact hiter

end Langlands.Stabilization.Global
