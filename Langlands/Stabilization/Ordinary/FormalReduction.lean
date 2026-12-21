import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! # Formal reductions for the ordinary stabilization

Arthur, *A stable trace formula I*, §§3, 6, 7, 10, and *A stable trace formula III*,
§§2, 9. Every endoscopic linear form of the ordinary stabilization is built from a
linear form `I` on `G` by one formal construction ([I] (6.2), (7.5), (7.6), (7.11),
(7.12), (10.1), (10.14)):

  `I^E(f) = ∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f') + ε(G) S^G(f)`,

where `S^G` is defined, for quasisplit `G`, by requiring `I^E = I`. This file states
that construction for abstract linear forms. It also states the term-by-term
cancellations of [III] §9: these turn identities between expansions into identities
between coefficients. Nothing here refers to a particular group; the identities hold
for any data with the stated properties.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary

universe u v w

/-- The endoscopic data of a group `G` at a finite set of valuations `V`:
- the test space `Test` (Arthur's `H(G,V,ζ)`);
- the finite set `Datum` (Arthur's `E_ell(G,V)`) with the coefficients `coeff`
  (`ι(G,G')`);
- for each datum `e`, a test space `EndTest e` with a transfer relation `Match e`;
- `self`, the datum `G*` represented by `G` itself, present exactly when `G` is
  quasisplit (Arthur's `ε(G) = 1`). When `G` is not quasisplit, `self = none`, but
  the datum of the quasisplit inner form `G*` still lies in `Datum` and contributes
  to the sum over `E⁰_ell(G,V)`.

`Match e f f'` says that `f'` is a transfer of `f`; it is a relation, because a
transfer is determined only by its stable orbital integrals. -/
structure TransferSystem where
  /-- The test space on `G`. -/
  Test : Type u
  /-- The elliptic endoscopic data `E_ell(G,V)`. -/
  Datum : Type v
  [fintype : Fintype Datum]
  [decEq : DecidableEq Datum]
  /-- The datum `G*` represented by `G` itself when `G` is quasisplit, and `none` otherwise. -/
  self : Option Datum
  /-- The coefficients `ι(G,G')`. -/
  coeff : Datum → ℂ
  /-- The test space on the endoscopic group of each datum. -/
  EndTest : Datum → Type w
  /-- `Match e f f'`: the test `f'` is a transfer of `f` to the datum `e`. -/
  Match : ∀ e, Test → EndTest e → Prop

attribute [instance] TransferSystem.fintype TransferSystem.decEq

namespace TransferSystem

variable (F : TransferSystem.{u, v, w})

/-- Every test on `G` has a transfer to every datum. -/
def HasTransfer : Prop :=
  ∀ e f, ∃ f', F.Match e f f'

/-- A linear form on the test space of the datum `e` takes one value on all the
transfers of a given test, so that `Ŝ'(f')` depends only on `f`. -/
def TransferInvariant (e : F.Datum) (S : F.EndTest e → ℂ) : Prop :=
  ∀ f f₁ f₂, F.Match e f f₁ → F.Match e f f₂ → S f₁ = S f₂

/-- The value `Ŝ'(f')` of the linear form `S' e` at a chosen transfer of `f`. -/
def transferValue (hT : F.HasTransfer) (S' : ∀ e, F.EndTest e → ℂ) (e : F.Datum)
    (f : F.Test) : ℂ :=
  S' e (Classical.choose (hT e f))

/-- For a transfer-invariant form, `Ŝ'(f')` is its value at any transfer of `f`. -/
theorem transferValue_eq {hT : F.HasTransfer} {S' : ∀ e, F.EndTest e → ℂ} {e : F.Datum}
    (hS : F.TransferInvariant e (S' e)) {f : F.Test} {f' : F.EndTest e}
    (h : F.Match e f f') : F.transferValue hT S' e f = S' e f' :=
  hS f _ _ (Classical.choose_spec (hT e f)) h

/-- The data `E⁰_ell(G,V)`: all data except `G*` when `G` is quasisplit. When `G` is
not quasisplit this is all of `E_ell(G,V)`, including the datum `G*`. -/
def proper : Finset F.Datum :=
  Finset.univ.filter fun e => F.self ≠ some e

/-- `∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f')`. -/
def endoscopicSum (hT : F.HasTransfer) (S' : ∀ e, F.EndTest e → ℂ) (f : F.Test) : ℂ :=
  ∑ e ∈ F.proper, F.coeff e * F.transferValue hT S' e f

/-- Arthur's inductive definition of the stable form of a quasisplit group:
`S^G(f) = I(f) - ∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f')`, so that `I^E = I`. -/
def stableForm (I : F.Test → ℂ) (hT : F.HasTransfer) (S' : ∀ e, F.EndTest e → ℂ)
    (f : F.Test) : ℂ :=
  I f - F.endoscopicSum hT S' f

/-- The endoscopic form `I^E(f) = ∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f') + ε(G) S^G(f)`. -/
def endoscopicForm (I : F.Test → ℂ) (hT : F.HasTransfer) (S' : ∀ e, F.EndTest e → ℂ)
    (f : F.Test) : ℂ :=
  F.endoscopicSum hT S' f + F.self.elim 0 fun _ => F.stableForm I hT S' f

/-- For quasisplit `G` the endoscopic form equals `I` by the definition of `S^G`. -/
theorem endoscopicForm_of_self_eq_some {e : F.Datum} (he : F.self = some e)
    (I : F.Test → ℂ) (hT : F.HasTransfer) (S' : ∀ e, F.EndTest e → ℂ) (f : F.Test) :
    F.endoscopicForm I hT S' f = I f := by
  simp [endoscopicForm, stableForm, he]

/-- For `G` not quasisplit the endoscopic form is the sum over all of `E_ell(G,V)`. -/
theorem endoscopicForm_of_self_eq_none (he : F.self = none)
    (I : F.Test → ℂ) (hT : F.HasTransfer) (S' : ∀ e, F.EndTest e → ℂ) (f : F.Test) :
    F.endoscopicForm I hT S' f = ∑ e, F.coeff e * F.transferValue hT S' e f := by
  simp [endoscopicForm, endoscopicSum, proper, he]

/-- If the endoscopic form equals `I`, then `I` is the sum over `E⁰_ell(G,V)`, plus
`S^G` when `G` is quasisplit: the stabilization of `I`. -/
theorem stabilization {I : F.Test → ℂ} {hT : F.HasTransfer} {S' : ∀ e, F.EndTest e → ℂ}
    (h : ∀ f, F.endoscopicForm I hT S' f = I f) (f : F.Test) :
    I f = F.endoscopicSum hT S' f + F.self.elim 0 fun _ => F.stableForm I hT S' f :=
  (h f).symm

/-! ### Expansions in `t` -/

/-- If each endoscopic form is the sum of its `t`-components, then so is
`∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f')`, with the same transfers in every component. -/
theorem endoscopicSum_hasSum {hT : F.HasTransfer} {S' : ∀ e, F.EndTest e → ℂ}
    {S't : ∀ e, ℝ → F.EndTest e → ℂ} (h : ∀ e f', HasSum (fun t => S't e t f') (S' e f'))
    (f : F.Test) :
    HasSum (fun t => F.endoscopicSum hT (fun e => S't e t) f) (F.endoscopicSum hT S' f) :=
  hasSum_sum fun e _ => (h e _).mul_left (F.coeff e)

/-- If `I = ∑_t I_t` and each endoscopic form is the sum of its `t`-components, then
`S^G = ∑_t S^G_t`. -/
theorem stableForm_hasSum {I : F.Test → ℂ} {It : ℝ → F.Test → ℂ} {hT : F.HasTransfer}
    {S' : ∀ e, F.EndTest e → ℂ} {S't : ∀ e, ℝ → F.EndTest e → ℂ}
    (hI : ∀ f, HasSum (fun t => It t f) (I f))
    (h : ∀ e f', HasSum (fun t => S't e t f') (S' e f')) (f : F.Test) :
    HasSum (fun t => F.stableForm (It t) hT (fun e => S't e t) f) (F.stableForm I hT S' f) :=
  (hI f).sub (F.endoscopicSum_hasSum h f)

/-- If `I = ∑_t I_t` and each endoscopic form is the sum of its `t`-components, then
`I^E = ∑_t I^E_t` ([I], proof of Proposition 10.5). -/
theorem endoscopicForm_hasSum {I : F.Test → ℂ} {It : ℝ → F.Test → ℂ} {hT : F.HasTransfer}
    {S' : ∀ e, F.EndTest e → ℂ} {S't : ∀ e, ℝ → F.EndTest e → ℂ}
    (hI : ∀ f, HasSum (fun t => It t f) (I f))
    (h : ∀ e f', HasSum (fun t => S't e t f') (S' e f')) (f : F.Test) :
    HasSum (fun t => F.endoscopicForm (It t) hT (fun e => S't e t) f)
      (F.endoscopicForm I hT S' f) := by
  unfold endoscopicForm
  cases F.self with
  | none => simpa using F.endoscopicSum_hasSum h f
  | some _ => exact (F.endoscopicSum_hasSum h f).add (F.stableForm_hasSum hI h f)

end TransferSystem

/-! ## Sums over the level sets of the imaginary part -/

section Radius

variable {N : Type u} {T : Type v}

/-- The sum of linear forms `J ν` over the `ν` with `‖Im ν‖ = t`, as in
`I_t,disc(f) = ∑_{‖Im ν‖ = t} I_ν,disc(f)` ([III] p. 129). -/
def atRadius (radius : N → ℝ) (J : N → T → ℂ) (t : ℝ) (f : T) : ℂ :=
  ∑' ν : {ν // radius ν = t}, J ν f

/-- Equal summands on a level set give equal sums. -/
theorem atRadius_congr {radius : N → ℝ} {J₁ J₂ : N → T → ℂ} {t : ℝ} {f : T}
    (h : ∀ ν, radius ν = t → J₁ ν f = J₂ ν f) :
    atRadius radius J₁ t f = atRadius radius J₂ t f :=
  tsum_congr fun ν => h ν.1 ν.2

/-- Vanishing summands on a level set give a vanishing sum. -/
theorem atRadius_eq_zero {radius : N → ℝ} {J : N → T → ℂ} {t : ℝ} {f : T}
    (h : ∀ ν, radius ν = t → J ν f = 0) : atRadius radius J t f = 0 := by
  rw [atRadius, tsum_congr fun ν : {ν // radius ν = t} => h ν.1 ν.2, tsum_zero]

end Radius

/-! ## Cancellation of the proper Levi terms -/

/-- If two linear forms are their discrete parts plus the same weighted proper terms,
their difference is the difference of the discrete parts, as for
`I^E_t - I_t = I^E_t,disc - I_t,disc` in [III] §2. -/
theorem sub_eq_sub_of_terms {L : Type u} (s : Finset L) (w T TE : L → ℂ)
    {I Id IE IdE : ℂ} (hI : I = Id + ∑ M ∈ s, w M * T M)
    (hIE : IE = IdE + ∑ M ∈ s, w M * TE M) (hT : ∀ M ∈ s, TE M = T M) :
    IE - I = IdE - Id := by
  rw [hI, hIE, Finset.sum_congr rfl fun M hM => by rw [hT M hM]]
  ring

/-! ## Term-by-term cancellation of coefficients ([III] §9) -/

section Independence

variable {P : Type u} {T : Type v}

/-- The linear forms `χ π` are independent on the tests in `U`: a family of
coefficients whose pairings with `χ` are summable and sum to zero at every test of
`U` vanishes. The condition quantifies over all such coefficient families, not only
over finitely supported ones, so it is stronger than linear independence of the
forms restricted to `U`. -/
def IndependentOn (χ : P → T → ℂ) (U : Set T) : Prop :=
  ∀ c : P → ℂ, (∀ f ∈ U, Summable fun π => c π * χ π f) →
    (∀ f ∈ U, ∑' π, c π * χ π f = 0) → c = 0

/-- Two coefficient families with equal expansions against independent linear forms
are equal ([III] §9, the proofs of Global Theorems 1(a) and 2(a)). -/
theorem coeff_eq_of_independentOn {χ : P → T → ℂ} {U : Set T} (hχ : IndependentOn χ U)
    {a aE : P → ℂ} (ha : ∀ f ∈ U, Summable fun π => a π * χ π f)
    (haE : ∀ f ∈ U, Summable fun π => aE π * χ π f)
    (h : ∀ f ∈ U, ∑' π, aE π * χ π f = ∑' π, a π * χ π f) : aE = a := by
  have hsub : ∀ f ∈ U, (fun π => (aE π - a π) * χ π f) =
      fun π => aE π * χ π f - a π * χ π f := fun f _ => funext fun π => sub_mul _ _ _
  have h0 := hχ (fun π => aE π - a π)
    (fun f hf => by rw [hsub f hf]; exact (haE f hf).sub (ha f hf))
    (fun f hf => by rw [hsub f hf, (haE f hf).tsum_sub (ha f hf), h f hf, sub_self])
  funext π
  exact sub_eq_zero.mp (congrFun h0 π)

/-- If the expansion of a vanishing linear form has terms outside `C` that vanish on
`U`, and the forms indexed by `C` are independent on `U`, then the coefficients on
`C` vanish ([III] §9, the proofs of Global Theorems 1(b) and 2(b)). -/
theorem coeff_eq_zero_of_independentOn {χ : P → T → ℂ} {U : Set T} {C : Set P}
    (hχ : IndependentOn (fun π : C => χ π) U) (hvan : ∀ π ∉ C, ∀ f ∈ U, χ π f = 0)
    {b : P → ℂ} (hb : ∀ f ∈ U, Summable fun π => b π * χ π f)
    (h : ∀ f ∈ U, ∑' π, b π * χ π f = 0) : ∀ π ∈ C, b π = 0 := by
  have hsupp : ∀ f ∈ U, (Function.support fun π => b π * χ π f) ⊆ C := by
    intro f hf π hπ
    by_contra hC
    exact hπ (by simp [hvan π hC f hf])
  have h0 := hχ (fun π => b π) (fun f hf => (hb f hf).subtype C)
    (fun f hf => by rw [tsum_subtype_eq_of_support_subset (hsupp f hf)]; exact h f hf)
  intro π hπ
  exact congrFun h0 ⟨π, hπ⟩

end Independence

end Langlands.Stabilization.Ordinary
