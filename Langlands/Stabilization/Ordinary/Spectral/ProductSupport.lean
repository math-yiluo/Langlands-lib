import Langlands.Stabilization.Ordinary.Spectral.ProductInversion
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Support and vanishing for translated products of local rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
universe p z l

namespace PlaceInverse
variable (P : PlaceInverse)

def probe (a : Fin P.size) : P.source.Test := (P.isolate a).choose

theorem trace_probe (a b : Fin P.size) :
    P.trace b (P.probe a) = if b = a then 1 else 0 := (P.isolate a).choose_spec b

/-- A local entry evaluated on a test isolating its ordinary label. -/
def entry (j : P.J) (a : Fin P.size) : ℂ := P.row j (P.probe a)

theorem expand (j : P.J) (hz : ∀ f, (∀ a, P.trace a f = 0) → P.row j f = 0)
    (f : P.source.Test) : P.row j f = ∑ a, P.entry j a * P.trace a f := by
  let g := ∑ a, P.trace a f • P.probe a
  have h : P.row j (f - g) = 0 := by
    apply hz
    intro b
    simp [g, map_sum, map_smul, trace_probe]
  rw [row, map_sub, map_sub, map_sub, sub_eq_zero] at h
  refine h.trans ?_
  simp only [g, map_sum, map_smul, smul_eq_mul, entry, row]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem zero_of_orbital (j : P.J) (hd : (P.matching j).Determines)
    (hz : ∀ h, (P.matching j).row h = 0) (f : P.source.Test) : P.row j f = 0 := by
  have he : P.transfer j (P.source.classOf f) = 0 := by
    apply hd.eq_of_eval_eq
    intro h
    rw [P.on_tests j f h, hz h, LinearMap.zero_apply, map_zero]
  rw [row, he, map_zero]

section Padic
open Langlands.GroupScheme Langlands.Stabilization.Local.Weighted Langlands.HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

theorem entry_padic {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {M : SourceSpace K} {m : ℕ}
    {Q : PadicCharacters.{p} M m} {J : Type z} (A : Q.Rows J) {a : Fin m} {c : J →₀ ℂ}
    (h : A.Inverts a c) (j : ↥c.support) (b : Fin m) :
    (ofPadic A h).entry j b = A.delta j.val b := by
  let f : SchwartzBruhat (rationalPoints M.G) := (ofPadic A h).probe b
  have hf (d : Fin m) : Q.trace d f = if d = b then 1 else 0 := (ofPadic A h).trace_probe b d
  change A.row j.val f = _
  rw [← A.match_test, A.apply_transform]
  simp [hf]

end Padic
end PlaceInverse

namespace ProductInversion

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} {π : L.Rep.{0} M}
    (T : ProductInversion D M π)

abbrev Tuple := ∀ v, Fin (T.place v).size

def probe (a : T.Tuple) (v : ↥(L.atLevi M).V) := (T.place v).probe (a v)

theorem test_probe (a : T.Tuple) (ρ : ↥T.reps) :
    D.ordinary M ρ.val (T.pure (T.probe a)) = if T.labels ρ = a then 1 else 0 := by
  rw [T.factor]
  by_cases he : T.labels ρ = a
  · simp [he, probe, PlaceInverse.trace_probe]
  · obtain ⟨v,hv⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact prod_eq_zero (mem_univ v) (((T.place v).trace_probe _ _).trans (ite_eq_right hv))

theorem delta_product (j : T.Choices) (ρ : ↥T.reps) :
    (T.branch j).T.delta ρ.val = ∏ v, (T.place v).entry (j v) (T.labels ρ v) := by
  refine Eq.trans ?_ (T.inducing j (T.probe (T.labels ρ)))
  rw [sum_eq_single_of_mem ρ (mem_univ _), test_probe, ite_eq_left rfl, mul_one]
  intro τ _ hτ
  rw [test_probe, ite_eq_right (T.labels.injective.ne hτ), mul_zero]

/-- A nonzero product occurs at a unique class, even when the displayed
classes form a proper subset of the local product. -/
theorem support (j : T.Choices) (a : T.Tuple) :
    (∀ v, (T.place v).entry (j v) (a v) ≠ 0) ↔
      ∃! ρ : ↥T.reps, T.labels ρ = a ∧ ρ.val ∈ (T.branch j).T.delta.support := by
  constructor
  · intro ha
    have hp : (∏ v, (T.place v).entry (j v) (a v)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun v _ => ha v
    have hx : ∃ ρ, T.labels ρ = a := by
      by_contra! hn
      apply hp
      refine (T.inducing j (T.probe a)).symm.trans (sum_eq_zero fun ρ _ => ?_)
      rw [test_probe, ite_eq_right (hn ρ), mul_zero]
    obtain ⟨ρ, rfl⟩ := hx
    exact ⟨ρ, ⟨rfl, Finsupp.mem_support_iff.mpr (by rw [T.delta_product]; exact hp)⟩,
      fun τ hτ => T.labels.injective hτ.1⟩
  · rintro ⟨ρ, ⟨rfl, hρ⟩, _⟩ v
    have hn := Finsupp.mem_support_iff.mp hρ
    rw [T.delta_product] at hn
    exact prod_ne_zero_iff.mp hn v (mem_univ _)

theorem delta_zero_iff (j : T.Choices) :
    (T.branch j).T.delta = 0 ↔ ∃ v, ∀ f, (T.place v).row (j v) f = 0 := by
  constructor
  · intro hz
    by_contra! hn
    choose f hf using hn
    apply (prod_ne_zero_iff.mpr (fun v (_ : v ∈ univ) => hf v))
    rw [← T.inducing, hz]
    simp
  · rintro ⟨v,hv⟩
    ext ρ
    by_cases hρ : ρ ∈ T.reps
    · rw [T.delta_product j ⟨ρ,hρ⟩, Finsupp.zero_apply]
      exact prod_eq_zero (mem_univ v) (hv _)
    · exact Finsupp.notMem_support_iff.mp (fun h => hρ (T.covers j h))

/-- When the product survives, no place can have a row outside the span of
its ordinary character block. -/
theorem local_expansion (j : T.Choices) (hne : (T.branch j).T.delta ≠ 0)
    (v : ↥(L.atLevi M).V) (f : (T.place v).source.Test) :
    (T.place v).row (j v) f =
      ∑ a, (T.place v).entry (j v) a * (T.place v).trace a f := by
  apply PlaceInverse.expand
  intro g hg
  have hall := mt (T.delta_zero_iff j).mpr hne
  push Not at hall
  choose b hb using hall
  let u := Function.update b v g
  have hzero : (∏ w, (T.place w).row (j w) (u w)) = 0 := by
    rw [← T.inducing]
    refine sum_eq_zero fun ρ _ => ?_
    rw [T.factor, prod_eq_zero (mem_univ v) (by simp [u, hg]), mul_zero]
  obtain ⟨w, _, hw⟩ := prod_eq_zero_iff.mp hzero
  by_cases he : w = v
  · subst w
    simpa [u] using hw
  · exact (hb w (by simpa [u, he] using hw)).elim

theorem transferred_zero (j : T.Choices) (v : ↥(L.atLevi M).V)
    (hv : ∀ f, (T.place v).row (j v) f = 0) : (T.branch j).transferred = 0 := by
  apply LinearMap.ext
  intro f
  rw [CompoundBranch.transferred_eq, (T.delta_zero_iff j).mpr ⟨v,hv⟩]
  simp

end ProductInversion
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.PlaceInverse.entry
