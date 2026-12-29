import Langlands.Endoscopy.Classification.LocalPrincipalTransportValue

/-! # From transport of individual orbits to descent of coset tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis SimultaneousTransfer BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

private theorem value_miss {x : Orbit G θ} {f : SchwartzBruhat G.X}
    (h : ¬ x.Meets f) : x.value f = 0 := by
  let _ := x.second
  have hz : weightedOrbit (TwistedSpace.ofAut θ) x.point le_rfl 1 f = 0 := by
    funext q
    obtain ⟨t,rfl⟩ := Quotient.exists_rep q
    have ht : (TwistedSpace.ofAut θ).centralizer x.point ≤ (1 : G.X →* ℂˣ).ker :=
      fun _ _ => rfl
    rw [weightedOrbit, dite_eq_left ht]
    exact (one_mul _).trans (not_ne_iff.mp (fun he => h ⟨t, he⟩))
  simp only [Orbit.value, orbital, hz, Pi.zero_apply, integral_zero, mul_zero]

private theorem hits {I : Type*} [Fintype I] (x : I → Orbit G θ)
    (f : SchwartzBruhat G.X) (c : I → ℂ) :
    ∑ i, c i * (x i).value f =
      ∑ i : {i // (x i).Meets f}, c i.val * (x i.val).value f := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => (x i).Meets f),
    Finset.sum_eq_zero (s := Finset.univ (α := {i // ¬ (x i).Meets f}))
      (fun i _ => by rw [value_miss i.property, mul_zero]), add_zero]

private theorem pairs_sum {I T : Type*} [Fintype I] [Fintype T]
    {P : Descent G θ M τ} {z : M.X} {x : I → Orbit G θ} {y : T → Orbit M τ}
    {f : SchwartzBruhat G.X} {φ : SchwartzBruhat M.X} {rel : I → T → Prop}
    (h : P.Pairs z x y f φ rel) (c : I → ℂ) (d : T → ℂ)
    (he : ∀ i j, rel i j → c i = d j) :
    ∑ i, c i * (x i).value f = ∑ j, d j * (y j).value φ := by
  obtain ⟨e, h⟩ := h
  rw [hits x, hits y]
  symm
  exact Fintype.sum_equiv e _ _ fun j => by
    rw [he _ _ (h j).1, (h j).2.value_eq]

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

theorem principalTransport : PrincipalTransportStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A ht s hs φ ψ
  obtain ⟨C, C', χ, hc, hc', hn⟩ := ht s hs φ ψ
  refine ⟨C, C', χ, hc, hc', hn.mono ?_⟩
  intro n h R hR
  obtain ⟨k, L, ι, hf, h₁, h₂⟩ := h R hR
  refine ⟨k, L, ι, hf, ?_, ?_⟩
  · intro a ha t
    have H := pairs_sum (h₁ a ha) (fun i => if i = t then 1 else 0)
      (fun q => if ι q.1 q.2.1 q.2.2 = t then 1 else 0)
      (fun i q hi => by rw [hi])
    simpa [ite_mul, Fintype.sum_sigma] using H
  · intro b a ha
    have H := pairs_sum (h₂ b a ha) (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [one_mul, Fintype.sum_sigma] at H
    rw [← Finset.sum_coe_sort R.target]
    refine H.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [← Finset.sum_coe_sort (L b j).val.target]

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
