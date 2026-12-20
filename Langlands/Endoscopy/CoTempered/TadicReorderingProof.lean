import Langlands.Endoscopy.CoTempered.TadicReordering
import Langlands.Representation.ScalarSubReduction

/-! # Detecting a constituent of the product of heads by its exponents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis StandardModules ScalarSubReduction
open scoped Classical

universe g r l

namespace StandardModules
variable {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {H H₀ : LocalGroup.{g}} {k : ℕ} {d m : HalfMultisegment Λ}

theorem exponentSquare_reorder (hd : ∀ ρ, S.deg (S.dual ρ) = S.deg ρ)
    (m d : HalfMultisegment Λ) :
    S.exponentSquare (m + S.positive d) = S.exponentSquare m + S.exponentSquare d := by
  have hp : S.exponentSquare (S.positive d) = S.exponentSquare d := by
    induction d using Multiset.induction_on with
    | empty => simp [positive, exponentSquare]
    | @cons s d ih =>
      by_cases hz : s.mid = 0
      · simp [positive, exponentSquare, hz] at ih ⊢
        exact ih
      · by_cases hn : s.mid < 0 <;>
          simp [positive, exponentSquare, hz, hn, size, hd] at ih ⊢ <;> exact ih
  rw [← hp]
  simp [exponentSquare]

private theorem positive_reorder (hm : m.Positive) : (m + S.positive d).Positive := by
  intro s hs
  rcases Multiset.mem_add.mp hs with h | h
  · exact hm s h
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp h
  have hz := (Multiset.mem_filter.mp ht).2
  split
  · change 0 < -t.mid
    omega
  · omega

private theorem occurs_head {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Representation ℂ H.X V} {π : H.Irr.{g,r}} (h : HasHead R π) :
    Occurs R π := by
  obtain ⟨q, hq, _⟩ := h
  refine ⟨⊤, q.comp (inclusion _ ⊤), fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hq w
  exact ⟨⟨v, trivial⟩, rfl⟩

private theorem leading_bound {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Representation ℂ H.X V} {π ρ : H.Irr.{g,r}} {w : H.Irr.{g,r} → ℕ} {n : ℕ}
    (h : Leading R w n π) (hρ : Occurs R ρ) : w ρ ≤ n := by
  rcases h.2.2 ρ hρ with rfl | hlt
  · exact h.2.1.le
  · exact hlt.le

end StandardModules

theorem tadicReordering : TadicReorderingStatement.{g,r,l} := by
  intro Λ S H H₀ k w A hd
  have bound (γ : (S.linear k).Irr.{g,r}) (π₀ : H₀.Irr.{g,r}) (π : H.Irr.{g,r})
      (cover : HasReordering w A γ π₀)
      (h : Occurs (singleInd A γ π₀) π) : w.large π ≤ w.small π₀ + w.linear γ := by
    obtain ⟨K,K₀,d,m,D,U,T,τ₀,_,_,_,R⟩ := cover
    obtain ⟨L,_,top,exchange⟩ := R.exchange
    obtain ⟨σ,hσ,hπ⟩ := (exchange π).mp
      ⟨γ, π₀, occurs_head R.gl.1, occurs_head R.small.1, h⟩
    obtain ⟨ρ,hρ⟩ := top σ hσ
    rw [R.small.2.1, R.gl.2.1, ← exponentSquare_reorder hd]
    exact leading_bound hρ hπ
  refine ⟨bound, ?_⟩
  intro K K₀ d D T compat γ π₀ m τ₀ σ hγ hπ₀ hσ
  obtain ⟨hm,ht,U,hu,hhead⟩ := hπ₀
  obtain ⟨R,cover⟩ := compat γ π₀ m τ₀ U hγ hm ht hu hhead
  obtain ⟨L,hl,top,exchange⟩ := R.exchange
  obtain ⟨π,hπ⟩ := top σ hσ
  refine ⟨π, ⟨positive_reorder hm, R.tempered σ hσ, L, hl, hπ.1⟩, ?_⟩
  obtain ⟨γ',π₀',hg,hs,h⟩ := (exchange π).mpr ⟨σ, hσ, occurs_head hπ.1⟩
  have hbound := bound γ' π₀' π (cover γ' π₀' hg hs) h
  rw [hπ.2.1, exponentSquare_reorder hd] at hbound
  have hg' := leading_bound R.gl hg
  have hs' := leading_bound R.small hs
  have eqg := (R.gl.2.2 γ' hg).resolve_right (by omega)
  have eqs := (R.small.2.2 π₀' hs).resolve_right (by omega)
  exact eqg ▸ eqs ▸ h

end Langlands.Endoscopy.CoTempered
