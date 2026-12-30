import Langlands.Endoscopy.Tempered.CriticalOddStatement

/-! # Testing the opposite singleton plane by its determinant -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Coefficient

universe i w u j v t z

private theorem ofVanishing {I : Type i} [Fintype I] (S : Signs I)
    (h : ∀ a : S.raw, a.val = 0) : CriticalTrace.ConnectedSigns.{i,t,z} S := by
  refine ⟨h, ?_⟩
  intro W₀ _ L P _ ψ d
  have connected (g : ψ.centralizer) : g ∈ Subgroup.connectedComponentOfOne ψ.centralizer := by
    rw [← d.kernel]
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (h (d.det g).toAdd)
  constructor
  · apply le_antisymm
    · rintro x ⟨g, _, rfl⟩
      exact g.property
    · intro x hx
      exact ⟨⟨x, hx⟩, connected _, rfl⟩
  · have trivial (x : ψ.Components) : x = 1 := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ψ.componentKernel x
      apply (QuotientGroup.eq_one_iff g).2
      exact (le_sup_left : Subgroup.connectedComponentOfOne ψ.centralizer ≤ ψ.componentKernel)
        (connected g)
    exact ⟨fun x y => (trivial x).trans (trivial y).symm⟩

theorem criticalOdd : CriticalOddStatement.{i,w,u,j,v,t,z} := by
  intro I _ W _ _ D pattern card
  obtain ⟨k, all⟩ := Fintype.card_eq_one_iff.mp card
  obtain ⟨i, bad, mult, _⟩ := pattern
  have same (a : I) : a = i := (all a).trans (all i).symm
  have wrong : D.sign i ≠ D.target := bad
  constructor
  · apply ofVanishing
    intro a
    funext r
    rw [same r]
    exact a.property.1 i (fun act => bad act.1)
  intro C J Ω _ U e b here char ne S
  have opp : U.target b ≠ D.target := fun h => ne (U.distinguish b e char (h.trans here.symm))
  have good : D.sign i = U.target b := by
    revert wrong opp
    cases D.target <;> cases D.sign i <;> cases U.target b <;> simp
  have act (a : I) : S.Active a := by
    rw [same a]
    exact ⟨good, D.positive _⟩
  have special : S.special = true ↔ D.series = .arthur ∧ D.target = true := by
    change (match D.series with | .arthur => !U.target b | .mok => false) = true ↔ _
    revert opp
    cases D.series <;> cases D.target <;> cases U.target b <;> simp
  have even (h : ¬ D.OddOrthogonal) (sp : S.special = true) (a : I) : Even (S.dim a) := by
    by_contra odd
    exact h ⟨(special.mp sp).1, (special.mp sp).2, fun r => same r ▸ (same a ▸ odd)⟩
  have zero (h : D.OddOrthogonal) (a : S.raw) : a.val = 0 := by
    have eq := a.property.2 (special.mpr ⟨h.1, h.2.1⟩)
    change ∑ k, a.val k * (S.dim k : ZMod 2) = 0 at eq
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun r _ hr => (hr (same r)).elim)] at eq
    funext r
    rw [same r]
    exact (mul_eq_zero.mp eq).resolve_right (fun he => h.2.2 i (ZMod.natCast_eq_zero_iff_even.mp he))
  refine ⟨⟨⟨i, mult⟩, fun a => ⟨(act a).1, Or.inr ?_⟩⟩, ⟨?_, ?_⟩, even, ?_⟩
  · rw [same a]
    exact mult
  · rintro ⟨a, refl⟩ h
    have h₀ := refl i
    rw [zero h a, Pi.zero_apply] at h₀
    exact zero_ne_one h₀
  · intro h
    refine ⟨⟨fun _ => 1, (fun r off => (off (act r)).elim), ?_⟩, fun _ => rfl⟩
    intro sp
    change ∑ r, (1 : ZMod 2) * (S.dim r : ZMod 2) = 0
    exact Finset.sum_eq_zero fun r _ => by rw [one_mul, ZMod.natCast_eq_zero_iff_even.mpr (even h sp r)]
  · intro h
    rw [h.2.1] at opp
    exact ⟨Bool.eq_false_iff.mpr opp, special.mpr ⟨h.1, h.2.1⟩, ofVanishing S (zero h)⟩

end Langlands.Endoscopy.Tempered
