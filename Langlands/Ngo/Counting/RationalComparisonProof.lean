import Langlands.Ngo.Counting.RationalComparison

namespace Langlands.Ngo.Counting

open MulAction TwistedCoset Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r

/-- Compare representatives using just the two rational actions. -/
theorem rationalComparison : RationalComparisonStatement.{u,v,w,t,r} := by
  intro Γ _ B _ _ X _ _ x R hR G _ σ Y _ θ hθ E f hE y horbit
  let z : RationalClasses B x → fixedPoints Γ X :=
    fun c => ⟨(R c).val • x.val, (R c).property⟩
  have lift : ∀ c, ∃ g : G, g • y = (f (z c)).val := fun c =>
    (horbit (z c)).mp ⟨(R c).val, rfl⟩
  choose g hg using lift
  have hf : ∀ a : G, a⁻¹ * σ a ∈ stabilizer G y ↔ θ (a • y) = a • y := by
    intro a
    change (a⁻¹ * σ a) • y = y ↔ _
    rw [mul_smul, inv_smul_eq_iff, hθ, show θ y = y from (f x).property]
  refine ⟨g, fun c => ⟨_, (hf (g c)).mpr ?_⟩, hg, fun _ => rfl, ?_⟩
  · rw [hg]
    exact (f (z c)).property
  intro a ha
  obtain ⟨p, hp⟩ := f.surjective ⟨a • y, (hf a).mp ha⟩
  have ep : (f p).val = a • y := congrArg Subtype.val hp
  have hpx : p.val ∈ orbit B x.val := (horbit p).mpr ⟨a, ep.symm⟩
  let d : RationalPoint B x := ⟨p.val, hpx, p.property⟩
  let c₀ : RationalClasses B x := Quotient.mk _ d
  refine ⟨c₀, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Quotient.exact (show rationalClass B x (R c₀) =
      Quotient.mk _ d from hR c₀)
    refine ⟨E b, ?_⟩
    rw [hg, ← ep]
    exact (hE b p (z c₀)).mp hb
  · rintro c ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := E.surjective b
    rw [hg, ← ep] at hb
    exact (hR c).symm.trans (Quotient.sound ⟨b, (hE b p (z c)).mpr hb⟩)

end Langlands.Ngo.Counting
