import Langlands.Endoscopy.Outer.DescentStatement

/-! # Simultaneous traces by Fourier descent -/

namespace Langlands.Endoscopy.Outer
open HarmonicAnalysis Filter

universe u g q i

/-- At every depth, the transformed contraction still isolates the chosen orbit. -/
private theorem isolates_shrink_inverse {X : Type u} [TopologicalSpace X] {T : Type g} {Q : Type q}
    {D : Chart X T Q} {M : Nilpotents X} {f : SchwartzBruhat X}
    (hD : D.Laws M) (hf : M.Isolates f) (n : ℕ) :
    M.Isolates (D.fourier (D.shrink n (D.inverse f))) := by
  obtain ⟨_, hinv, hreg, hother⟩ := hD
  constructor
  · rw [hreg, hinv, hf.1]
  · intro k
    obtain ⟨c, hc⟩ := hother k n
    rw [hc, hinv, hf.2 k, mul_zero]

/-- A finite family of expansions recovers all the prescribed values eventually. -/
private theorem eventual_traces {X : Type u} [TopologicalSpace X] {T : Type g} {Q : Type q}
    {I : Type i} [Finite I] {D : Chart X T Q} {M : Nilpotents X} {f : SchwartzBruhat X}
    {π : I → T → ℂ} {a : I → ℂ} (hD : D.Laws M) (hf : M.Isolates f)
    (hπ : D.Expands M π (fun j => D.jacobian * a j)) :
    ∀ᶠ n in atTop, ∀ j, π j (D.test n (D.inverse f)) = a j := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨coeff, hexp⟩ := hπ j
  filter_upwards [hexp (D.inverse f)] with n hn
  obtain ⟨hreg, hother⟩ := isolates_shrink_inverse hD hf n
  apply mul_left_cancel₀ hD.1
  simpa only [hreg, hother, mul_one, mul_zero, Finset.sum_const_zero, add_zero] using hn

/-- One depth gives a supported matching triple with all three families of traces. -/
theorem descent : DescentStatement := by
  intro X Y Z _ _ _ T V W Q R I J K _ _ _ A B C D E F coord supported π σ τ a b c
    hiso hfourier hD hE hF hinD hinE hinF hout hscale hsupp hπ hσ hτ
  obtain ⟨f, g, h, hf, hg, hh, hmatch⟩ := hiso
  have hlie := hfourier f g h hmatch
  have hgroup : ∀ᶠ n in atTop, D.Matches E F (D.test n (D.inverse f))
      (E.test n (E.inverse g)) (F.test n (F.inverse h)) := by
    filter_upwards [hinD (D.inverse f), hinE (E.inverse g), hinF (F.inverse h),
      hout (D.inverse f) (E.inverse g) (F.inverse h)] with n hd he hF' ho
    intro t
    cases ht : coord n t with
    | none =>
      obtain ⟨hzero, hleft | hright⟩ := ho t ht
      · rw [hzero, hleft, zero_mul]
      · rw [hzero, hright, mul_zero]
    | some r =>
      rw [hd t r ht, he t r ht, hF' t r ht, hscale n, hlie r, mul_mul_mul_comm]
  have htraces := (eventual_traces hD hf hπ).and
    ((eventual_traces hE hg hσ).and (eventual_traces hF hh hτ))
  obtain ⟨n, hn⟩ := ((hsupp (D.inverse f)).and (hgroup.and htraces)).exists
  exact ⟨D.test n (D.inverse f), E.test n (E.inverse g), F.test n (F.inverse h), hn⟩

end Langlands.Endoscopy.Outer
