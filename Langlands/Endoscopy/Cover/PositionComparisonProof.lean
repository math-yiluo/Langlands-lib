import Langlands.Endoscopy.Cover.PositionComparison
import Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction

/-! # Evaluation of the third-factor cocycle in the auxiliary L-group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory CanonicalEmbedding

universe u

private theorem auxiliary_identity {D : Type*} [CommGroup D] (x y k u : D) :
    y = k * u / (x / y) * (x / k * u⁻¹) := by
  rw [← div_eq_mul_inv, ← div_mul_eq_div_div, div_mul_div_cancel', div_div_cancel]

private theorem auxiliary_ratio {Γ M N W : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup M] [AddCommGroup N] [Group W] [TopologicalSpace W]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} {q : W →ₜ* Γ}
    {A B C : Type u} [Group A] [Group B] [TopologicalSpace B] [Group C]
    {f : Representation.IntertwiningMap τ ρ} {p : B →* W} {j : AnalyticDual ρ →* B}
    {tG tH tr tx : TwoCocycle ρ} {g : weilPullback tG q →ₜ* B} {h : weilPullback tH q →ₜ* B}
    {k : ParameterCochain (tr / tx) q} (hg : IsTorusLMap p j g) (hk : HasSectionRatio j g h 1 1 k)
    {i : A →* B} {ξ : A →* C} {jA : AnalyticDual ρ →* A} {j₁ : AnalyticDual τ →* C}
    {h₀ : W → C} {u₀ : W → AnalyticDual τ} (hi : Function.Injective i)
    (hj : Function.Injective j₁) (hjA : ∀ z, i (jA z) = j z)
    (hξ : ∀ z, ξ (jA z) = j₁ (analyticPull f z))
    (hh : ∀ w, ∃ y : A, i y = h (weilPoint tH q 1 w) ∧ ξ y = j₁ (u₀ w)⁻¹ * h₀ w)
    {rG rH : W → AnalyticDual ρ} {r : ParameterCochain tr q} (hr : ∀ w, r.val w = rG w / rH w)
    {a : ordinaryCocycles τ q}
    (ha : ∀ w, a.val w = analyticPull f (k.val w) * u₀ w / analyticPull f (r.val w)) :
    ∀ c, IsAuxiliaryRatio f i ξ j₁ g h₀ rG rH c ↔ c = ⇑a.val := by
  have hy : IsAuxiliaryRatio f i ξ j₁ g h₀ rG rH a.val := by
    intro w
    obtain ⟨y, hy, he⟩ := hh w
    have hw : h (weilPoint tH q 1 w) = j (k.val w) * g (weilPoint tG q 1 w) := by
      simpa only [map_one, inv_one, one_mul, mul_one] using hk w
    have hv : g (weilPoint tG q (rG w) w) = j (rG w) * g (weilPoint tG q 1 w) := by
      rw [← hg.1, ← map_mul, weilPoint_mul]
      simp only [map_one, smul_one, NormalizedTwoCocycle.one_left, mul_one, one_mul]
    refine ⟨jA (rG w / k.val w) * y, ?_, ?_⟩
    · rw [map_mul, hjA, hy, hw, ← mul_assoc, ← map_mul, div_mul_cancel, hv]
    · rw [map_mul, hξ, he, ← mul_assoc _ _ (h₀ w), ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      rw [ha, hr, map_div, map_div]
      exact auxiliary_identity _ _ _ _
  intro c
  refine ⟨fun hc => ?_, fun hc => hc.symm ▸ hy⟩
  funext w
  obtain ⟨y, hiy, hcy⟩ := hc w
  obtain ⟨y', hiy', hay⟩ := hy w
  rw [hi (hiy.trans hiy'.symm)] at hcy
  exact hj (mul_right_cancel (hcy.symm.trans hay))

/-- Identification of the ordinary parameter on the auxiliary torus by its two images. -/
theorem positionComparison : PositionComparisonStatement := by
  intro hpos hrel he Γ M N W _ _ _ _ _ _ ρ τ f q B _ _ _ p j hj hc tG tH tr tx ht g h hg hh
    S S₁ Z _ _ _ _ _ P lam u₀ J htor L hP d hL hJ hn hd hd₁ hT n _ x y hx hy
    U U₁ R X X₁ v w₀ b π v₁ position
  have hsec := hpos hrel he ρ q p j hj hc tG tH tr tx ht g h hg hh
  obtain ⟨k, hk, _⟩ := hsec.2.1 1 1
  have hI : ∃! I, position I := (hsec.2.2 k hk).2.2 L hL hd hT n x y hx hy
  obtain ⟨u₁, hu, hμ, hcompare⟩ := htor L hP hL hJ hn hd hd₁ hT n x y tr hx hy
  refine ⟨u₁, hu, hμ, hI, ?_⟩
  intro A C _ _ i ξ jA j₁ h₀ hi hj₁ hiA hξ haux rG rH r hr
  obtain ⟨hχ, _, a, ha, hcentral, heq⟩ := hcompare r k
  refine ⟨a, auxiliary_ratio hg hk hi hj₁ hiA hξ haux hr ha, hcentral, hχ, ?_⟩
  intro χ I μ hroot hposition hcorrection
  exact heq χ I μ hroot (hposition 1 1 k hk) hcorrection

end Langlands.Endoscopy.Cover
