import Langlands.Global.AdelicEisensteinRegularizedPairingVanishingStatement
import Langlands.Global.AdelicEisensteinRegularizedPairingDefinedStatement
import Langlands.Global.AdelicEisensteinRegularizedPairingValueVanishingStatement

/-! # Reduction of the vanishing of regularized Levi integrals to its two steps

Lapid 2011, proof of Proposition 5 (§6, p.323), for the Levi component `M_Q`: the regularized
Levi integral of two relative Eisenstein series of square-integrable forms is defined at
`ω = 0` for parameters in general position (`EisensteinRegularizedPairingDefinedStatement`), and
every value it has there is `0` for parameters in general position
(`EisensteinRegularizedPairingValueVanishingStatement`). Together these give
`EisensteinRegularizedPairingVanishingStatement`, with the union of the two exceptional sets and
the larger of the two thresholds.

* `subset_closure_diff_union`: if the trace of `Z₁` on `Y` is closed and the traces of `Z₁` and
  `Z₂` on `Y` have empty interior in `Y`, so has the trace of `Z₁ ∪ Z₂`.
* `EisensteinRegularizedPairingVanishingReductionStatement`: the implication, as a proposition.
* `eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing`: the reduction.
* `eisensteinRegularizedPairingVanishingReduction`: proof of the implication. -/

set_option autoImplicit false

namespace Langlands.Global

/-- If `Y ∩ Z₁` is closed and `Y ∖ Z₁`, `Y ∖ Z₂` are dense in `Y`, then `Y ∖ (Z₁ ∪ Z₂)` is dense
in `Y`: the union of a relatively closed set with empty interior in `Y` and a set with empty
interior in `Y` has empty interior in `Y`. -/
theorem subset_closure_diff_union {X : Type*} [TopologicalSpace X] {Y Z₁ Z₂ : Set X}
    (h₁ : IsClosed (Y ∩ Z₁)) (hd₁ : Y ⊆ closure (Y \ Z₁)) (hd₂ : Y ⊆ closure (Y \ Z₂)) :
    Y ⊆ closure (Y \ (Z₁ ∪ Z₂)) := by
  intro y hy
  rw [mem_closure_iff]
  intro o ho hyo
  obtain ⟨y', hy'o, hy'Y, hy'Z₁⟩ := mem_closure_iff.mp (hd₁ hy) o ho hyo
  obtain ⟨y'', ⟨hy''o, hy''c⟩, hy''Y, hy''Z₂⟩ :=
    mem_closure_iff.mp (hd₂ hy'Y) (o ∩ (Y ∩ Z₁)ᶜ) (ho.inter h₁.isOpen_compl)
      ⟨hy'o, fun h => hy'Z₁ h.2⟩
  exact ⟨y'', hy''o, hy''Y, fun h => h.elim (fun h' => hy''c ⟨hy''Y, h'⟩) hy''Z₂⟩

/-- **Lapid 2011, proof of Proposition 5 (p.323), on the Levi component `M_Q`, as an
implication.** Definedness of the regularized Levi integral of two relative Eisenstein series at
`ω = 0` in general position (`EisensteinRegularizedPairingDefinedStatement`) and the vanishing of
every value there in general position (`EisensteinRegularizedPairingValueVanishingStatement`)
imply `EisensteinRegularizedPairingVanishingStatement`. -/
def EisensteinRegularizedPairingVanishingReductionStatement : Prop :=
  EisensteinRegularizedPairingDefinedStatement →
    EisensteinRegularizedPairingValueVanishingStatement →
      EisensteinRegularizedPairingVanishingStatement

/-- **Lapid 2011, proof of Proposition 5 (p.323), on the Levi component `M_Q`.** Definedness of
the regularized Levi integral of two relative Eisenstein series at `ω = 0` in general position
(`EisensteinRegularizedPairingDefinedStatement`) and the vanishing of every value there in
general position (`EisensteinRegularizedPairingValueVanishingStatement`) give
`EisensteinRegularizedPairingVanishingStatement`. The exceptional set is the union `Z_A ∪ Z_B`
of the two exceptional sets and the threshold for a compact set is the larger of the two
thresholds. -/
theorem eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing
    (hA : EisensteinRegularizedPairingDefinedStatement)
    (hB : EisensteinRegularizedPairingValueVanishingStatement) :
    EisensteinRegularizedPairingVanishingStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D hρ K hKmax hK₀ hK hKpos N d rho hsmooth hcalc hrho
    Kinf SQ S₁ S₂ h₁ h₂ hne J L₁ L₂ hL₁ hL₂ ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁
    t₂ E₂ D₂ hD₂ hmer₂ hreg₂ haut₂ n₁ n₂ e₁ e₂ Y
  obtain ⟨ZA, hZAc, hZAd, hZA⟩ := hA F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth
    hcalc hrho SQ S₁ S₂ h₁ h₂ hne ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁ t₂ E₂ D₂ hD₂ hmer₂
    hreg₂ haut₂ n₁ n₂ e₁ e₂
  obtain ⟨ZB, hZBc, hZBd, hZB⟩ := hB F G T i ν hG hi hν D hρ K hKmax hK₀ hK hKpos rho hsmooth
    hcalc hrho SQ S₁ S₂ h₁ h₂ hne ψ₁ ψ₂ hψ₁ hψ₂ t₁ E₁ D₁ hD₁ hmer₁ hreg₁ haut₁ t₂ E₂ D₂ hD₂ hmer₂
    hreg₂ haut₂ n₁ n₂ e₁ e₂
  refine ⟨ZA ∪ ZB, ?_, subset_closure_diff_union hZAc hZAd hZBd, ?_⟩
  · rw [Set.inter_union_distrib_left]
    exact hZAc.union hZBc
  · intro C hC
    obtain ⟨cA, hcA⟩ := hZA C hC
    obtain ⟨cB, hcB⟩ := hZB C hC
    refine ⟨max cA cB, ?_⟩
    intro y hy hyZ hyD₁ hyD₂ μM hμM n e β hβc hβs x₁ x₂ hx₁ hx₂ Tp hTp
    obtain ⟨v, hv⟩ := hcA y hy (fun h => hyZ (Or.inl h)) hyD₁ hyD₂ μM hμM n e β hβc hβs x₁ x₂ hx₁ hx₂ Tp
      (fun α hα => (le_max_left cA cB).trans_lt (hTp α hα))
    obtain rfl := hcB y hy (fun h => hyZ (Or.inr h)) hyD₁ hyD₂ μM hμM n e β hβc hβs x₁ x₂ hx₁ hx₂ Tp
      (fun α hα => (le_max_right cA cB).trans_lt (hTp α hα)) v hv
    exact hv

/-- Proof of `EisensteinRegularizedPairingVanishingReductionStatement`. -/
theorem eisensteinRegularizedPairingVanishingReduction :
    EisensteinRegularizedPairingVanishingReductionStatement :=
  eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing

end Langlands.Global
