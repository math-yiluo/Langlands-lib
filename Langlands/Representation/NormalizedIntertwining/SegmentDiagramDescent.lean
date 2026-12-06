import Langlands.Representation.NormalizedIntertwining.RationalFamilyDescent

/-!
# Restriction to the image in the segment diagram

The cleared cocycle and descent along a chart-constant surjection produce
the presentation of the normalized family on the reversal image used in
Mœglin–Waldspurger, §I.11.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The family `Q` presents the precomposition of the family specified by `H`
with `E`. Denominators are cleared at every parameter, before evaluation of
the resulting induced functions. -/
def IsImageCompositionPresentation
    {T : F.TopologicalData} {N : ℕ} {ι : Type} [Fintype ι]
    {B C D : BlockShape N} {π : Blocks.{uF, uV} T B} {J : Blocks.{uF, uV} T C}
    {ρ : Blocks.{uF, uV} T D}
    {lam : (ι → ℂ) → Fin B.length → ℂ} {μ : (ι → ℂ) → Fin C.length → ℂ}
    {η : (ι → ℂ) → Fin D.length → ℂ}
    (H : RationalFamily π ρ lam η → Prop)
    (E : ∀ t, InducedMap T C J (μ t) π (lam t))
    (Q : RationalFamily J ρ μ η) : Prop :=
  ∃ R, H R ∧ ∀ t (f : induced T C J (μ t)) (g : GeneralLinear N F.Carrier),
    R.denAt t • inducedEval (Q.num t f) g = Q.denAt t • inducedEval (R.num t (E t f)) g

set_option maxHeartbeats 1000000 in
/-- The image family is regular wherever the full composite is regular,
and its regular values give the full composite after the reversal surjection. -/
theorem restrictedImageComposition (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (w σ : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (lam : (ι → ℂ) → Fin B.length → ℂ) (μ : (ι → ℂ) → Fin C.length → ℂ)
    (D : ∀ t, InducedMap F.canonicalTopologicalData B π (lam t) J (μ t))
    (E : ∀ t, InducedMap F.canonicalTopologicalData C J (μ t) (permutedBlocks w π)
      (permutedParameter w (lam t)))
    (hD : ∀ t, Function.Surjective (D t))
    (d : CompactChart F.canonicalTopologicalData B π →ₗ[ℂ] CompactChart F.canonicalTopologicalData C J)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f))
    (e : CompactChart F.canonicalTopologicalData C J →ₗ[ℂ]
      CompactChart F.canonicalTopologicalData (permutedShape B w) (permutedBlocks w π))
    (he : ∀ t f, compactRestriction (E t f) = e (compactRestriction f)) :
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν w π) lam
    let H₄ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (σ * w) π) lam
    let H₆ : RationalFamily (permutedBlocks w π) (permutedBlocks (σ * w) π)
        (fun t => permutedParameter w (lam t)) (fun t => permutedParameter (σ * w) (lam t)) → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w) σ (permutedBlocks w π)) (fun t => permutedParameter w (lam t))
    let HN := IsImageCompositionPresentation H₆ E
    (∀ L, H₂ L → ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t)) →
    (∃ L, H₂ L) → (∃ R, H₆ R) →
    (∀ t, IsHolomorphicAt H₄ t → IsHolomorphicAt HN t) ∧
      ∀ t A₄ Aσ, IsValueAt H₄ t A₄ → IsValueAt HN t Aσ →
        (Aσ.comp (D t) : InducedMap F.canonicalTopologicalData B π (lam t)
          (permutedBlocks (σ * w) π) (permutedParameter (σ * w) (lam t))) = A₄ := by
  intro H₂ H₄ H₆ HN hfactor hL hR
  obtain ⟨L, hL⟩ := hL
  refine ⟨?_, ?_⟩
  · intro t hP
    obtain ⟨P, hP, htP⟩ := hP
    obtain ⟨R, hR⟩ := hR
    have hc (r : ι → ℂ) := restrictedCocycle hC ψ ν π hπ w σ lam L R P hL hR hP r
    obtain ⟨Q, hden, hQ⟩ :=
      RationalFamily.exists_factorThrough_composition L R P D E hD d hd e he (hfactor L hL) hc
    refine ⟨Q, ⟨R, hR, fun r f g => ?_⟩, ?_⟩
    · exact congrArg (fun A => inducedEval (A f) g) (hQ r)
    · change regularEval F.canonicalTopologicalData Q.den t ≠ 0
      rw [hden]
      exact htP
  · intro t A₄ Aσ hA₄ hAσ
    obtain ⟨P, hP, htP, rfl⟩ := hA₄
    obtain ⟨Q, ⟨R, hR, hQ⟩, htQ, rfl⟩ := hAσ
    have hc (r : ι → ℂ) := restrictedCocycle hC ψ ν π hπ w σ lam L R P hL hR hP r
    have hQ' (r : ι → ℂ) : R.denAt r • Q.num r = Q.denAt r • (R.num r).comp (E r) := by
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro f
      exact Subtype.ext (Subtype.ext (funext (hQ r f)))
    exact RationalFamily.value_comp_of_cleared_factor L R P D E d hd Q (hfactor L hL)
      hc hQ' htP htQ

set_option maxHeartbeats 3000000 in
/-- Assemble the segment diagram from holomorphy of its full operators, the reversal
factorization, and the range of the normalized operator for `w * w'` at `s`. -/
theorem segmentDiagram_of_reversalFactorization (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (w' w σ : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ) (μ : (ι → ℂ) → Fin C.length → ℂ) (s : ι → ℂ)
    (D : ∀ t, InducedMap F.canonicalTopologicalData (permutedShape B w') (permutedBlocks w' π)
      (permutedParameter w' (θ t)) J (μ t))
    (E : ∀ t, InducedMap F.canonicalTopologicalData C J (μ t)
      (permutedBlocks (w * w') π) (permutedParameter (w * w') (θ t)))
    (hD : ∀ t, Function.Surjective (D t)) (hE : ∀ t, Function.Injective (E t))
    (d : CompactChart F.canonicalTopologicalData (permutedShape B w') (permutedBlocks w' π) →ₗ[ℂ]
      CompactChart F.canonicalTopologicalData C J)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f))
    (e : CompactChart F.canonicalTopologicalData C J →ₗ[ℂ]
      CompactChart F.canonicalTopologicalData (permutedShape B (w * w')) (permutedBlocks (w * w') π))
    (he : ∀ t f, compactRestriction (E t f) = e (compactRestriction f)) :
    let lam := fun t => permutedParameter w' (θ t)
    let wlam := fun t => permutedParameter (w * w') (θ t)
    let σwlam := fun t => permutedParameter (σ * w * w') (θ t)
    let H₁ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν w' π) θ
    let H₂ : RationalFamily (permutedBlocks w' π) (permutedBlocks (w * w') π) lam wlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') w (permutedBlocks w' π)) lam
    let H₃ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (w * w') π) θ
    let H₄ : RationalFamily (permutedBlocks w' π) (permutedBlocks (σ * w * w') π) lam σwlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') (σ * w) (permutedBlocks w' π)) lam
    let H₅ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (σ * w * w') π) θ
    let H₆ : RationalFamily (permutedBlocks (w * w') π)
        (permutedBlocks (σ * w * w') π) wlam σwlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B (w * w')) σ (permutedBlocks (w * w') π)) wlam
    let HN := IsImageCompositionPresentation H₆ E
    (∀ L, H₂ L → ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t)) →
    (∃ R, H₆ R) →
    IsHolomorphicAt H₂ s →
    (∃ A₄, IsValueAt H₄ s A₄ ∧ A₄ ≠ 0) →
    (∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ → letI := F.canonicalTopologicalData.topology
      A₂.range = A₃.range) →
    (∀ t A₂, IsValueAt H₂ t A₂ → letI := F.canonicalTopologicalData.topology
      (E t).range = A₂.range) ∧
    (∀ t A₁ A₂ A₃ A₄ A₅ Aσ, IsValueAt H₁ t A₁ → IsValueAt H₂ t A₂ → IsValueAt H₃ t A₃ →
      IsValueAt H₄ t A₄ → IsValueAt H₅ t A₅ → IsValueAt HN t Aσ →
      A₂.comp A₁ = A₃ ∧ A₄.comp A₁ = A₅ ∧ ∀ f h, E t h = A₂ f → Aσ h = A₄ f) ∧
    IsHolomorphicAt H₄ s ∧ IsHolomorphicAt HN s ∧
    ∀ A₃ Aσ, IsValueAt H₃ s A₃ → IsValueAt HN s Aσ →
      (∀ f, ∃ h, E s h = A₃ f) ∧ (∀ h, ∃ f, E s h = A₃ f) ∧ Aσ ≠ 0 := by
  intro lam wlam σwlam H₁ H₂ H₃ H₄ H₅ H₆ HN hfactor h₆ h₂ h₄ h₃image
  obtain ⟨L, hL, hsL⟩ := h₂
  have hπ' (i : Fin (permutedShape B w').length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (permutedBlocks w' π i).representation ∧
        (permutedBlocks w' π i).IsAdmissible := hπ (w'⁻¹ i)
  obtain ⟨hNhol, hNcomp⟩ :=
    restrictedImageComposition hC ψ ν (permutedBlocks w' π) hπ' J w σ lam μ
      D E hD d hd e he hfactor ⟨L, hL⟩ h₆
  have h₂eq (t) (A₂) (hA₂ : IsValueAt H₂ t A₂) : A₂ = (E t).comp (D t) := by
    obtain ⟨L, hL, htL, rfl⟩ := hA₂
    exact hfactor L hL t htL
  obtain ⟨A₄s, hA₄s, hA₄nz⟩ := h₄
  have h₄hol : IsHolomorphicAt H₄ s := by
    obtain ⟨P, hP, hsP, _⟩ := hA₄s
    exact ⟨P, hP, hsP⟩
  let := F.canonicalTopologicalData.topology
  have h₂range (t) (A₂) (hA₂ : IsValueAt H₂ t A₂) : (E t).range = A₂.range := by
    rw [h₂eq t A₂ hA₂]
    apply Subrepresentation.toSubmodule_injective
    ext z
    change (∃ h, E t h = z) ↔ (∃ f, E t (D t f) = z)
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨f, hf⟩ := hD t h
      exact ⟨f, congrArg (E t) hf⟩
    · rintro ⟨f, rfl⟩
      exact ⟨D t f, rfl⟩
  refine ⟨h₂range, ?_, h₄hol, hNhol s h₄hol, ?_⟩
  · intro t A₁ A₂ A₃ A₄ A₅ Aσ hA₁ hA₂ hA₃ hA₄ hA₅ hAσ
    refine ⟨restrictedCocycle_value hC ψ ν π hπ w' w θ t A₁ A₂ A₃ hA₁ hA₂ hA₃,
      restrictedCocycle_value hC ψ ν π hπ w' (σ * w) θ t A₁ A₄ A₅ hA₁ hA₄ hA₅, ?_⟩
    intro f h hf
    rw [h₂eq t A₂ hA₂] at hf
    have hh : h = D t f := hE t hf
    exact (congrArg Aσ hh).trans (congrArg (fun A => A f) (hNcomp t A₄ Aσ hA₄ hAσ))
  · intro A₃ Aσ hA₃ hAσ
    have hA₂ : IsValueAt H₂ s (L.value s) := ⟨L, hL, hsL, rfl⟩
    have hA₃range := (h₂range s _ hA₂).trans (h₃image _ A₃ hA₂ hA₃)
    refine ⟨?_, ?_, ?_⟩
    · intro f
      have hf : A₃ f ∈ (E s).range := by rw [hA₃range]; exact ⟨f, rfl⟩
      exact hf
    · intro h
      have hh : E s h ∈ A₃.range := by rw [← hA₃range]; exact ⟨h, rfl⟩
      obtain ⟨f, hf⟩ := hh
      exact ⟨f, hf.symm⟩
    · intro hzero
      apply hA₄nz
      have hcomp := hNcomp s A₄s Aσ hA₄s hAσ
      rw [hzero] at hcomp
      exact hcomp.symm.trans (Representation.IntertwiningMap.zero_comp _ _ _ (D s))

end Langlands.NormalizedIntertwining
