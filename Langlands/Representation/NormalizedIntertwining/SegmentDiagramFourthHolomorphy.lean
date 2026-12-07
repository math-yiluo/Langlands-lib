import Langlands.Representation.NormalizedIntertwining.SegmentDiagramDescent
import Langlands.Representation.NormalizedIntertwining.RestrictedCancellation
import Langlands.Representation.NormalizedIntertwining.RationalFamilyDescent

/-!
# Holomorphy of the fourth operator of the segment diagram

In the segment diagram, `A₄ = N(σw, w'π', w'λ'(t))` is restricted along the affine map
`t ↦ w'λ'(t)`. Under `NormalizedCocycleStatement`, its holomorphy at `s` follows from the
cancellation of vanishing denominators once the numerator of every restricted presentation
vanishes wherever its denominator does.
The cleared cocycle relation `H₅ = H₄ ∘ H₁`, with `H₅` holomorphic, makes the numerator kill
the image of `A₁`. The cleared relation `H₄ = H₆ ∘ H₂` and the factorization `H₂ = E ∘ D`
make it kill the kernel of the reversal quotient `D`. At common regular points the latter
relation gives `A₄ = A₆ ∘ E ∘ D = N_σ ∘ D`, where `N_σ = A₆ ∘ E` acts on the reversal image
model. The image of `A₁` and the kernel of `D` span the source by `A₃ = A₂ ∘ A₁`, the
injectivity of `E` in `A₂ = E ∘ D`, and `Im A₂ ⊆ Im A₃`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

namespace RationalFamily

variable {T : F.TopologicalData} {ι : Type} [Fintype ι] {N : ℕ} {B₀ B₁ B₂ B₃ : BlockShape N}
  {π₀ : Blocks.{uF, uV} T B₀} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
  {π₃ : Blocks.{uF, uV} T B₃}
  {θ₀ : (ι → ℂ) → Fin B₀.length → ℂ} {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ}
  {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ} {θ₃ : (ι → ℂ) → Fin B₃.length → ℂ}

/-- In a cleared composition `P = R ∘ L` whose regular values of `L` factor as `E ∘ D`, with
`D` surjective and given by one map on the compact charts, the numerator of `P` kills the
kernel of `D` at every parameter, including the zeros of the denominators. -/
theorem num_apply_eq_zero_of_factor (L : RationalFamily π₀ π₃ θ₀ θ₃)
    (R : RationalFamily π₃ π₂ θ₃ θ₂) (P : RationalFamily π₀ π₂ θ₀ θ₂)
    (D : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₁ (θ₁ t))
    (E : ∀ t, InducedMap T B₁ π₁ (θ₁ t) π₃ (θ₃ t))
    (hD : ∀ t, Function.Surjective (D t))
    (d : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₁ π₁)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f))
    (hL : ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t))
    (hc : ∀ t, P.denAt t • (R.num t).comp (L.num t) = (L.denAt t * R.denAt t) • P.num t)
    (t : ι → ℂ) (f : induced T B₀ π₀ (θ₀ t)) (hf : D t f = 0) : P.num t f = 0 := by
  have hUL : IsOpen {r | L.IsRegularAt r} ∧ Dense {r | L.IsRegularAt r} :=
    ⟨(isEntire_regularEval _ L.den).isOpen_ne_zero,
      (isEntire_regularEval _ L.den).dense_ne_zero L.den_ne_zero⟩
  have hUR : IsOpen {r | R.IsRegularAt r} ∧ Dense {r | R.IsRegularAt r} :=
    ⟨(isEntire_regularEval _ R.den).isOpen_ne_zero,
      (isEntire_regularEval _ R.den).dense_ne_zero R.den_ne_zero⟩
  have hU := isOpen_dense_inter hUL hUR
  have hker : ∀ r ∈ {r | L.IsRegularAt r} ∩ {r | R.IsRegularAt r},
      ∀ g, D r g = 0 → P.num r g = 0 := by
    intro r hr g hg
    have hLg : L.num r g = 0 := by
      rw [L.num_eq_smul_value hr.1, hL r hr.1, Representation.IntertwiningMap.smul_apply,
        Representation.IntertwiningMap.comp_apply, hg, map_zero, smul_zero]
    have h := congrArg (fun A => A g) (hc r)
    simp only [Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply, hLg, map_zero, smul_zero] at h
    exact (smul_eq_zero_iff_right (mul_ne_zero hr.1 hr.2)).mp h.symm
  obtain ⟨Q, -, hQ⟩ := P.exists_factorThrough D hD d hd hU.1 hU.2.nonempty hker
  rw [← hQ t f, hf, map_zero]

end RationalFamily

set_option maxHeartbeats 4000000 in
/-- Holomorphy of the fourth operator `A₄ = N(σw, w'π, w'θ(t))` of the segment diagram at
every point of an open set `U` on which `A₁`, `A₂`, `A₃`, `A₅` are holomorphic and the image
of `A₂` lies in that of `A₃`. -/
theorem segmentDiagram_fourth_isHolomorphicAt (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (w' w σ : Equiv.Perm (Fin B.length)) {q : ℕ}
    (θ : (Fin q → ℂ) → Fin B.length → ℂ) (c : Fin B.length → ℂ) (n : Fin B.length → Fin q → ℤ)
    (hθ : ∀ t, θ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (μ : (Fin q → ℂ) → Fin C.length → ℂ)
    (D : ∀ t, InducedMap F.canonicalTopologicalData (permutedShape B w') (permutedBlocks w' π)
      (permutedParameter w' (θ t)) J (μ t))
    (E : ∀ t, InducedMap F.canonicalTopologicalData C J (μ t)
      (permutedBlocks (w * w') π) (permutedParameter (w * w') (θ t)))
    (hD : ∀ t, Function.Surjective (D t)) (hE : ∀ t, Function.Injective (E t))
    (d : CompactChart F.canonicalTopologicalData (permutedShape B w') (permutedBlocks w' π) →ₗ[ℂ]
      CompactChart F.canonicalTopologicalData C J)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f)) :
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
    (∀ L, H₂ L → ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t)) →
    (∃ R, H₆ R) → (∃ Q, H₄ Q) →
    ∀ U : Set (Fin q → ℂ), IsOpen U →
    (∀ t ∈ U, IsHolomorphicAt H₁ t ∧ IsHolomorphicAt H₂ t ∧ IsHolomorphicAt H₃ t ∧
      IsHolomorphicAt H₅ t) →
    (∀ t ∈ U, ∀ A₂ A₃, IsValueAt H₂ t A₂ → IsValueAt H₃ t A₃ →
      ∀ h, ∃ f, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g) →
    ∀ s ∈ U, IsHolomorphicAt H₄ s := by
  intro lam wlam σwlam H₁ H₂ H₃ H₄ H₅ H₆ hfactor hR hex U hU hhol hrange s hs
  obtain ⟨R, hR⟩ := hR
  have hπ' (i : Fin (permutedShape B w').length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (permutedBlocks w' π i).representation ∧
        (permutedBlocks w' π i).IsAdmissible := hπ (w'⁻¹ i)
  refine isHolomorphicAt_restricted_of_vanishing
    (IsNormalizedPresentation F ψ ν (B := permutedShape B w') (σ * w) (permutedBlocks w' π)) lam
    (fun i => c (w'⁻¹ i)) (fun i => n (w'⁻¹ i)) ?_ (fun i => c (w'⁻¹ i)) (fun i => n (w'⁻¹ i)) ?_
    (fun i => c (w'⁻¹ ((σ * w)⁻¹ i))) (fun i => n (w'⁻¹ ((σ * w)⁻¹ i))) ?_ hU hs hex ?_
  · intro t
    funext i
    change θ t (w'⁻¹ i) = _
    rw [hθ]
  · intro t
    funext i
    change θ t (w'⁻¹ i) = _
    rw [hθ]
  · intro t
    funext i
    change θ t (w'⁻¹ ((σ * w)⁻¹ i)) = _
    rw [hθ]
  · intro Q hQ t ht hden
    obtain ⟨⟨R₁, hR₁, hr₁⟩, ⟨L, hL, hrL⟩, ⟨R₃, hR₃, hr₃⟩, ⟨R₅, hR₅, hr₅⟩⟩ := hhol t ht
    let := F.canonicalTopologicalData.topology
    -- The numerator kills the kernel of `D`.
    have hker := RationalFamily.num_apply_eq_zero_of_factor L R Q D E hD d hd (hfactor L hL)
      (restrictedCocycle hC ψ ν (permutedBlocks w' π) hπ' w σ lam L R Q hL hR hQ) t
    -- The numerator kills the image of `A₁`.
    have hc₅ := restrictedCocycle hC ψ ν π hπ w' (σ * w) θ R₁ Q R₅ hR₁ hQ hR₅ t
    have h0 : R₅.denAt t • (Q.num t).comp (R₁.num t) = 0 :=
      hc₅.trans ((congrArg (fun z : ℂ => z • R₅.num t)
        (mul_eq_zero_of_right (R₁.denAt t) hden)).trans (zero_smul ℂ _))
    have himage (g : induced F.canonicalTopologicalData B π (θ t)) :
        Q.num t (R₁.value t g) = 0 := by
      have h := congrArg (fun A => A g) h0
      simp only [Representation.IntertwiningMap.smul_apply,
        Representation.IntertwiningMap.comp_apply] at h
      rw [R₁.num_eq_smul_value hr₁, Representation.IntertwiningMap.smul_apply, map_smul,
        smul_smul] at h
      exact (smul_eq_zero_iff_right (mul_ne_zero hr₅ hr₁)).mp h
    -- The image of `A₁` and the kernel of `D` span the source.
    have hA₁ : IsValueAt H₁ t (R₁.value t) := ⟨R₁, hR₁, hr₁, rfl⟩
    have hA₂ : IsValueAt H₂ t (L.value t) := ⟨L, hL, hrL, rfl⟩
    have hA₃ : IsValueAt H₃ t (R₃.value t) := ⟨R₃, hR₃, hr₃, rfl⟩
    have hcomp := restrictedCocycle_value hC ψ ν π hπ w' w θ t
      (R₁.value t) (L.value t) (R₃.value t) hA₁ hA₂ hA₃
    have hrange' := hrange t ht _ _ hA₂ hA₃
    have hEDL := hfactor L hL t hrL
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro (f : induced F.canonicalTopologicalData (permutedShape B w') (permutedBlocks w' π)
      (permutedParameter w' (θ t)))
    obtain ⟨g, hg'⟩ := hrange' f
    have hg : R₃.value t g = L.value t f := (Subtype.ext (Subtype.ext (funext hg'))).symm
    have hDg : D t (f - R₁.value t g) = 0 := by
      apply hE t
      rw [map_sub, map_sub, map_zero, sub_eq_zero]
      have h₁ : L.value t f = E t (D t f) := by rw [hEDL]; rfl
      have h₂ : L.value t (R₁.value t g) = E t (D t (R₁.value t g)) := by rw [hEDL]; rfl
      rw [← h₁, ← h₂, ← hg, ← hcomp]
      rfl
    have hsplit : f = R₁.value t g + (f - R₁.value t g) := by abel
    change Q.num t f = 0
    rw [hsplit, map_add, himage g, zero_add]
    exact hker _ hDg

/-- The fourth operator `A₄ = N(σw, w'π, w'θ(s))` of the segment diagram has a nonzero value
at `s` when `A₁`, `A₄`, `A₅` are holomorphic there and `A₅ = A₄ A₁` is nonzero. -/
theorem segmentDiagram_fourth_exists_value_ne_zero (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (w' w σ : Equiv.Perm (Fin B.length)) {q : ℕ}
    (θ : (Fin q → ℂ) → Fin B.length → ℂ) (s : Fin q → ℂ) :
    let lam := fun t => permutedParameter w' (θ t)
    let σwlam := fun t => permutedParameter (σ * w * w') (θ t)
    let H₁ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν w' π) θ
    let H₄ : RationalFamily (permutedBlocks w' π) (permutedBlocks (σ * w * w') π) lam σwlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') (σ * w) (permutedBlocks w' π)) lam
    let H₅ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (σ * w * w') π) θ
    IsHolomorphicAt H₁ s → IsHolomorphicAt H₄ s → IsHolomorphicAt H₅ s →
    (∀ A₅, IsValueAt H₅ s A₅ → A₅ ≠ 0) → ∃ A₄, IsValueAt H₄ s A₄ ∧ A₄ ≠ 0 := by
  intro lam σwlam H₁ H₄ H₅ h₁ h₄ h₅ hne
  obtain ⟨R₁, hR₁, hr₁⟩ := h₁
  obtain ⟨Q, hQ, hq⟩ := h₄
  obtain ⟨R₅, hR₅, hr₅⟩ := h₅
  have hA₁ : IsValueAt H₁ s (R₁.value s) := ⟨R₁, hR₁, hr₁, rfl⟩
  have hA₄ : IsValueAt H₄ s (Q.value s) := ⟨Q, hQ, hq, rfl⟩
  have hA₅ : IsValueAt H₅ s (R₅.value s) := ⟨R₅, hR₅, hr₅, rfl⟩
  refine ⟨Q.value s, hA₄, fun h0 => hne _ hA₅ ?_⟩
  have hcomp := restrictedCocycle_value hC ψ ν π hπ w' (σ * w) θ s _ _ _ hA₁ hA₄ hA₅
  rw [← hcomp, h0]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  rfl

end Langlands.NormalizedIntertwining
