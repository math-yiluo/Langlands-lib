import Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy

/-! # Proof of the conjugacy of χ-data embeddings for different choices -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Langlands.Endoscopy.Parameter

universe u v w x y

section

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {Γ : Type y} [Group Γ]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  {s₀ : W → ComplexGL n}

/-- The section of a Γ-splitting is a homomorphism, so it sends `1` to `1`. -/
theorem IsDualSplitting.section_one (hS : IsDualSplitting grp P b j x s₀) : s₀ 1 = 1 := by
  have h := hS.section_mul 1 1
  rw [one_mul] at h
  exact left_eq_mul.mp h

/-- The section of a Γ-splitting sends inverses to inverses. -/
theorem IsDualSplitting.section_inv (hS : IsDualSplitting grp P b j x s₀) (w : W) :
    s₀ w⁻¹ = (s₀ w)⁻¹ := by
  have h := hS.section_mul w w⁻¹
  rw [mul_inv_cancel, hS.section_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Conjugation by `s₀(w)` maps the torus `j(T̂)` onto itself: every `j t` is
`s₀ w · j t' · s₀(w)⁻¹` for some `t'`. -/
theorem IsDualSplitting.exists_section_conj (hS : IsDualSplitting grp P b j x s₀) (w : W)
    (t : Multiplicative Y →* ℂˣ) : ∃ t', j t = s₀ w * j t' * (s₀ w)⁻¹ := by
  obtain ⟨t', ht'⟩ := hS.section_torus w⁻¹ t
  refine ⟨t', ?_⟩
  rw [← ht', hS.section_inv]
  group

/-- With rigid dual Tits representatives, the Tits witness `m` of `ω_T(σ)` at `w` in
`IsGaloisWeylTwist` is unique: two witnesses at the same `w` act alike on `j(T̂)`. -/
theorem IsDualTitsRigid.twist_unique (hS : IsDualSplitting grp P b j x s₀)
    (hR : IsDualTitsRigid grp P b j x) {w : W} {ω ω' : P.weylGroup} {m m' : ComplexGL n}
    (h : IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m)
    (h' : IsGaloisWeylTwist grp P b ρY q j x s₀ w ω' m') : m = m' := by
  refine hR ω ω' m m' h.1 h'.1 fun t => ?_
  obtain ⟨t', ht'⟩ := hS.exists_section_conj w t
  rw [ht', ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have e := h.2 t'
  have e' := h'.2 t'
  simp only [← mul_assoc] at e e'
  rw [e, e']

/-- Moving the inverse of a torus element `j h` past `m · s₀(w)`, for a Tits witness `m` at `w`:
`m s₀(w) (j h)⁻¹ = (j (w h))⁻¹ m s₀(w)`. -/
theorem IsGaloisWeylTwist.mul_inv_torus {w : W} {ω : P.weylGroup} {m : ComplexGL n}
    (hm : IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m) (h : Multiplicative Y →* ℂˣ) :
    m * s₀ w * (j h)⁻¹ = (j (dualAct q ρY w h))⁻¹ * (m * s₀ w) := by
  have e : j (dualAct q ρY w h) = m * (s₀ w * j h * (s₀ w)⁻¹) * m⁻¹ := (hm.2 h).symm
  rw [e]
  group

end

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {Γ : Type y} [Group Γ]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ} {χ : X → W → ℂˣ}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  {s₀ : W → ComplexGL n}

/-- LS §§2.5–2.6, the form with unique Tits witnesses: if at each `w` two witnesses of
`IsGaloisWeylTwist` coincide, the matrix parts of any two χ-data embeddings for the same χ-data
and Γ-splitting are conjugate by `j h` for one `h ∈ T̂`. The element `h` is the one relating the two
cochains in `ChiChoiceChangeStatement`. -/
theorem IsChiEmbedding.conj_of_twist_unique (hChange : ChiChoiceChangeStatement.{u, y, v, w, x})
    (hP : IsGaloisRootPairing ρX ρY P)
    (huniq : ∀ (w : W) (ω ω' : P.weylGroup) (m m' : ComplexGL n),
      IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m →
      IsGaloisWeylTwist grp P b ρY q j x s₀ w ω' m' → m = m')
    {c c' : W → ComplexGL n} (hc : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c)
    (hc' : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c') :
    ∃ h, ∀ w, c' w = j h * c w * (j h)⁻¹ := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hC, hcw⟩ := hc
  obtain ⟨-, Λ', S', v₀', v₁', hC', hcw'⟩ := hc'
  obtain ⟨h, hh⟩ := hChange q P b ρX ρY χ Λ Λ' S S' v₀ v₁ v₀' v₁' hP hχ hC hC'
  refine ⟨h, fun w => ?_⟩
  obtain ⟨ω, m, hm, hcw⟩ := hcw w
  obtain ⟨ω', m', hm', hcw'⟩ := hcw' w
  obtain rfl := huniq w ω ω' m m' hm hm'
  rw [hcw', hcw, hh w]
  set r := chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w
  calc j (h * r * (dualAct q ρY w h)⁻¹) * m * s₀ w
      = j h * j r * ((j (dualAct q ρY w h))⁻¹ * (m * s₀ w)) := by
        rw [map_mul, map_mul, map_inv j (dualAct q ρY w h)]
        group
    _ = j h * j r * (m * s₀ w * (j h)⁻¹) := by rw [hm.mul_inv_torus]
    _ = j h * (j r * m * s₀ w) * (j h)⁻¹ := by group

/-- Proof of `ChiEmbeddingConjugacyStatement`. -/
theorem chiEmbeddingConjugacy : ChiEmbeddingConjugacyStatement.{u, v, w, x, y} := by
  intro hChange W _ n grp ι _ X _ Y _ P b Γ _ ρX ρY q χ j x s₀ hP hS hR c c' hc hc'
  exact hc.conj_of_twist_unique hChange hP
    (fun _ _ _ _ _ hm hm' => hR.twist_unique hS hm hm') hc'

end Langlands.Endoscopy.TransferFactor
