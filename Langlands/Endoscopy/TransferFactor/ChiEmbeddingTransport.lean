import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # Transport of χ-data embeddings along a change of pinned lifts

Langlands–Shelstad, *On the definition of transfer factors*, (2.6.1), (2.6.2) and Lemma 2.6.A, in
the matrix model of `IsChiEmbedding`: a χ-data embedding is `ξ_T(w) = j(r_p(w)) n(ω_T(σ)) s₀(w)`.
If conjugation by `h` carries the torus embedding `j` to `j'`, carries `m s₀(w)`, for each Tits
representative `m` at `w`, to `j'(g(w)) m' s₀(w)` for a Tits representative `m'` of the new data,
and the cochains satisfy `r_p · g = r_{p'}`, then `Int h` carries every χ-data embedding for the
old data to one for the new data.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Parameter

section Transport

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type*} {X : Type*} [AddCommGroup X] {Y : Type*} [AddCommGroup Y]
  {P P' : RootPairing ι ℤ X Y} {b : P.Base} {b' : P'.Base} {Γ : Type*} [Group Γ]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ} {χ : X → W → ℂˣ}
  {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x x' : ι → Multiplicative ℂ →* ComplexGL n}
  {s₀ : W → ComplexGL n}

/-- If the Tits representatives `n(ω_T(σ))` form the unique function `a` with
`IsGaloisWeylTwist` at every point, then every representative at a point `w` is `a w`. -/
theorem eq_of_existsUnique_galoisWeylTwist {a : W → ComplexGL n}
    (hu : ∃! a : W → ComplexGL n, ∀ w, ∃ ω, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω (a w))
    (ha : ∀ w, ∃ ω, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω (a w)) :
    ∀ w ω m, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m → m = a w := by
  classical
  intro w ω m hm
  have hupd : ∀ w', ∃ ω', IsGaloisWeylTwist grp P b ρY q j x s₀ w' ω' (Function.update a w m w') := by
    intro w'
    by_cases hw : w' = w
    · subst hw
      rw [Function.update_self]
      exact ⟨ω, hm⟩
    · rw [Function.update_of_ne hw]
      exact ha w'
  have h := hu.unique hupd ha
  simpa using congrFun h w

/-- Transport of χ-data embeddings (LS (2.6.1), (2.6.2)), pointwise form: suppose that
`Int h ∘ j = j'`, that for every Tits representative `m` of `ω_T(σ)` for the old data at `w`
there is one, `m'`, for the new data with `Int h (m s₀(w)) = j'(g(w)) m' s₀(w)`, and that the
cochain of the old base times `g` is the cochain of the new base, for the same choices. Then
`Int h` carries every χ-data embedding for `(P, b, j, x)` to one for `(P', b', j', x')`. -/
theorem IsChiEmbedding.conj_of_twistConj [Fintype ι] {h : ComplexGL n}
    {gc : W → Multiplicative Y →* ℂˣ}
    (hroots : pairingRootFinset P' = pairingRootFinset P)
    (hj : ∀ t, h * j t * h⁻¹ = j' t)
    (htw : ∀ w ω m, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m →
      ∃ ω' m', IsGaloisWeylTwist grp P' b' ρY q j' x' s₀ w ω' m' ∧
        h * (m * s₀ w) * h⁻¹ = j' (gc w) * (m' * s₀ w))
    (hgauge : ∀ Λ S v₀ v₁, IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ → ∀ w,
      chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w * gc w =
        chiCochain q ρX P'.toLinearMap (pairingRootFinset P') χ (basePositive P' b') Λ S v₀ v₁ w)
    {cG : W → ComplexGL n} (hcG : IsChiEmbedding grp P b ρX ρY q χ j x s₀ cG) :
    IsChiEmbedding grp P' b' ρX ρY q χ j' x' s₀ (fun w => h * cG w * h⁻¹) := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hch, hw⟩ := hcG
  refine ⟨by rw [hroots]; exact hχ, Λ, S, v₀, v₁, by rw [hroots]; exact hch, fun w => ?_⟩
  obtain ⟨ω, m, hm, hc⟩ := hw w
  obtain ⟨ω', m', hm', hmm⟩ := htw w ω m hm
  refine ⟨ω', m', hm', ?_⟩
  show h * cG w * h⁻¹ = _
  rw [← hgauge Λ S v₀ v₁ hch w, map_mul, hc]
  set r := chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w
  calc h * (j r * m * s₀ w) * h⁻¹ = (h * j r * h⁻¹) * (h * (m * s₀ w) * h⁻¹) := by group
    _ = j' r * (j' (gc w) * (m' * s₀ w)) := by rw [hj, hmm]
    _ = j' r * j' (gc w) * m' * s₀ w := by group

/-- Transport of χ-data embeddings (LS (2.6.1), (2.6.2)): suppose that the Tits representatives
for the old data are the values `a w`, that `a'` gives representatives for the new data, that
`Int h ∘ j = j'`, that `Int h (a(w) s₀(w)) = j'(g(w)) a'(w) s₀(w)`, and that the cochain of the
old base times `g` is the cochain of the new base. Then `Int h` carries every χ-data embedding for
`(P, b, j, x)` to one for `(P', b', j', x')`. -/
theorem IsChiEmbedding.conj_of_pinnedLift [Fintype ι] {a a' : W → ComplexGL n} {h : ComplexGL n}
    {gc : W → Multiplicative Y →* ℂˣ}
    (hroots : pairingRootFinset P' = pairingRootFinset P)
    (huniq : ∀ w ω m, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m → m = a w)
    (hlift : ∀ w, ∃ ω', IsGaloisWeylTwist grp P' b' ρY q j' x' s₀ w ω' (a' w))
    (hj : ∀ t, h * j t * h⁻¹ = j' t)
    (ha : ∀ w, h * (a w * s₀ w) * h⁻¹ = j' (gc w) * (a' w * s₀ w))
    (hgauge : ∀ Λ S v₀ v₁, IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ → ∀ w,
      chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w * gc w =
        chiCochain q ρX P'.toLinearMap (pairingRootFinset P') χ (basePositive P' b') Λ S v₀ v₁ w)
    {cG : W → ComplexGL n} (hcG : IsChiEmbedding grp P b ρX ρY q χ j x s₀ cG) :
    IsChiEmbedding grp P' b' ρX ρY q χ j' x' s₀ (fun w => h * cG w * h⁻¹) :=
  IsChiEmbedding.conj_of_twistConj hroots hj
    (fun w ω m hm => by
      obtain ⟨ω', h'⟩ := hlift w
      exact ⟨ω', a' w, h', by rw [huniq w ω m hm]; exact ha w⟩)
    hgauge hcG

/-- Transport of χ-data embeddings up to a torus correction and a change of choices, pointwise
form: as `IsChiEmbedding.conj_of_twistConj`, but the cochain of the old base times `g` need only
agree with a cochain of the new base, for some choices, after multiplication by a coboundary
`w ↦ t (w t)⁻¹`. Then `Int (j'(t) h)` carries every χ-data embedding for `(P, b, j, x)` to one for
`(P', b', j', x')`. -/
theorem IsChiEmbedding.exists_conj_of_twistConj [Fintype ι]
    {h : ComplexGL n} {gc : W → Multiplicative Y →* ℂˣ}
    (hroots : pairingRootFinset P' = pairingRootFinset P)
    (hj : ∀ t, h * j t * h⁻¹ = j' t)
    (htw : ∀ w ω m, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m →
      ∃ ω' m', IsGaloisWeylTwist grp P' b' ρY q j' x' s₀ w ω' m' ∧
        h * (m * s₀ w) * h⁻¹ = j' (gc w) * (m' * s₀ w))
    (hgauge : ∀ Λ S v₀ v₁, IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ →
      ∃ (Λ' : Finset X) (S' : X → Finset W) (v₀' v₁' : X → W) (t : Multiplicative Y →* ℂˣ),
        IsChiChoice q ρX (pairingRootFinset P') Λ' S' v₀' v₁' ∧ ∀ w,
          chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w *
              gc w * (t * (dualAct q ρY w t)⁻¹) =
            chiCochain q ρX P'.toLinearMap (pairingRootFinset P') χ (basePositive P' b')
              Λ' S' v₀' v₁' w)
    {cG : W → ComplexGL n} (hcG : IsChiEmbedding grp P b ρX ρY q χ j x s₀ cG) :
    ∃ t : Multiplicative Y →* ℂˣ, IsChiEmbedding grp P' b' ρX ρY q χ j' x' s₀
      (fun w => (j' t * h) * cG w * (j' t * h)⁻¹) := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hch, hw⟩ := hcG
  obtain ⟨Λ', S', v₀', v₁', t, hch', ht⟩ := hgauge Λ S v₀ v₁ hch
  refine ⟨t, by rw [hroots]; exact hχ, Λ', S', v₀', v₁', hch', fun w => ?_⟩
  obtain ⟨ω, m, hm, hc⟩ := hw w
  obtain ⟨ω', m', hm', hmm⟩ := htw w ω m hm
  refine ⟨ω', m', hm', ?_⟩
  show (j' t * h) * cG w * (j' t * h)⁻¹ = _
  rw [← ht w, hc]
  set r := chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w
  set d := dualAct q ρY w t
  have hd : m' * (s₀ w * j' t⁻¹ * (s₀ w)⁻¹) * m'⁻¹ = j' (dualAct q ρY w t⁻¹) :=
    hm'.2 t⁻¹
  have hdinv : dualAct q ρY w t⁻¹ = d⁻¹ := by
    ext y
    simp [d, dualAct]
  have hcomm : t * r * (gc w * d⁻¹) = r * gc w * (t * d⁻¹) :=
    calc t * r * (gc w * d⁻¹) = r * t * (gc w * d⁻¹) := by rw [mul_comm t r]
      _ = r * (t * (gc w * d⁻¹)) := mul_assoc r t (gc w * d⁻¹)
      _ = r * (gc w * (t * d⁻¹)) := congrArg (r * ·) (mul_left_comm t (gc w) d⁻¹)
      _ = r * gc w * (t * d⁻¹) := (mul_assoc r (gc w) (t * d⁻¹)).symm
  calc (j' t * h) * (j r * m * s₀ w) * (j' t * h)⁻¹
      = j' t * (h * j r * h⁻¹) * (h * (m * s₀ w) * h⁻¹) * (j' t)⁻¹ := by group
    _ = j' t * j' r * (j' (gc w) * (m' * (s₀ w * j' t⁻¹ * (s₀ w)⁻¹) * m'⁻¹)) *
          (m' * s₀ w) := by
        rw [hj, hmm, ← map_inv j' t]
        generalize j' t⁻¹ = u
        group
    _ = j' (t * r * (gc w * d⁻¹)) * (m' * s₀ w) := by
        rw [hd, hdinv, map_mul, map_mul, map_mul]
    _ = j' (r * gc w * (t * d⁻¹)) * m' * s₀ w := by
        rw [hcomm, mul_assoc]

/-- Transport of χ-data embeddings up to a torus correction and a change of choices: as
`IsChiEmbedding.conj_of_pinnedLift`, but the cochain of the old base times `g` need only agree
with a cochain of the new base, for some choices, after multiplication by a coboundary
`w ↦ t (w t)⁻¹`. Then `Int (j'(t) h)` carries every χ-data embedding for `(P, b, j, x)` to one for
`(P', b', j', x')`. -/
theorem IsChiEmbedding.exists_conj_of_pinnedLift [Fintype ι] {a a' : W → ComplexGL n}
    {h : ComplexGL n} {gc : W → Multiplicative Y →* ℂˣ}
    (hroots : pairingRootFinset P' = pairingRootFinset P)
    (huniq : ∀ w ω m, IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m → m = a w)
    (hlift : ∀ w, ∃ ω', IsGaloisWeylTwist grp P' b' ρY q j' x' s₀ w ω' (a' w))
    (hj : ∀ t, h * j t * h⁻¹ = j' t)
    (ha : ∀ w, h * (a w * s₀ w) * h⁻¹ = j' (gc w) * (a' w * s₀ w))
    (hgauge : ∀ Λ S v₀ v₁, IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ →
      ∃ (Λ' : Finset X) (S' : X → Finset W) (v₀' v₁' : X → W) (t : Multiplicative Y →* ℂˣ),
        IsChiChoice q ρX (pairingRootFinset P') Λ' S' v₀' v₁' ∧ ∀ w,
          chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w *
              gc w * (t * (dualAct q ρY w t)⁻¹) =
            chiCochain q ρX P'.toLinearMap (pairingRootFinset P') χ (basePositive P' b')
              Λ' S' v₀' v₁' w)
    {cG : W → ComplexGL n} (hcG : IsChiEmbedding grp P b ρX ρY q χ j x s₀ cG) :
    ∃ t : Multiplicative Y →* ℂˣ, IsChiEmbedding grp P' b' ρX ρY q χ j' x' s₀
      (fun w => (j' t * h) * cG w * (j' t * h)⁻¹) :=
  IsChiEmbedding.exists_conj_of_twistConj hroots hj
    (fun w ω m hm => by
      obtain ⟨ω', h'⟩ := hlift w
      exact ⟨ω', a' w, h', by rw [huniq w ω m hm]; exact ha w⟩)
    hgauge hcG

end Transport

end Langlands.Endoscopy.TransferFactor
