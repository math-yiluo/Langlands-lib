import Langlands.Endoscopy.TransferFactor.Toral

/-! # Toral data along an isomorphism of Galois lattices

An isomorphism `e : X ≃+ X'` of character lattices commuting with the actions of `Aut(K/F)`
carries Galois root sets, `a`-data, `χ`-data and rational points on `X` to the corresponding data
on `X'`, and preserves the factor `Δ_II` of Langlands–Shelstad (3.3) and the Weyl discriminant
of (3.6). The transported data are given by their values on the image of `e`.
-/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative

universe u v w w'

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {X : Type w} [AddCommGroup X] {X' : Type w'} [AddCommGroup X']
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {ρ' : Representation ℤ (K ≃ₐ[F] K) X'}
  (e : X ≃+ X') (he : ∀ (σ : K ≃ₐ[F] K) (x : X), ρ' σ (e x) = e (ρ σ x))

include he

theorem rootFieldUnits_congr (α : X) : rootFieldUnits ρ' (e α) = rootFieldUnits ρ α := by
  ext x
  change (∀ σ : K ≃ₐ[F] K, ρ' σ (e α) = e α → σ (x : K) = x) ↔
    ∀ σ : K ≃ₐ[F] K, ρ σ α = α → σ (x : K) = x
  refine forall_congr' fun σ => ?_
  rw [he, e.apply_eq_iff_eq]

theorem pmRootFieldUnits_congr (α : X) :
    pmRootFieldUnits ρ' (e α) = pmRootFieldUnits ρ α := by
  ext x
  change (∀ σ : K ≃ₐ[F] K, (ρ' σ (e α) = e α ∨ ρ' σ (e α) = -e α) → σ (x : K) = x) ↔
    ∀ σ : K ≃ₐ[F] K, (ρ σ α = α ∨ ρ σ α = -α) → σ (x : K) = x
  refine forall_congr' fun σ => ?_
  rw [he, ← map_neg, e.apply_eq_iff_eq, e.apply_eq_iff_eq]

theorem isSymmetric_congr (α : X) : IsSymmetric ρ' (e α) ↔ IsSymmetric ρ α := by
  refine exists_congr fun σ => ?_
  rw [he, ← map_neg, e.apply_eq_iff_eq]

theorem isRootNorm_congr (α : X) (x : Kˣ) : IsRootNorm ρ' (e α) x ↔ IsRootNorm ρ α x := by
  unfold IsRootNorm
  rw [rootFieldUnits_congr e he]
  refine exists_congr fun y => and_congr_right fun _ => exists_congr fun τ => ?_
  rw [he, ← map_neg, e.apply_eq_iff_eq]

omit he in
theorem mem_congr_iff {R : Finset X} {R' : Finset X'} (hR : ∀ α, e α ∈ R' ↔ α ∈ R)
    (α' : X') : α' ∈ R' ↔ e.symm α' ∈ R := by
  rw [← hR, AddEquiv.apply_symm_apply]

theorem IsGaloisRootSet.congr {R : Finset X} {R' : Finset X'} (hR : ∀ α, e α ∈ R' ↔ α ∈ R)
    (h : IsGaloisRootSet ρ R) : IsGaloisRootSet ρ' R' where
  galois_mem σ α' hα' := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [he, hR]
    exact h.galois_mem σ α ((hR α).1 hα')
  neg_mem α' hα' := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [← map_neg, hR]
    exact h.neg_mem α ((hR α).1 hα')
  zero_not_mem h0 := h.zero_not_mem ((hR 0).1 (by rwa [map_zero]))

theorem IsADatum.congr {R : Finset X} {R' : Finset X'} {a : X → Kˣ} {a' : X' → Kˣ}
    (hR : ∀ α, e α ∈ R' ↔ α ∈ R) (ha' : ∀ α, a' (e α) = a α) (h : IsADatum ρ R a) :
    IsADatum ρ' R' a' where
  galois σ α' hα' := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [he, ha', ha']
    exact h.galois σ α ((hR α).1 hα')
  neg α' hα' := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [← map_neg, ha', ha']
    exact h.neg α ((hR α).1 hα')

theorem IsChiDatum.congr {R : Finset X} {R' : Finset X'} {χ : X → Kˣ → ℂˣ}
    {χ' : X' → Kˣ → ℂˣ} (hR : ∀ α, e α ∈ R' ↔ α ∈ R) (hχ' : ∀ α, χ' (e α) = χ α)
    (h : IsChiDatum ρ R χ) : IsChiDatum ρ' R' χ' where
  map_mul α' hα' x hx y hy := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [rootFieldUnits_congr e he] at hx hy
    rw [hχ']
    exact h.map_mul α ((hR α).1 hα') x hx y hy
  galois σ α' hα' x hx := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [rootFieldUnits_congr e he] at hx
    rw [he, hχ', hχ']
    exact h.galois σ α ((hR α).1 hα') x hx
  neg α' hα' x hx := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [rootFieldUnits_congr e he] at hx
    rw [← map_neg, hχ', hχ']
    exact h.neg α ((hR α).1 hα') x hx
  quadratic α' hα' hsym x hx := by
    obtain ⟨α, rfl⟩ := e.surjective α'
    rw [pmRootFieldUnits_congr e he] at hx
    rw [isSymmetric_congr e he] at hsym
    rw [hχ', h.quadratic α ((hR α).1 hα') hsym x hx]
    have hiff := isRootNorm_congr e he α x
    by_cases hn : IsRootNorm ρ α x
    · simp only [hn, hiff.2 hn, ↓reduceIte]
    · have hn' : ¬IsRootNorm ρ' (e α) x := fun h' => hn (hiff.1 h')
      simp only [hn, hn', ↓reduceIte]

theorem IsRationalPoint.congr {γ : Multiplicative X →* Kˣ} {γ' : Multiplicative X' →* Kˣ}
    (hγ' : ∀ x, γ' (ofAdd (e x)) = γ (ofAdd x)) (h : IsRationalPoint ρ γ) :
    IsRationalPoint ρ' γ' := by
  intro σ x'
  obtain ⟨x, rfl⟩ := e.surjective x'
  rw [he, hγ', hγ']
  exact h σ x

omit he in
theorem rootArgument_congr {a : X → Kˣ} {a' : X' → Kˣ} {γ : Multiplicative X →* Kˣ}
    {γ' : Multiplicative X' →* Kˣ} (ha' : ∀ α, a' (e α) = a α)
    (hγ' : ∀ x, γ' (ofAdd (e x)) = γ (ofAdd x)) (α : X) :
    rootArgument a' γ' (e α) = rootArgument a γ α := by
  simp only [rootArgument, rootValue, hγ', ha']

/-- The factor `Δ_II` of Langlands–Shelstad (3.3) is unchanged when the roots, `a`-data,
`χ`-data and point are carried along an isomorphism of Galois lattices. -/
theorem deltaII_congr {R RH : Finset X} {R' RH' : Finset X'} {a : X → Kˣ} {a' : X' → Kˣ}
    {χ : X → Kˣ → ℂˣ} {χ' : X' → Kˣ → ℂˣ} {γ : Multiplicative X →* Kˣ}
    {γ' : Multiplicative X' →* Kˣ}
    (hR : ∀ α, e α ∈ R' ↔ α ∈ R) (hRH : ∀ α, e α ∈ RH' ↔ α ∈ RH)
    (ha' : ∀ α, a' (e α) = a α) (hχ' : ∀ α, χ' (e α) = χ α)
    (hγ' : ∀ x, γ' (ofAdd (e x)) = γ (ofAdd x))
    (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ) :
    deltaII ρ' R' RH' a' χ' γ' = deltaII ρ R RH a χ γ := by
  classical
  have ha2 := ha.congr e he hR ha'
  have hχ2 := hχ.congr e he hR hχ'
  have hγ2 := hγ.congr e he hγ'
  have hdiff : ∀ α, e α ∈ R' \ RH' ↔ α ∈ R \ RH := fun α => by
    simp only [Finset.mem_sdiff, hR, hRH]
  -- the orbit maps induced by `e` and `e.symm`
  let q : Quotient (orbitSetoid ρ) → Quotient (orbitSetoid ρ') :=
    Quotient.map e fun α β ⟨σ, h⟩ => ⟨σ, by rw [he, h]⟩
  let q' : Quotient (orbitSetoid ρ') → Quotient (orbitSetoid ρ) :=
    Quotient.map e.symm fun α β ⟨σ, h⟩ => ⟨σ, e.injective (by
      rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h])⟩
  have hqq' : ∀ O, q (q' O) = O := fun O => by
    induction O using Quotient.ind
    simp only [q, q', Quotient.map_mk, AddEquiv.apply_symm_apply]
  have hq'q : ∀ O, q' (q O) = O := fun O => by
    induction O using Quotient.ind
    simp only [q, q', Quotient.map_mk, AddEquiv.symm_apply_apply]
  -- representatives in `R \ RH`
  let r : Quotient (orbitSetoid ρ) → X := fun O =>
    if h : ∃ α ∈ R \ RH, Quotient.mk (orbitSetoid ρ) α = O then h.choose else 0
  have hr : ∀ O ∈ orbits ρ (R \ RH), r O ∈ R \ RH ∧ Quotient.mk (orbitSetoid ρ) (r O) = O := by
    intro O hO
    have hex : ∃ α ∈ R \ RH, Quotient.mk (orbitSetoid ρ) α = O := by
      simpa [orbits] using hO
    simp only [r, hex, ↓reduceDIte]
    exact hex.choose_spec
  have hmem : ∀ O', O' ∈ orbits ρ' (R' \ RH') ↔ q' O' ∈ orbits ρ (R \ RH) := by
    intro O'
    induction O' using Quotient.ind with
    | _ α' =>
      simp only [orbits, Finset.mem_image, q', Quotient.map_mk]
      constructor
      · rintro ⟨β', hβ', hβO⟩
        refine ⟨e.symm β', ?_, ?_⟩
        · rw [← hdiff, AddEquiv.apply_symm_apply]; exact hβ'
        · obtain ⟨σ, hσ⟩ := Quotient.exact hβO
          exact Quotient.sound ⟨σ, e.injective (by
            rw [← he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hσ])⟩
      · rintro ⟨β, hβ, hβO⟩
        refine ⟨e β, (hdiff β).2 hβ, ?_⟩
        obtain ⟨σ, hσ⟩ := Quotient.exact hβO
        exact Quotient.sound ⟨σ, by rw [← hσ, ← he, AddEquiv.apply_symm_apply]⟩
  rw [deltaII_eq_prod_of_representatives ha hχ hγ r (fun O hO => ⟨(Finset.mem_sdiff.1
      (hr O hO).1).1, (hr O hO).2⟩),
    deltaII_eq_prod_of_representatives ha2 hχ2 hγ2 (fun O' => e (r (q' O'))) (fun O' hO' => by
      have h := hr (q' O') ((hmem O').1 hO')
      refine ⟨(hR _).2 (Finset.mem_sdiff.1 h.1).1, ?_⟩
      have : Quotient.mk (orbitSetoid ρ') (e (r (q' O'))) = q (Quotient.mk _ (r (q' O'))) := rfl
      rw [this, h.2, hqq'])]
  refine Finset.prod_nbij' q' q (fun O' hO' => (hmem O').1 hO')
    (fun O hO => by rw [hmem, hq'q]; exact hO) (fun O' _ => hqq' O') (fun O _ => hq'q O)
    (fun O' _ => ?_)
  rw [hχ', rootArgument_congr e ha' hγ']

omit he in
/-- The Weyl discriminant of Langlands–Shelstad (3.6) is unchanged when the roots and the point
are carried along an isomorphism of lattices. -/
theorem weylDiscriminant_congr (v : AbsoluteValue F ℝ) {R : Finset X} {R' : Finset X'}
    {γ : Multiplicative X →* Kˣ} {γ' : Multiplicative X' →* Kˣ}
    (hR : ∀ α, e α ∈ R' ↔ α ∈ R) (hγ' : ∀ x, γ' (ofAdd (e x)) = γ (ofAdd x)) :
    weylDiscriminant v R' γ' = weylDiscriminant v R γ := by
  unfold weylDiscriminant
  congr 3
  refine Finset.prod_nbij' e.symm e (fun α' hα' => (mem_congr_iff e hR α').1 hα')
    (fun α hα => (hR α).2 hα) (fun α' _ => e.apply_symm_apply α')
    (fun α _ => e.symm_apply_apply α) (fun α' _ => ?_)
  simp only [rootValue]
  conv_lhs => rw [← e.apply_symm_apply α']
  rw [hγ']

end Langlands.Endoscopy.TransferFactor
