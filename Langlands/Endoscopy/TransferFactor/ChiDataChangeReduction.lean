import Langlands.Endoscopy.TransferFactor.ChiDataChange
import Langlands.Endoscopy.TransferFactor.ChiDataCochain
import Langlands.Endoscopy.TransferFactor.ADataChangeReduction
import Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer

/-! # The change of χ-data: `Δ_II`, `Δ_III₂` (Langlands–Shelstad Lemmas 3.3.D, 3.5.A) and the reduction

Langlands–Shelstad, *On the definition of transfer factors*, Lemmas 3.3.D and 3.5.A: if the
χ-data `χ_α` are replaced by `χ'_α = χ_α ζ_α`, then `Δ_II` is multiplied by
`∏_asymm ζ_α(α(γ)) ∏_symm ζ_α(δ_α)` and `Δ_III₂` by the inverse of that product. This module
proves the change of the factor `deltaII` and evaluates the pairing of the orbit cochains of
`χ'/χ` with `γ` by the field `orbit` of `IsTorusCorrespondence`. From these it proves
`DeltaZeroChiDataChangeReductionStatement`: `Δ_I`, `Δ_III₁` and `Δ_IV` do not involve the
χ-data, and the changes of `Δ_II` and `Δ_III₂` cancel.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor

section Toral

variable {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K]
  {X : Type*} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
  {R : Finset X} {a : X → Kˣ} {χ χ' : X → Kˣ → ℂˣ} {pt : Multiplicative X →* Kˣ}

/-- For χ-data `χ, χ'`, the quotient `(χ'/χ)_α` is Galois equivariant on `F_α^×`:
`(χ'/χ)_{σα}(σx) = (χ'/χ)_α(x)`. -/
theorem chiDatum_div_galois (hχ : IsChiDatum ρ R χ) (hχ' : IsChiDatum ρ R χ') (σ : K ≃ₐ[F] K)
    {α : X} (hα : α ∈ R) {x : Kˣ} (hx : x ∈ rootFieldUnits ρ α) :
    χ' (ρ σ α) (Units.map (σ : K →* K) x) / χ (ρ σ α) (Units.map (σ : K →* K) x) =
      χ' α x / χ α x := by
  rw [hχ.galois σ α hα x hx, hχ'.galois σ α hα x hx]

/-- For χ-data `χ, χ'`, `(χ'/χ)_{-α} = (χ'/χ)_α⁻¹` on `F_α^×`. -/
theorem chiDatum_div_neg (hχ : IsChiDatum ρ R χ) (hχ' : IsChiDatum ρ R χ') {α : X} (hα : α ∈ R)
    {x : Kˣ} (hx : x ∈ rootFieldUnits ρ α) :
    χ' (-α) x / χ (-α) x = (χ' α x / χ α x)⁻¹ := by
  rw [hχ.neg α hα x hx, hχ'.neg α hα x hx, inv_div_inv, inv_div]

/-- For χ-data `χ, χ'`, `(χ'/χ)_α(x⁻¹) = (χ'/χ)_α(x)⁻¹` on `F_α^×`. -/
theorem chiDatum_div_inv (hχ : IsChiDatum ρ R χ) (hχ' : IsChiDatum ρ R χ') {α : X} (hα : α ∈ R)
    {x : Kˣ} (hx : x ∈ rootFieldUnits ρ α) :
    χ' α x⁻¹ / χ α x⁻¹ = (χ' α x / χ α x)⁻¹ := by
  rw [hχ.map_inv hα hx, hχ'.map_inv hα hx, inv_div_inv, inv_div]

/-- The term `(χ'/χ)_α((α(γ) - 1)/a_α)` of LS Lemma 3.3.D is constant on Galois orbits. -/
theorem chiValue_div_rootArgument_galois (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') (hγ : IsRationalPoint ρ pt) (σ : K ≃ₐ[F] K) {α : X} (hα : α ∈ R) :
    chiValue (fun y => χ' (ρ σ α) y / χ (ρ σ α) y) (rootArgument a pt (ρ σ α)) =
      chiValue (fun y => χ' α y / χ α y) (rootArgument a pt α) := by
  rw [rootArgument_galois ha hγ σ hα]
  by_cases h : rootArgument a pt α = 0
  · simp [chiValue, h]
  · have hσ : σ (rootArgument a pt α) ≠ 0 := by simpa using h
    have hunit : Units.mk0 (σ (rootArgument a pt α)) hσ =
        Units.map (σ : K →* K) (Units.mk0 (rootArgument a pt α) h) := by
      ext; rfl
    simp only [chiValue, h, hσ, ↓reduceDIte, hunit,
      chiDatum_div_galois hχ hχ' σ hα (rootArgument_mem ha hγ hα h)]

open Classical in
/-- The unit `d = (α(γ) - 1)/a_α` of the proof of LS Lemma 3.5.A, and `1` when `α(γ) = 1`. -/
def rootArgumentUnit (a : X → Kˣ) (pt : Multiplicative X →* Kˣ) (α : X) : Kˣ :=
  if h : rootArgument a pt α = 0 then 1 else Units.mk0 _ h

theorem rootArgumentUnit_of_ne {α : X} (h : rootArgument a pt α ≠ 0) :
    rootArgumentUnit a pt α = Units.mk0 _ h := by
  simp only [rootArgumentUnit, h, ↓reduceDIte]

theorem rootArgumentUnit_of_eq {α : X} (h : rootArgument a pt α = 0) :
    rootArgumentUnit a pt α = 1 := by
  simp only [rootArgumentUnit, h, ↓reduceDIte]

theorem rootArgumentUnit_mem (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ pt) {α : X}
    (hα : α ∈ R) : rootArgumentUnit a pt α ∈ rootFieldUnits ρ α := by
  by_cases h : rootArgument a pt α = 0
  · rw [rootArgumentUnit_of_eq h]
    exact one_mem _
  · rw [rootArgumentUnit_of_ne h]
    exact rootArgument_mem ha hγ hα h

theorem rootArgumentUnit_galois (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ pt)
    (σ : K ≃ₐ[F] K) {α : X} (hα : α ∈ R) :
    rootArgumentUnit a pt (ρ σ α) = Units.map (σ : K →* K) (rootArgumentUnit a pt α) := by
  have e := rootArgument_galois ha hγ σ hα
  by_cases h : rootArgument a pt α = 0
  · have h' : rootArgument a pt (ρ σ α) = 0 := by rw [e, h, map_zero]
    rw [rootArgumentUnit_of_eq h, rootArgumentUnit_of_eq h', map_one]
  · have h' : rootArgument a pt (ρ σ α) ≠ 0 := by
      rw [e]
      simpa using h
    rw [rootArgumentUnit_of_ne h, rootArgumentUnit_of_ne h']
    ext
    rw [Units.val_mk0, e]
    rfl

/-- LS, proof of Lemma 3.5.A: for `τα = -α`, `α(γ) = d/τ(d)` with `d = rootArgumentUnit a γ α`. -/
theorem rootValue_eq_div_rootArgumentUnit (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ pt)
    {α : X} (hα : α ∈ R) {τ : K ≃ₐ[F] K} (hτ : ρ τ α = -α) :
    rootValue pt α = (rootArgumentUnit a pt α : K) / τ (rootArgumentUnit a pt α : K) := by
  by_cases h : rootArgument a pt α = 0
  · rw [rootArgumentUnit_of_eq h]
    have h1 : rootValue pt α - 1 = 0 := by
      unfold rootArgument at h
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h (a α).ne_zero
    simp only [Units.val_one, map_one, div_one]
    exact sub_eq_zero.1 h1
  · rw [rootArgumentUnit_of_ne h, Units.val_mk0]
    exact rootValue_eq_div_galois ha hγ hα hτ h

variable (ρ) in
open Classical in
/-- The factor at the root `α` of LS Lemma 3.5.A, for characters `ζ_α` of `F_α^×`:
`ζ_α(α(γ))` when the Galois orbit of `α` is asymmetric, and `ζ_α(d)` when it is symmetric, where
`d = (α(γ) - 1)/a_α` (`rootArgumentUnit`, which is `1` when `α(γ) = 1`). -/
def chiChangeValue (a : X → Kˣ) (ζ : X → Kˣ → ℂˣ) (pt : Multiplicative X →* Kˣ) (α : X) : ℂˣ :=
  if IsSymmetric ρ α then ζ α (rootArgumentUnit a pt α) else ζ α (pt (ofAdd α))

theorem chiChangeValue_galois (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') (hγ : IsRationalPoint ρ pt) (σ : K ≃ₐ[F] K) {α : X} (hα : α ∈ R) :
    chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt (ρ σ α) =
      chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt α := by
  unfold chiChangeValue
  by_cases hs : IsSymmetric ρ α
  · have hs' : IsSymmetric ρ (ρ σ α) := (isSymmetric_galois_iff σ α).2 hs
    simp only [hs, hs', ↓reduceIte]
    rw [rootArgumentUnit_galois ha hγ σ hα]
    exact chiDatum_div_galois hχ hχ' σ hα (rootArgumentUnit_mem ha hγ hα)
  · have hs' : ¬ IsSymmetric ρ (ρ σ α) := fun h => hs ((isSymmetric_galois_iff σ α).1 h)
    simp only [hs, hs', ↓reduceIte]
    have hu : pt (ofAdd (ρ σ α)) = Units.map (σ : K →* K) (pt (ofAdd α)) := Units.ext (hγ σ α)
    rw [hu]
    exact chiDatum_div_galois hχ hχ' σ hα (IsRationalPoint.rootValue_mem hγ α)

theorem chiChangeValue_neg (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') (hγ : IsRationalPoint ρ pt) {α : X} (hα : α ∈ R) :
    chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt (-α) =
      chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt α := by
  by_cases hs : IsSymmetric ρ α
  · obtain ⟨τ, hτ⟩ := hs
    rw [← hτ]
    exact chiChangeValue_galois ha hχ hχ' hγ τ hα
  · have hs' : ¬ IsSymmetric ρ (-α) := fun h => hs ((isSymmetric_neg_iff α).1 h)
    unfold chiChangeValue
    simp only [hs, hs', ↓reduceIte]
    have hv := IsRationalPoint.rootValue_mem hγ α
    rw [ofAdd_neg, map_inv, chiDatum_div_neg hχ hχ' hα (inv_mem hv),
      chiDatum_div_inv hχ hχ' hα hv, inv_inv]

/-- The factor of LS Lemma 3.5.A is constant on the pairs of orbits `±O`. -/
theorem chiChangeValue_of_isPMConj {W : Type*} [Group W] {q : W →* (K ≃ₐ[F] K)}
    (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ) (hχ' : IsChiDatum ρ R χ')
    (hγ : IsRationalPoint ρ pt) (hRgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ R, ρ σ α ∈ R) {α β : X}
    (hα : α ∈ R) (h : IsPMConj q ρ β α) :
    chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt β =
      chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt α := by
  obtain ⟨w, rfl | rfl⟩ := h
  · exact chiChangeValue_galois ha hχ hχ' hγ (q w) hα
  · rw [chiChangeValue_neg ha hχ hχ' hγ (hRgal (q w) α hα)]
    exact chiChangeValue_galois ha hχ hχ' hγ (q w) hα

open Classical in
/-- LS Lemma 3.3.D for one pair of orbits `±O` of `α`, when `α(γ) ≠ 1`: the terms of `Δ_II`
changed by `ζ = χ'/χ` give the factor of LS Lemma 3.5.A, the term of `O` alone if `O` is
symmetric, and the product of the terms of `O` and `-O` otherwise. -/
theorem chiChangeValue_eq (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') (hγ : IsRationalPoint ρ pt) {α : X} (hα : α ∈ R)
    (h : rootArgument a pt α ≠ 0) :
    ((chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt α : ℂˣ) : ℂ) =
      if IsSymmetric ρ α then chiValue (fun y => χ' α y / χ α y) (rootArgument a pt α)
      else chiValue (fun y => χ' α y / χ α y) (rootArgument a pt α) *
        chiValue (fun y => χ' (-α) y / χ (-α) y) (rootArgument a pt (-α)) := by
  unfold chiChangeValue
  by_cases hs : IsSymmetric ρ α
  · simp only [hs, ↓reduceIte, rootArgumentUnit_of_ne h, chiValue, h, ↓reduceDIte]
  · simp only [hs, ↓reduceIte]
    exact (chiValue_div_mul_neg ha hχ hχ' hγ hα h).symm

open Classical in
/-- Let `Λ` be choices of LS §2.5 for `R` (one element of each pair of orbits `±O`), with `R`,
`RH` stable under negation and `RH` Galois stable, and the Galois orbits of the elements of `X`
equal to their `W`-orbits (`hq`: each `σ β` is some `q(w) β`; this holds when `W → Γ` is
surjective, and on the characters of a torus when `W → Γ` has dense range,
`characterLattice.exists_galoisRepresentation_eq_of_denseRange`). For a function `t`
constant on the Galois orbits of `R \ RH`, the product of `t` over the orbits of `R \ RH` is the
product over the `α ∈ Λ` outside `RH` of `t(α)` (symmetric orbit) or `t(α) t(-α)` (asymmetric
orbit, the orbits `O ≠ -O`). -/
theorem prod_orbits_eq_prod_chiChoice {W : Type*} [Group W] {q : W →* (K ≃ₐ[F] K)}
    (hq : ∀ (σ : K ≃ₐ[F] K) (β : X), ∃ w : W, ρ (q w) β = ρ σ β) {M : Type*} [CommMonoid M] {RH Λ : Finset X}
    {S : X → Finset W} {v₀ v₁ : X → W} (hΛ : IsChiChoice q ρ R Λ S v₀ v₁)
    (hRHgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ RH, ρ σ α ∈ RH) (hRHneg : ∀ α ∈ RH, -α ∈ RH)
    (hneg : ∀ α ∈ R \ RH, -α ∈ R \ RH)
    (t : X → M) (ht : ∀ (σ : K ≃ₐ[F] K), ∀ β ∈ R \ RH, t (ρ σ β) = t β) :
    ∏ O ∈ orbits ρ (R \ RH), t O.out =
      ∏ α ∈ Λ with α ∉ RH, (if IsSymmetric ρ α then t α else t α * t (-α)) := by
  let E : X → Finset (Quotient (orbitSetoid ρ)) := fun α =>
    {Quotient.mk (orbitSetoid ρ) α, Quotient.mk (orbitSetoid ρ) (-α)}
  have hout : ∀ β ∈ R \ RH, t (Quotient.mk (orbitSetoid ρ) β).out = t β := by
    intro β hβ
    obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) β
    rw [← hσ, ht σ β hβ]
  have hpm : ∀ {β β' : X}, Quotient.mk (orbitSetoid ρ) β = Quotient.mk (orbitSetoid ρ) β' →
      IsPMConj q ρ β β' := by
    intro β β' h
    obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[F] K, ρ σ β' = β := Quotient.exact h
    obtain ⟨w, hw⟩ := hq σ β'
    exact ⟨w, Or.inl (hw.trans hσ).symm⟩
  have hE : ∀ α O, O ∈ E α → IsPMConj q ρ O.out α := by
    intro α O hO
    rcases Finset.mem_insert.1 hO with rfl | hO
    · exact hpm (Quotient.out_eq _)
    · rw [Finset.mem_singleton] at hO
      subst hO
      obtain ⟨w, hw⟩ := hpm (Quotient.out_eq (Quotient.mk (orbitSetoid ρ) (-α)))
      rw [map_neg, neg_neg] at hw
      exact ⟨w, hw.symm⟩
  have hunion : orbits ρ (R \ RH) = (Λ.filter (· ∉ RH)).biUnion E := by
    ext O
    rw [mem_orbits, Finset.mem_biUnion]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      rw [Finset.mem_sdiff] at hβ
      obtain ⟨α, hα, w, hw⟩ := hΛ.exists_rep hβ.1
      have hαRH : α ∉ RH := fun h =>
        hβ.2 (IsPMConj.mem (q := q) (fun w => hRHgal (q w)) hRHneg ⟨w, hw⟩ h)
      refine ⟨α, Finset.mem_filter.2 ⟨hα, hαRH⟩, ?_⟩
      rcases hw with hw | hw
      · exact Finset.mem_insert.2 (Or.inl (Quotient.sound ⟨q w, hw.symm⟩))
      · refine Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Quotient.sound ⟨q w, ?_⟩)))
        rw [map_neg, hw]
    · rintro ⟨α, hα, hO⟩
      rw [Finset.mem_filter] at hα
      have hαR : α ∈ R \ RH := Finset.mem_sdiff.2 ⟨hΛ.subset hα.1, hα.2⟩
      rcases Finset.mem_insert.1 hO with rfl | hO
      · exact ⟨α, hαR, rfl⟩
      · rw [Finset.mem_singleton] at hO
        exact ⟨-α, hneg α hαR, hO.symm⟩
  have hdisj : Set.PairwiseDisjoint (↑(Λ.filter (· ∉ RH))) E := by
    intro α hα α' hα' hne
    rw [Finset.coe_filter] at hα hα'
    refine Finset.disjoint_left.2 fun O hO hO' => hne ?_
    exact hΛ.eq_of_isPMConj (hΛ.subset hα.1) hα.1 hα'.1 (IsPMConj.refl α)
      ((hE α O hO).symm.trans (hE α' O hO'))
  rw [hunion, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun α hα => ?_
  rw [Finset.mem_filter] at hα
  have hαR : α ∈ R \ RH := Finset.mem_sdiff.2 ⟨hΛ.subset hα.1, hα.2⟩
  by_cases hs : IsSymmetric ρ α
  · obtain ⟨τ, hτ⟩ := id hs
    have hmk : Quotient.mk (orbitSetoid ρ) (-α) = Quotient.mk (orbitSetoid ρ) α :=
      Quotient.sound ⟨τ, hτ⟩
    have hEα : E α = {Quotient.mk (orbitSetoid ρ) α} := by
      show ({Quotient.mk (orbitSetoid ρ) α, Quotient.mk (orbitSetoid ρ) (-α)} :
        Finset (Quotient (orbitSetoid ρ))) = _
      rw [hmk]
      exact Finset.insert_eq_of_mem (Finset.mem_singleton_self _)
    rw [hEα, Finset.prod_singleton, hout α hαR]
    simp only [hs, ↓reduceIte]
  · have hne : Quotient.mk (orbitSetoid ρ) α ≠ Quotient.mk (orbitSetoid ρ) (-α) := by
      intro h
      obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[F] K, ρ σ (-α) = α := Quotient.exact h
      rw [map_neg] at hσ
      exact hs ⟨σ, neg_eq_iff_eq_neg.1 hσ⟩
    show ∏ O ∈ ({Quotient.mk (orbitSetoid ρ) α, Quotient.mk (orbitSetoid ρ) (-α)} :
      Finset (Quotient (orbitSetoid ρ))), t O.out = _
    rw [Finset.prod_pair hne, hout α hαR, hout (-α) (hneg α hαR)]
    simp only [hs, ↓reduceIte]

open Classical in
/-- LS Lemma 3.3.D: if `α(γ) ≠ 1` for the roots outside `H`, then replacing the χ-data `χ` by
`χ'` multiplies `Δ_II` by the product over the `α ∈ Λ` outside `RH` of the factors of LS Lemma
3.5.A, for choices `Λ` of LS §2.5 for `R`, when the Galois orbits in `X` are the `W`-orbits
(`hq`). -/
theorem deltaII_chiChange {W : Type*} [Group W] {q : W →* (K ≃ₐ[F] K)}
    (hq : ∀ (σ : K ≃ₐ[F] K) (β : X), ∃ w : W, ρ (q w) β = ρ σ β) {RH Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}
    (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ) (hχ' : IsChiDatum ρ R χ')
    (hγ : IsRationalPoint ρ pt) (hΛ : IsChiChoice q ρ R Λ S v₀ v₁)
    (hRneg : ∀ α ∈ R, -α ∈ R)
    (hRHgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ RH, ρ σ α ∈ RH) (hRHneg : ∀ α ∈ RH, -α ∈ RH)
    (h0 : ∀ β ∈ R \ RH, rootArgument a pt β ≠ 0) :
    deltaII ρ R RH a χ' pt = deltaII ρ R RH a χ pt *
      ((∏ α ∈ Λ with α ∉ RH, chiChangeValue ρ a (fun β y => χ' β y / χ β y) pt α : ℂˣ) : ℂ) := by
  have hneg : ∀ α ∈ R \ RH, -α ∈ R \ RH := by
    intro α hα
    rw [Finset.mem_sdiff] at hα ⊢
    exact ⟨hRneg α hα.1, fun h => hα.2 (by simpa using hRHneg _ h)⟩
  rw [deltaII_eq_mul_div, prod_orbits_eq_prod_chiChoice hq hΛ hRHgal hRHneg hneg
    (fun β => chiValue (fun y => χ' β y / χ β y) (rootArgument a pt β))
    (fun σ β hβ => chiValue_div_rootArgument_galois ha hχ hχ' hγ σ (Finset.mem_sdiff.1 hβ).1),
    Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  rw [Finset.mem_filter] at hα
  have hαR : α ∈ R \ RH := Finset.mem_sdiff.2 ⟨hΛ.subset hα.1, hα.2⟩
  exact (chiChangeValue_eq ha hχ hχ' hγ (Finset.mem_sdiff.1 hαR).1 (h0 α hαR)).symm

open Classical in
/-- If `α(γ) = 1` for a root `α` outside `H`, then `Δ_II = 0`. -/
theorem deltaII_eq_zero (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ pt) {RH : Finset X}
    (χ : X → Kˣ → ℂˣ) {β : X} (hβ : β ∈ R \ RH) (h : rootArgument a pt β = 0) :
    deltaII ρ R RH a χ pt = 0 := by
  classical
  unfold deltaII
  refine Finset.prod_eq_zero (i := Quotient.mk (orbitSetoid ρ) β) (mem_orbits.2 ⟨β, hβ, rfl⟩) ?_
  obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) β
  rw [← hσ, rootArgument_galois ha hγ σ (Finset.mem_sdiff.1 hβ).1, h, map_zero]
  simp [chiValue]

end Toral

universe u

section Correspondence

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {W : Type u} [Group W]
  {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {pair : TorusPairingFamily F K W}

/-- LS, proof of Lemma 3.5.A: for χ-data `χ, χ'` with Weil forms `χw, χw'`, the pairing of the
orbit cochain of `ζ = χw'/χw` at `α` with a point `γ ∈ T(F)` is the factor `chiChangeValue` of
`ζ_α = χ'_α/χ_α` at `α`, by the field `orbit` of `IsTorusCorrespondence`. -/
theorem IsTorusCorrespondence.pair_orbitCochain_div (hcorr : IsTorusCorrespondence F K q art pair)
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    {R : Finset (splitCharacters F K T)} {a : splitCharacters F K T → Kˣ}
    {χ χ' : splitCharacters F K T → Kˣ → ℂˣ} {χw χw' : splitCharacters F K T → W → ℂˣ}
    (ha : IsADatum (characterLattice.galoisRepresentation F K T) R a)
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) R χ)
    (hχ' : IsChiDatum (characterLattice.galoisRepresentation F K T) R χ')
    (hw : ∀ α ∈ R, ∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α,
      χw α w = χ α (art (plusStabilizer q (characterLattice.galoisRepresentation F K T) α) w))
    (hw' : ∀ α ∈ R, ∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α,
      χw' α w = χ' α (art (plusStabilizer q (characterLattice.galoisRepresentation F K T) α) w))
    (hW : IsWeilChiDatum q (characterLattice.galoisRepresentation F K T) R χw)
    (hW' : IsWeilChiDatum q (characterLattice.galoisRepresentation F K T) R χw')
    {α : splitCharacters F K T} (hα : α ∈ R) {S : Finset W} {v₀ v₁ : W}
    (hS : IsRightTransversalIn (pmStabilizer q (characterLattice.galoisRepresentation F K T) α)
      Set.univ (S : Set W))
    (hv₀ : v₀ ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α)
    (hv : IsRightTransversalIn (plusStabilizer q (characterLattice.galoisRepresentation F K T) α)
      (pmStabilizer q (characterLattice.galoisRepresentation F K T) α) {v₀, v₁})
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) :
    pair T (orbitCochain q (characterLattice.galoisRepresentation F K T)
        (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
        (fun β w => χw' β w / χw β w) α S v₀ v₁) (Abelianization.of γT) =
      chiChangeValue (characterLattice.galoisRepresentation F K T) a
        (fun β y => χ' β y / χ β y) (pointValues F K T γT) α := by
  have hγ := isRationalPoint_pointValues F K T γT
  have hcoc : IsDualCocycle q (cocharacterLattice.galoisRepresentation F K T)
      (orbitCochain q (characterLattice.galoisRepresentation F K T)
        (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
        (fun β w => χw' β w / χw β w) α S v₀ v₁) :=
    orbitCochain_isDualCocycle q _ _ _
      (fun σ x y => latticePairing_galoisRepresentation F K T σ x y)
      (isChiQuotientAt_div hW hW' hα) hS hv₀ hv
  have h := hcorr.orbit T α S v₀ v₁ (fun β w => χw' β w / χw β w) (fun y => χ' α y / χ α y)
    hS hv₀ hv (fun x hx y hy => chiDatum_div_map_mul hχ hχ' hα hx hy)
    (fun w hw0 => by simp only [hw α hα w hw0, hw' α hα w hw0]) hcoc γT
  unfold chiChangeValue
  by_cases hs : IsSymmetric (characterLattice.galoisRepresentation F K T) α
  · obtain ⟨τ, hτ⟩ := hs
    have hs' : IsSymmetric (characterLattice.galoisRepresentation F K T) α := ⟨τ, hτ⟩
    simp only [hs', ↓reduceIte]
    exact h.2 hs' (fun x hx => chiDatum_div_eq_one hχ hχ' hα hs' hx) _
      (rootArgumentUnit_mem ha hγ hα) τ hτ (rootValue_eq_div_rootArgumentUnit ha hγ hα hτ)
  · simp only [hs, ↓reduceIte]
    exact h.1 hs

end Correspondence

open Classical in
/-- Langlands–Shelstad's χ-data step of Theorem 3.7.A (Lemmas 3.3.D and 3.5.A). Replacing the
χ-data `χ` by `χ'` multiplies `Δ_II` by `U = ∏ (χ'/χ)_α(·)` over the `α ∈ Λ` outside `H`
(`deltaII_chiChange`; both factors are `0` if `α(γ) = 1` for a root `α` outside `H`). It
multiplies `Δ_III₂` by `U⁻¹`: the cocycle `a` of LS §3.5 for `χ` becomes `z_H · a · z_G⁻¹`
(`IsDeltaIIITwoCocycle.chiChange`, LS (2.6.3)), the value for `χ'` is `⟨z_H · a · z_G⁻¹, γ⟩` by
`DeltaIIITwoChoiceValueEqStatement`, `a` is a 1-cocycle by `DeltaIIITwoChoiceCocycleClassStatement`,
and `⟨z_G, γ⟩ = U ⟨z_H, γ⟩` by the field `orbit` of `IsTorusCorrespondence`. `Δ_I`, `Δ_III₁` and
`Δ_IV` do not involve the χ-data. -/
theorem deltaZeroChiDataChangeReduction : DeltaZeroChiDataChangeReductionStatement.{u} := by
  unfold DeltaZeroChiDataChangeReductionStatement DeltaZeroChiDataChangeStatement
  intro hval hcoc F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀
    sH v hdata γH γG c chi weilChi hreg hc hc'
  -- The roots of `T` in `G` and those coming from `H`.
  have hroots : Set.range c.rootDatum.root = rootSet K c.inclusion := hc.rootDatum.2.1
  have hfin : (rootSet K c.inclusion).Finite := by
    rw [← hroots]
    exact Set.finite_range _
  have hRgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion := by
    intro σ α hα
    rw [mem_rootFinset hfin] at hα ⊢
    exact (mem_roots_galois_iff F K c.inclusion σ α).2 hα
  have hRneg : ∀ α ∈ rootFinset K c.inclusion, -α ∈ rootFinset K c.inclusion := by
    intro α hα
    rw [mem_rootFinset hfin, ← hroots] at hα ⊢
    exact c.rootDatum.neg_mem_range_root_iff.2 hα
  have hRHneg : ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [← Finset.mem_coe, ← hc.rootsH] at hα ⊢
    exact c.rootDatumH.neg_mem_range_root_iff.2 hα
  have hRHgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      characterLattice.galoisRepresentation F K c.torus σ α ∈
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding :=
    fun σ _ hα => rootFinsetFrom_galois hfin σ hα
  have hRH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding ⊆ rootFinset K c.inclusion :=
    fun _ hα => (Finset.mem_filter.1 hα).1
  have hPR : pairingRootFinset c.rootDatum = rootFinset K c.inclusion := by
    ext α
    rw [mem_rootFinset hfin, ← hroots]
    simp [pairingRootFinset]
  have hPRH : pairingRootFinset c.rootDatumH =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    ext α
    rw [← Finset.mem_coe (s := rootFinsetFrom K c.inclusion c.inclusionH c.embedding),
      ← hc.rootsH]
    simp [pairingRootFinset]
  have hγ : IsRationalPoint (characterLattice.galoisRepresentation F K c.torus)
      (pointValues F K c.torus c.image) := isRationalPoint_pointValues F K c.torus c.image
  -- `Δ_III₂` for `χ`: a cocycle `a` with `Δ_III₂ = ⟨a, γ⟩`; `a` is a 1-cocycle.
  obtain ⟨hgp, hgpH, hsub, hpair, a, ha, hva⟩ :=
    isDeltaIIITwoValue_deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH
      hc.deltaIIITwo
  have hacoc := (hcoc F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hreg
    hc).1 a ha
  obtain ⟨-, -, _, _, hG, hH, -⟩ := id ha
  obtain ⟨hWG, -⟩ := hG
  obtain ⟨hWH, -⟩ := hH
  -- The Weil forms of `χ'` are Weil-side χ-data, by the admissibility of the choices for `χ'`.
  obtain ⟨_, -, -, -, -, _, ha', -⟩ := hc'.deltaIIITwo
  obtain ⟨-, -, _, _, hG', hH', -⟩ := ha'
  obtain ⟨hW'G₀, -⟩ := hG'
  obtain ⟨hW'H₀, -⟩ := hH'
  have hW'G : IsWeilChiDatum q (characterLattice.galoisRepresentation F K c.torus)
      (pairingRootFinset c.rootDatum) weilChi := hW'G₀
  have hW'H : IsWeilChiDatum q (characterLattice.galoisRepresentation F K c.torus)
      (pairingRootFinset c.rootDatumH) weilChi := hW'H₀
  -- LS (2.6.3): the cocycle `z_H · a · z_G⁻¹` for `χ'`, and its value.
  obtain ⟨Λ, S, v₀, v₁, ΛH, SH, v₀H, v₁H, hΛ, hΛH, ha''⟩ :=
    IsDeltaIIITwoCocycle.chiChange D ha hW'G hW'H
  have hIII : deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      pair c.torus _ (Abelianization.of c.image) :=
    hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
      { c with chi := chi, weilChi := weilChi } hreg hc' _ ⟨hgp, hgpH, hsub, hpair, _, ha'', rfl⟩
  rw [hPR] at hWG hW'G hΛ
  rw [hPRH] at hWH hW'H hΛH
  -- The orbit cochains are 1-cocycles.
  have hZG : ∀ α ∈ Λ, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus)
      (orbitCochain q (characterLattice.galoisRepresentation F K c.torus)
        c.rootDatum.toLinearMap (fun β w => weilChi β w / c.weilChi β w) α (S α) (v₀ α)
        (v₁ α)) := fun α hα =>
    orbitCochain_isDualCocycle q _ _ _ hgp.pairing
      (isChiQuotientAt_div hWG hW'G (hΛ.subset hα)) (hΛ.transversal α hα) (hΛ.v₀_mem α hα)
      (hΛ.pm_transversal α hα)
  have hZH : ∀ α ∈ ΛH, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus)
      (orbitCochain q (characterLattice.galoisRepresentation F K c.torus)
        c.rootDatumH.toLinearMap (fun β w => weilChi β w / c.weilChi β w) α (SH α) (v₀H α)
        (v₁H α)) := fun α hα =>
    orbitCochain_isDualCocycle q _ _ _ hgpH.pairing
      (isChiQuotientAt_div hWH hW'H (hΛH.subset hα)) (hΛH.transversal α hα)
      (hΛH.v₀_mem α hα) (hΛH.pm_transversal α hα)
  -- The factors of LS Lemma 3.5.A, and the pairings of the orbit cochains with `γ`.
  obtain ⟨V, hV⟩ : ∃ V : splitCharacters F K c.torus → ℂˣ,
      V = chiChangeValue (characterLattice.galoisRepresentation F K c.torus) c.aData
        (fun β y => chi β y / c.chi β y) (pointValues F K c.torus c.image) := ⟨_, rfl⟩
  have hpG : ∀ α ∈ Λ, pair c.torus (orbitCochain q
      (characterLattice.galoisRepresentation F K c.torus) c.rootDatum.toLinearMap
        (fun β w => weilChi β w / c.weilChi β w) α (S α) (v₀ α) (v₁ α))
        (Abelianization.of c.image) = V α := by
    intro α hα
    rw [hV, hc.rootDatum.1]
    exact hdata.correspondence.pair_orbitCochain_div c.torus hc.aDatum hc.chiDatum hc'.chiDatum
      hc.chi_weilChi hc'.chi_weilChi hWG hW'G (hΛ.subset hα) (hΛ.transversal α hα)
      (hΛ.v₀_mem α hα) (hΛ.pm_transversal α hα) c.image
  have hpH : ∀ α ∈ ΛH, pair c.torus (orbitCochain q
      (characterLattice.galoisRepresentation F K c.torus) c.rootDatumH.toLinearMap
        (fun β w => weilChi β w / c.weilChi β w) α (SH α) (v₀H α) (v₁H α))
        (Abelianization.of c.image) = V α := by
    intro α hα
    rw [hV, hsub.pairing, hc.rootDatum.1]
    exact hdata.correspondence.pair_orbitCochain_div c.torus hc.aDatum hc.chiDatum hc'.chiDatum
      hc.chi_weilChi hc'.chi_weilChi hWG hW'G (hRH (hΛH.subset hα))
      (hΛH.transversal α hα) (hΛH.v₀_mem α hα) (hΛH.pm_transversal α hα) c.image
  -- The roots of `Λ` from `H` contribute `⟨z_H, γ⟩`.
  have hVc : ∀ α ∈ rootFinset K c.inclusion, ∀ β,
      IsPMConj q (characterLattice.galoisRepresentation F K c.torus) β α → V β = V α := by
    intro α hα β h
    rw [hV]
    exact chiChangeValue_of_isPMConj hc.aDatum hc.chiDatum hc'.chiDatum hγ hRgal hα h
  have hsplit : ∏ α ∈ Λ, V α = (∏ α ∈ ΛH, V α) *
      ∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α := by
    rw [← Finset.prod_filter_mul_prod_filter_not Λ
        (· ∈ rootFinsetFrom K c.inclusion c.inclusionH c.embedding) V,
      hΛ.prod_filter_mem_eq hΛH hRH (fun w => hRHgal (q w)) hRHneg V hVc]
  -- LS Lemma 3.5.A: `Δ_III₂` is multiplied by `U⁻¹`.
  have key₃ : ∀ x y z : ℂˣ, x * y * (x * z)⁻¹ = y * z⁻¹ := fun x y z => by
    rw [mul_inv, mul_comm x y, mul_assoc, mul_inv_cancel_left]
  have hIII' : (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) =
      (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ) *
      (((∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α)⁻¹ : ℂˣ) :
        ℂ) := by
    rw [hIII, hva, hpair.map_mul _ _ ((isDualCocycle_prod ΛH hZH).mul hacoc)
        (isDualCocycle_prod Λ hZG).inv,
      hpair.map_mul _ _ (isDualCocycle_prod ΛH hZH) hacoc,
      hpair.map_inv (isDualCocycle_prod Λ hZG),
      hpair.map_prod ΛH hZH, hpair.map_prod Λ hZG, MonoidHom.mul_apply, MonoidHom.mul_apply,
      MonoidHom.inv_apply, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
      Finset.prod_congr rfl hpG, Finset.prod_congr rfl hpH, hsplit, ← Units.val_mul, key₃]
  -- LS Lemma 3.3.D, and the conclusion.
  by_cases h0 : ∃ β ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      rootArgument c.aData (pointValues F K c.torus c.image) β = 0
  · obtain ⟨β, hβ, h⟩ := h0
    have e₁ : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point = 0 :=
      deltaII_eq_zero hc.aDatum hγ c.chi hβ h
    have e₂ : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData chi c.point = 0 :=
      deltaII_eq_zero hc.aDatum hγ chi hβ h
    have key₀ : ∀ A B B' C E E' Z : ℂ, B = 0 → B' = 0 →
        A * B * C * E * Z = A * B' * C * E' * Z := by
      intro A B B' C E E' Z hB hB'
      rw [hB, hB']
      simp
    simp only [deltaZero]
    exact key₀ _ _ _ _ _ _ _ e₁ e₂
  · have h0' : ∀ β ∈ rootFinset K c.inclusion \
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
        rootArgument c.aData (pointValues F K c.torus c.image) β ≠ 0 :=
      fun β hβ h => h0 ⟨β, hβ, h⟩
    have hII' : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData chi c.point =
        deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
          ((∏ α ∈ Λ with α ∉ rootFinsetFrom K c.inclusion c.inclusionH c.embedding, V α : ℂˣ) :
            ℂ) := by
      rw [hV]
      exact deltaII_chiChange
        (fun σ β => characterLattice.exists_galoisRepresentation_eq_of_denseRange
          hdata.surjective.denseRange c.torus c.isMaximal.1 σ β)
        hc.aDatum hc.chiDatum hc'.chiDatum hγ hΛ hRneg hRHgal hRHneg h0'
    have key : ∀ A B B' C E E' Z x y : ℂ, x * y = 1 → B' = B * x → E' = E * y →
        A * B * C * E * Z = A * B' * C * E' * Z := by
      intro A B B' C E E' Z x y h hB hE
      rw [hB, hE]
      linear_combination (-(A * B * C * E * Z)) * h
    simp only [deltaZero]
    exact key _ _ _ _ _ _ _ _ _ (Units.mul_inv _) hII' hIII'

end Langlands.Endoscopy.TransferFactor
