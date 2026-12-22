import Langlands.Endoscopy.TransferFactor.ADataChange

/-! # The change of `a`-data: `Δ_II` (Langlands–Shelstad Lemma 3.3.C) and the reduction

Langlands–Shelstad, *On the definition of transfer factors*, Lemma 3.3.C: if the `a`-data
`{a_α}` are replaced by `{a'_α}`, with `b_α = a'_α / a_α`, then `Δ_II` is multiplied by
`∏ χ_α(b_α)⁻¹`, the product over the symmetric Galois orbits of roots outside `H`. This module
proves that lemma for the factor `deltaII` of `Langlands.Endoscopy.TransferFactor.Toral`
(`deltaII_aDataChange`) and deduces `DeltaZeroADataChangeReductionStatement`: with the change of
`Δ_I` (`DeltaIADataChangeStatement`, Lemma 3.2.C) the two factors cancel, and `Δ_III₁`, `Δ_III₂`
and `Δ_IV` do not involve the `a`-data.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

section Toral

variable {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K]
variable {X : Type*} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}

/-- The Galois orbits of a finite set `S` are the classes of its elements. -/
theorem mem_orbits {S : Finset X} {O : Quotient (orbitSetoid ρ)} :
    O ∈ orbits ρ S ↔ ∃ β ∈ S, Quotient.mk (orbitSetoid ρ) β = O := by
  classical
  unfold orbits
  exact Finset.mem_image

/-- The representative `Quotient.out` of the orbit of `β` is a Galois conjugate of `β`. -/
theorem exists_galois_eq_out (β : X) :
    ∃ σ : K ≃ₐ[F] K, ρ σ β = (Quotient.mk (orbitSetoid ρ) β).out :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid ρ) β))

/-- The representative of an orbit of a Galois-stable finite set lies in the set. -/
theorem out_mem_of_galois_stable {S : Finset X} (hS : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ S, ρ σ α ∈ S)
    {O : Quotient (orbitSetoid ρ)} (hO : O ∈ orbits ρ S) : O.out ∈ S := by
  obtain ⟨β, hβ, rfl⟩ := mem_orbits.1 hO
  obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) β
  rw [← hσ]
  exact hS σ β hβ

/-- A Galois conjugate of a symmetric character is symmetric. -/
theorem IsSymmetric.galois {α : X} (h : IsSymmetric ρ α) (σ : K ≃ₐ[F] K) :
    IsSymmetric ρ (ρ σ α) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨σ * τ * σ⁻¹, ?_⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Representation.inv_self_apply, hτ, map_neg]

theorem isSymmetric_galois_iff (σ : K ≃ₐ[F] K) (α : X) :
    IsSymmetric ρ (ρ σ α) ↔ IsSymmetric ρ α := by
  refine ⟨fun h => ?_, fun h => h.galois σ⟩
  have := h.galois σ⁻¹
  rwa [Representation.inv_self_apply] at this

theorem isSymmetric_neg_iff (α : X) : IsSymmetric ρ (-α) ↔ IsSymmetric ρ α := by
  constructor
  · rintro ⟨σ, h⟩
    rw [map_neg, neg_neg] at h
    exact ⟨σ, neg_eq_iff_eq_neg.1 h⟩
  · rintro ⟨σ, h⟩
    exact ⟨σ, by rw [map_neg, h]⟩

/-- `F_{-α} = F_α`. -/
theorem mem_rootFieldUnits_neg {α : X} {x : Kˣ} :
    x ∈ rootFieldUnits ρ (-α) ↔ x ∈ rootFieldUnits ρ α := by
  have key : ∀ σ : K ≃ₐ[F] K, ρ σ (-α) = -α ↔ ρ σ α = α := fun σ => by
    rw [map_neg, neg_inj]
  exact ⟨fun h σ hσ => h σ ((key σ).2 hσ), fun h σ hσ => h σ ((key σ).1 hσ)⟩

/-- A character `χ_α` of `F_α^×` from χ-data takes the value `1` at `1`. -/
theorem IsChiDatum.map_one {R : Finset X} {χ : X → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ) {α : X}
    (hα : α ∈ R) : χ α 1 = 1 := by
  have h := hχ.map_mul α hα 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  simpa using h

/-- A character `χ_α` of `F_α^×` from χ-data takes inverses to inverses. -/
theorem IsChiDatum.map_inv {R : Finset X} {χ : X → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ) {α : X}
    (hα : α ∈ R) {x : Kˣ} (hx : x ∈ rootFieldUnits ρ α) : χ α x⁻¹ = (χ α x)⁻¹ := by
  have h := hχ.map_mul α hα x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, hχ.map_one hα] at h
  exact eq_inv_of_mul_eq_one_right h.symm

variable {R : Finset X} {a a' : X → Kˣ}

/-- The ratio `b_α = a'_α / a_α` of two `a`-data is Galois equivariant: `b_{σα} = σ(b_α)`. -/
theorem IsADatum.div_galois (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a') (σ : K ≃ₐ[F] K)
    {α : X} (hα : α ∈ R) :
    a' (ρ σ α) / a (ρ σ α) = Units.map (σ : K →* K) (a' α / a α) := by
  ext
  simp [ha.galois σ α hα, ha'.galois σ α hα]

/-- The ratio `b_α = a'_α / a_α` of two `a`-data satisfies `b_{-α} = b_α`. -/
theorem IsADatum.div_neg (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a') {α : X} (hα : α ∈ R) :
    a' (-α) / a (-α) = a' α / a α := by
  ext
  simp [ha.neg α hα, ha'.neg α hα, neg_div_neg_eq]

/-- The ratio `b_α = a'_α / a_α` of two `a`-data lies in `F_α^×`. -/
theorem IsADatum.div_mem (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a') {α : X} (hα : α ∈ R) :
    a' α / a α ∈ rootFieldUnits ρ α := by
  intro σ hσ
  have h := congrArg Units.val (ha.div_galois ha' σ hα)
  rw [hσ] at h
  simpa using h.symm

/-- The term `χ_α((α(t) - 1)/a_α)` of `Δ_II` at the point `t` under a change of `a`-data: it is
multiplied by
`χ_α(a'_α / a_α)⁻¹`. -/
theorem chiValue_rootArgument_aDataChange {χ : X → Kˣ → ℂˣ} {t : Multiplicative X →* Kˣ}
    (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a') (hχ : IsChiDatum ρ R χ)
    (ht : IsRationalPoint ρ t) {α : X} (hα : α ∈ R) :
    chiValue (χ α) (rootArgument a' t α) =
      chiValue (χ α) (rootArgument a t α) * (((χ α (a' α / a α))⁻¹ : ℂˣ) : ℂ) := by
  have hrel : rootArgument a' t α = rootArgument a t α * ((a α / a' α : Kˣ) : K) := by
    simp only [rootArgument, Units.val_div_eq_div_val]
    field_simp
  by_cases h : rootArgument a t α = 0
  · simp [hrel, h, chiValue]
  · have h' : rootArgument a' t α ≠ 0 := by
      rw [hrel]
      exact mul_ne_zero h (Units.ne_zero _)
    have hmem : Units.mk0 (rootArgument a t α) h ∈ rootFieldUnits ρ α := by
      intro τ hτ
      have := rootArgument_galois ha ht τ hα
      rw [hτ] at this
      exact this.symm
    have hunit : Units.mk0 (rootArgument a' t α) h' =
        Units.mk0 (rootArgument a t α) h * (a α / a' α) := by
      ext
      simp [hrel]
    have hb : a α / a' α = (a' α / a α)⁻¹ := (inv_div _ _).symm
    have hbmem : a' α / a α ∈ rootFieldUnits ρ α := ha.div_mem ha' hα
    simp only [chiValue, h, h', ↓reduceDIte, hunit]
    rw [hχ.map_mul α hα _ hmem _ (hb ▸ inv_mem hbmem), hb, hχ.map_inv hα hbmem, Units.val_mul]

open Classical in
/-- Langlands–Shelstad, Lemma 3.3.C: replacing the `a`-data `a` by `a'` multiplies `Δ_II` by the
inverse of `∏ χ_α(a'_α / a_α)`, the product over the symmetric Galois orbits of `R \ RH`
(`aDataChangeFactor`). The set `R \ RH` of roots outside `H` is assumed stable under the Galois
action and under negation; the terms of the asymmetric orbits `O` and `-O` cancel in pairs. -/
theorem deltaII_aDataChange {RH : Finset X} {χ : X → Kˣ → ℂˣ} {t : Multiplicative X →* Kˣ}
    (ha : IsADatum ρ R a) (ha' : IsADatum ρ R a') (hχ : IsChiDatum ρ R χ)
    (ht : IsRationalPoint ρ t) (hgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ R \ RH, ρ σ α ∈ R \ RH)
    (hneg : ∀ α ∈ R \ RH, -α ∈ R \ RH) :
    deltaII ρ R RH a' χ t =
      deltaII ρ R RH a χ t * (((aDataChangeFactor ρ R RH χ a a')⁻¹ : ℂˣ) : ℂ) := by
  have hout : ∀ O ∈ orbits ρ (R \ RH), O.out ∈ R \ RH := fun O hO =>
    out_mem_of_galois_stable hgal hO
  have hterm : deltaII ρ R RH a' χ t = deltaII ρ R RH a χ t *
      (((∏ O ∈ orbits ρ (R \ RH), χ O.out (a' O.out / a O.out))⁻¹ : ℂˣ) : ℂ) := by
    unfold deltaII
    rw [← Finset.prod_inv_distrib, Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun O hO => ?_
    exact chiValue_rootArgument_aDataChange ha ha' hχ ht (Finset.mem_sdiff.1 (hout O hO)).1
  have hasym : ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => ¬ IsSymmetric ρ O.out),
      χ O.out (a' O.out / a O.out) = 1 := by
    refine Finset.prod_involution (fun O _ => Quotient.mk (orbitSetoid ρ) (-O.out)) ?_ ?_ ?_ ?_
    · intro O hO
      have hβ := hout O (Finset.mem_filter.1 hO).1
      have hβR := (Finset.mem_sdiff.1 hβ).1
      have hnβR := (Finset.mem_sdiff.1 (hneg _ hβ)).1
      obtain ⟨τ, hτ⟩ := exists_galois_eq_out (ρ := ρ) (-O.out)
      show χ O.out (a' O.out / a O.out) *
        χ (Quotient.mk (orbitSetoid ρ) (-O.out)).out
          (a' (Quotient.mk (orbitSetoid ρ) (-O.out)).out /
            a (Quotient.mk (orbitSetoid ρ) (-O.out)).out) = 1
      rw [← hτ, ha.div_galois ha' τ hnβR,
        hχ.galois τ (-O.out) hnβR _ (ha.div_mem ha' hnβR), ha.div_neg ha' hβR,
        hχ.neg O.out hβR _ (ha.div_mem ha' hβR), mul_inv_cancel]
    · intro O hO _ hcontra
      apply (Finset.mem_filter.1 hO).2
      have : Quotient.mk (orbitSetoid ρ) (-O.out) = Quotient.mk (orbitSetoid ρ) O.out := by
        rw [Quotient.out_eq]
        exact hcontra
      exact Quotient.exact this
    · intro O hO
      have hβ := hout O (Finset.mem_filter.1 hO).1
      rw [Finset.mem_filter]
      refine ⟨mem_orbits.2 ⟨-O.out, hneg _ hβ, rfl⟩, fun hs => (Finset.mem_filter.1 hO).2 ?_⟩
      obtain ⟨τ, hτ⟩ := exists_galois_eq_out (ρ := ρ) (-O.out)
      rw [← hτ, isSymmetric_galois_iff, isSymmetric_neg_iff] at hs
      exact hs
    · intro O _
      obtain ⟨τ, hτ⟩ := exists_galois_eq_out (ρ := ρ) (-O.out)
      show Quotient.mk (orbitSetoid ρ) (-(Quotient.mk (orbitSetoid ρ) (-O.out)).out) = O
      rw [← hτ, map_neg, neg_neg]
      refine (Quotient.sound ?_).trans (Quotient.out_eq O)
      exact ⟨τ, rfl⟩
  rw [hterm, ← Finset.prod_filter_mul_prod_filter_not (orbits ρ (R \ RH))
    (fun O => IsSymmetric ρ O.out), hasym, mul_one]
  rfl

end Toral

universe u

open Classical in
/-- Langlands–Shelstad's a-data step of Theorem 3.7.A from the change of `Δ_I` (Lemma 3.2.C):
`Δ_I` is multiplied by `∏ χ_α(b_α)` and `Δ_II` by its inverse (Lemma 3.3.C,
`deltaII_aDataChange`), and `Δ_III₁`, `Δ_III₂`, `Δ_IV` do not involve the `a`-data. -/
theorem deltaZeroADataChangeReduction : DeltaZeroADataChangeReductionStatement.{u} := by
  unfold DeltaZeroADataChangeReductionStatement DeltaZeroADataChangeStatement
  intro hI F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH v
    hdata γH γG c aData hreg hc hc'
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
  have hgal : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      characterLattice.galoisRepresentation F K c.torus σ α ∈ rootFinset K c.inclusion \
        rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro σ α hα
    rw [Finset.mem_sdiff] at hα ⊢
    refine ⟨hRgal σ α hα.1, fun h => hα.2 ?_⟩
    have := rootFinsetFrom_galois hfin σ⁻¹ h
    rwa [Representation.inv_self_apply] at this
  have hneg : ∀ α ∈ rootFinset K c.inclusion \
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding,
      -α ∈ rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    intro α hα
    rw [Finset.mem_sdiff] at hα ⊢
    exact ⟨hRneg α hα.1, fun h => hα.2 (by simpa using hRHneg _ h)⟩
  set X := aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
    (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
    c.chi c.aData aData with hX
  have hII : deltaIIOf K c.inclusion c.inclusionH c.embedding aData c.chi c.point =
      deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point * ((X⁻¹ : ℂˣ) : ℂ) :=
    deltaII_aDataChange hc.aDatum hc'.aDatum hc.chiDatum
      (isRationalPoint_pointValues F K c.torus _) hgal hneg
  have hI' : deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT =
      deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT * X :=
    hI F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c aData hreg hc hc'
  have key : ∀ A B x y d₁ d₂ d₃ : ℂ, x * y = 1 →
      A * B * d₁ * d₂ * d₃ = A * x * (B * y) * d₁ * d₂ * d₃ := by
    intro A B x y d₁ d₂ d₃ h
    linear_combination (-(A * B * d₁ * d₂ * d₃)) * h
  simp only [deltaZero]
  rw [hI', hII, Units.val_mul]
  exact key _ _ _ _ _ _ _ (Units.mul_inv X)

end Langlands.Endoscopy.TransferFactor
