import Langlands.Endoscopy.TransferFactor.Toral

/-! # Norm signs over symmetric Galois orbits under an equivariant bijection of roots -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeSigns

open Langlands.Endoscopy.TransferFactor

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {X : Type*} [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)

theorem rep_inv_apply (σ : K ≃ₐ[F] K) (α : X) : ρ σ⁻¹ (ρ σ α) = α := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rep_mul_apply (σ τ : K ≃ₐ[F] K) (α : X) : ρ (σ * τ) α = ρ σ (ρ τ α) := by
  rw [map_mul, Module.End.mul_apply]

/-- The norm condition is transported by a Galois automorphism. -/
theorem isRootNorm_galois (σ : K ≃ₐ[F] K) {α : X} {x x' : Kˣ} (hx : (x' : K) = σ (x : K))
    (h : IsRootNorm ρ α x) : IsRootNorm ρ (ρ σ α) x' := by
  obtain ⟨y, hy, τ, hτ, hxy⟩ := h
  refine ⟨Units.map (σ : K →+* K).toMonoidHom y, fun σ' hσ' => ?_, σ * τ * σ⁻¹, ?_, ?_⟩
  · have h1 : ρ (σ⁻¹ * σ' * σ) α = α := by
      rw [rep_mul_apply, rep_mul_apply, hσ', rep_inv_apply]
    have h2 := hy _ h1
    simp only [AlgEquiv.mul_apply] at h2
    change σ' (σ (y : K)) = σ (y : K)
    apply (σ⁻¹).injective
    rw [h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · rw [rep_mul_apply, rep_mul_apply, rep_inv_apply, hτ, map_neg]
  · rw [hx, hxy, map_mul]
    simp [AlgEquiv.mul_apply]

theorem isRootNorm_galois_iff (σ : K ≃ₐ[F] K) {α : X} {x x' : Kˣ} (hx : (x' : K) = σ (x : K)) :
    IsRootNorm ρ (ρ σ α) x' ↔ IsRootNorm ρ α x := by
  refine ⟨fun h => ?_, isRootNorm_galois ρ σ hx⟩
  have hx' : (x : K) = σ⁻¹ (x' : K) := by
    rw [hx]
    exact (AlgEquiv.symm_apply_apply σ _).symm
  have := isRootNorm_galois ρ σ⁻¹ hx' h
  rwa [rep_inv_apply] at this

theorem isSymmetric_galois (σ : K ≃ₐ[F] K) {α : X} :
    IsSymmetric ρ (ρ σ α) ↔ IsSymmetric ρ α := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨σ⁻¹ * τ * σ, ?_⟩
    rw [rep_mul_apply, rep_mul_apply, hτ, map_neg, rep_inv_apply]
  · rintro ⟨τ, hτ⟩
    refine ⟨σ * τ * σ⁻¹, ?_⟩
    rw [rep_mul_apply, rep_mul_apply, rep_inv_apply, hτ, map_neg]

variable {X' : Type*} [AddCommGroup X'] (ρ' : Representation ℤ (K ≃ₐ[F] K) X')

/-- The norm condition depends only on the stabilizers of the root and of its pair. -/
theorem isRootNorm_congr {β : X'} {α : X} (hfix : ∀ σ, ρ' σ β = β ↔ ρ σ α = α)
    (hneg : ∀ σ, ρ' σ β = -β ↔ ρ σ α = -α) (x : Kˣ) :
    IsRootNorm ρ' β x ↔ IsRootNorm ρ α x := by
  constructor
  · rintro ⟨y, hy, τ, hτ, hxy⟩
    exact ⟨y, fun σ hσ => hy σ ((hfix σ).mpr hσ), τ, (hneg τ).mp hτ, hxy⟩
  · rintro ⟨y, hy, τ, hτ, hxy⟩
    exact ⟨y, fun σ hσ => hy σ ((hfix σ).mp hσ), τ, (hneg τ).mpr hτ, hxy⟩

variable {ρ ρ'}

theorem out_mem {R : Finset X} (hR : ∀ σ, ∀ α ∈ R, ρ σ α ∈ R) {O : Quotient (orbitSetoid ρ)}
    (hO : O ∈ orbits ρ R) : O.out ∈ R := by
  classical
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hO
  obtain ⟨σ, hσ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid ρ) α))
  rw [← hσ]
  exact hR σ α hα

theorem mem_orbits {R : Finset X} {α : X} (hα : α ∈ R) :
    Quotient.mk (orbitSetoid ρ) α ∈ orbits ρ R := by
  classical
  exact Finset.mem_image.mpr ⟨α, hα, rfl⟩

theorem out_rel (α : X) : ∃ σ, ρ σ α = (Quotient.mk (orbitSetoid ρ) α).out :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid ρ) α))

open Classical in
/-- An equivariant bijection of Galois root sets, compatible with negation and with a
Galois-equivariant family of units, preserves the product of the norm signs over the
symmetric orbits. -/
theorem prod_sign_eq {R : Finset X} {R' : Finset X'}
    (hR : ∀ σ, ∀ α ∈ R, ρ σ α ∈ R) (hR' : ∀ σ, ∀ β ∈ R', ρ' σ β ∈ R')
    (hneg' : ∀ β ∈ R', -β ∈ R')
    (φ : {β // β ∈ R'} ≃ {α // α ∈ R})
    (hφσ : ∀ σ (β : {β // β ∈ R'}) (hβ : ρ' σ β.val ∈ R'), (φ ⟨_, hβ⟩).val = ρ σ (φ β).val)
    (hφneg : ∀ (β : {β // β ∈ R'}) (hβ : -β.val ∈ R'), (φ ⟨_, hβ⟩).val = -(φ β).val)
    (f : X → Kˣ) (f' : X' → Kˣ) (hf : ∀ σ, ∀ α ∈ R, (f (ρ σ α) : K) = σ (f α : K))
    (hff : ∀ β (hβ : β ∈ R'), f' β = f (φ ⟨β, hβ⟩).val) :
    ∏ O ∈ (orbits ρ' R').filter (fun O => IsSymmetric ρ' O.out),
        (if IsRootNorm ρ' O.out (f' O.out) then (1 : ℂ) else -1) =
      ∏ O ∈ (orbits ρ R).filter (fun O => IsSymmetric ρ O.out),
        (if IsRootNorm ρ O.out (f O.out) then (1 : ℂ) else -1) := by
  -- stabilizers correspond
  have hfix : ∀ (β : {β // β ∈ R'}) σ, ρ' σ β.val = β.val ↔ ρ σ (φ β).val = (φ β).val := by
    intro β σ
    rw [← hφσ σ β (hR' σ _ β.property)]
    constructor
    · intro h
      exact congrArg Subtype.val (congrArg φ (Subtype.ext h))
    · intro h
      exact congrArg Subtype.val (φ.injective (Subtype.ext h))
  have hnegfix : ∀ (β : {β // β ∈ R'}) σ, ρ' σ β.val = -β.val ↔ ρ σ (φ β).val = -(φ β).val := by
    intro β σ
    rw [← hφσ σ β (hR' σ _ β.property), ← hφneg β (hneg' _ β.property)]
    constructor
    · intro h
      exact congrArg Subtype.val (congrArg φ (Subtype.ext h))
    · intro h
      exact congrArg Subtype.val (φ.injective (Subtype.ext h))
  have hsym : ∀ β : {β // β ∈ R'}, IsSymmetric ρ' β.val ↔ IsSymmetric ρ (φ β).val := by
    intro β
    exact ⟨fun ⟨σ, h⟩ => ⟨σ, (hnegfix β σ).mp h⟩, fun ⟨σ, h⟩ => ⟨σ, (hnegfix β σ).mpr h⟩⟩
  have hnorm : ∀ β : {β // β ∈ R'},
      IsRootNorm ρ' β.val (f' β.val) ↔ IsRootNorm ρ (φ β).val (f (φ β).val) := by
    intro β
    rw [hff β.val β.property]
    exact isRootNorm_congr ρ ρ' (hfix β) (hnegfix β) _
  have hsign : ∀ σ, ∀ α ∈ R, (IsRootNorm ρ (ρ σ α) (f (ρ σ α)) ↔ IsRootNorm ρ α (f α)) :=
    fun σ α hα => isRootNorm_galois_iff ρ σ (hf σ α hα)
  refine Finset.prod_bij'
    (fun O hO => Quotient.mk (orbitSetoid ρ)
      (φ ⟨O.out, out_mem hR' (Finset.mem_filter.mp hO).1⟩).val)
    (fun O hO => Quotient.mk (orbitSetoid ρ')
      (φ.symm ⟨O.out, out_mem hR (Finset.mem_filter.mp hO).1⟩).val)
    ?_ ?_ ?_ ?_ ?_
  · intro O hO
    obtain ⟨hO1, hO2⟩ := Finset.mem_filter.mp hO
    set β : {β // β ∈ R'} := ⟨O.out, out_mem hR' hO1⟩
    refine Finset.mem_filter.mpr ⟨mem_orbits (φ β).property, ?_⟩
    obtain ⟨σ, hσ⟩ := out_rel (ρ := ρ) (φ β).val
    rw [← hσ, isSymmetric_galois]
    exact (hsym β).mp hO2
  · intro O hO
    obtain ⟨hO1, hO2⟩ := Finset.mem_filter.mp hO
    set α : {α // α ∈ R} := ⟨O.out, out_mem hR hO1⟩
    refine Finset.mem_filter.mpr ⟨mem_orbits (φ.symm α).property, ?_⟩
    obtain ⟨σ, hσ⟩ := out_rel (ρ := ρ') (φ.symm α).val
    rw [← hσ, isSymmetric_galois, hsym, Equiv.apply_symm_apply]
    exact hO2
  · intro O hO
    obtain ⟨hO1, _⟩ := Finset.mem_filter.mp hO
    set β : {β // β ∈ R'} := ⟨O.out, out_mem hR' hO1⟩
    obtain ⟨σ, hσ⟩ := out_rel (ρ := ρ) (φ β).val
    have hmem : ρ' σ β.val ∈ R' := hR' σ _ β.property
    have h1 : (Quotient.mk (orbitSetoid ρ) (φ β).val).out = (φ ⟨_, hmem⟩).val := by
      rw [← hσ, hφσ σ β hmem]
    have key : ∀ hq : (Quotient.mk (orbitSetoid ρ) (φ β).val).out ∈ R,
        (φ.symm ⟨_, hq⟩).val = ρ' σ β.val := by
      intro hq
      rw [show (⟨_, hq⟩ : {α // α ∈ R}) = φ ⟨_, hmem⟩ from Subtype.ext h1,
        Equiv.symm_apply_apply]
    rw [key]
    conv_rhs => rw [← Quotient.out_eq O]
    exact Quotient.sound ⟨σ, rfl⟩
  · intro O hO
    obtain ⟨hO1, _⟩ := Finset.mem_filter.mp hO
    set α : {α // α ∈ R} := ⟨O.out, out_mem hR hO1⟩
    obtain ⟨σ, hσ⟩ := out_rel (ρ := ρ') (φ.symm α).val
    have hmem : ρ' σ (φ.symm α).val ∈ R' := hR' σ _ (φ.symm α).property
    have key : ∀ hq : (Quotient.mk (orbitSetoid ρ') (φ.symm α).val).out ∈ R',
        (φ ⟨_, hq⟩).val = ρ σ α.val := by
      intro hq
      rw [show (⟨_, hq⟩ : {β // β ∈ R'}) = ⟨_, hmem⟩ from Subtype.ext hσ.symm,
        hφσ σ (φ.symm α) hmem, Equiv.apply_symm_apply]
    rw [key]
    conv_rhs => rw [← Quotient.out_eq O]
    exact Quotient.sound ⟨σ, rfl⟩
  · intro O hO
    obtain ⟨hO1, _⟩ := Finset.mem_filter.mp hO
    set β : {β // β ∈ R'} := ⟨O.out, out_mem hR' hO1⟩
    obtain ⟨σ, hσ⟩ := out_rel (ρ := ρ) (φ β).val
    rw [← hσ]
    exact if_congr ((hnorm β).trans (hsign σ _ (φ β).property).symm) rfl rfl

end Langlands.Endoscopy.LieKernel.NonstandardChangeSigns
