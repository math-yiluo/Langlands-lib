import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! # The inducing representation inside the restriction of a constituent -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)]
  (π : H →* (E →L[ℂ] E))

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "σ" => finiteIndexInducedAction H π

/-- Evaluation at the identity coset, corrected by the inverse of the action of
its chosen representative, intertwines the restricted induction with `π`. -/
def finiteIndexInducedIdentityEvaluation : boundedIntertwiners ((σ).comp H.subtype) π := by
  let a : H := ⟨(1 : Q).out, (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' _)⟩
  refine ⟨(π a⁻¹).comp (PiLp.proj 2 (fun _ : Q => E) 1), ?_⟩
  intro h x
  change π a⁻¹ (σ (h : G) x (1 : Q)) = π h (π a⁻¹ (x (1 : Q)))
  rw [finiteIndexInducedAction_apply_subgroup]
  have ha : MulAut.conjNormal (1 : Q).out h = a * h * a⁻¹ := Subtype.ext rfl
  simp only [ha, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

omit [H.Normal] [Fintype (G ⧸ H)] [CompleteSpace E] in
private theorem inducingAction_apply_eq_zero {h : H} {x : E} (hx : π h x = 0) : x = 0 := by
  have he := congrArg (π h⁻¹) hx
  simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self, map_zero] using he

omit [CompleteSpace E] in
private theorem exists_ne_zero_identity_coordinate
    (M : Submodule ℂ P) (hM : ∀ g (x : M), σ g x ∈ M) (hne : M ≠ ⊥) :
    ∃ x : M, (x : P) (1 : Q) ≠ 0 := by
  by_contra! h
  let : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  apply hx
  apply Subtype.ext
  apply PiLp.ext
  intro q
  have he := h ⟨σ q.out x, hM q.out x⟩
  change σ q.out x (1 : Q) = 0 at he
  have hq : QuotientGroup.mk' H q.out = q := QuotientGroup.out_eq' q
  rw [finiteIndexInducedAction_apply, one_mul, hq] at he
  exact inducingAction_apply_eq_zero H π he

/-- Every nonzero closed invariant subspace of the induction contains a closed
subspace of its restriction to `H` unitarily equivalent to the original action. -/
theorem exists_originalConstituent_restrict_finiteIndexInducedAction
    (hunit : ∀ h x y, ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) (M : Submodule ℂ P)
    (hclosed : IsClosed (M : Set P)) (hM : ∀ g (x : M), σ g x ∈ M) (hne : M ≠ ⊥) :
    ∃ (N : Submodule ℂ P), N ≤ M ∧ IsClosed (N : Set P) ∧
      ∃ (hN : ∀ (h : H) (x : N), σ (h : G) x ∈ N) (e : N ≃ₗᵢ[ℂ] E),
        ∀ (h : H) (x : N), e ⟨σ (h : G) x, hN h x⟩ = π h (e x) := by
  classical
  obtain ⟨x, hx⟩ := exists_ne_zero_identity_coordinate H π M hM hne
  obtain ⟨s, hs, -, hsup⟩ :=
    exists_finiteOrthogonalIrreducibleDecomposition_restrict_finiteIndexInducedAction H π hunit
      hirr M hclosed (fun h x hx => hM (h : G) ⟨x, hx⟩)
  let L := finiteIndexInducedIdentityEvaluation H π
  obtain ⟨N, hNs, y, hy⟩ : ∃ N ∈ s, ∃ y : N, L.val y ≠ 0 := by
    by_contra! he
    have hle : s.sup id ≤ L.val.ker :=
      Finset.sup_le fun N hNs y hy => he N hNs ⟨y, hy⟩
    have hxe : L.val x = 0 := hle (hsup.symm ▸ x.property)
    exact hx (inducingAction_apply_eq_zero H π hxe)
  obtain ⟨hNclosed, hN, hNirr⟩ := hs N hNs
  let : CompleteSpace N := hNclosed.completeSpace_coe
  let ρ := invariantSubmoduleRepresentation ((σ).comp H.subtype) N hN
  let T : N →L[ℂ] E := (L : P →L[ℂ] E).comp N.subtypeL
  have hT (h : H) (z : N) : T (ρ h z) = π h (T z) := by
    exact L.property h (z : P)
  have hTne : T ≠ 0 := by
    intro he
    exact hy (DFunLike.congr_fun he y)
  have hunitρ (h : H) (x y : N) : ⟪ρ h x, ρ h y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_finiteIndexInducedAction H π hunit h x y
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
    ρ π hunitρ hunit hNirr hirr ⟨T, hT⟩ hTne
  exact ⟨N, hsup ▸ Finset.le_sup (f := id) hNs, hNclosed, hN, e, he⟩

end Langlands.Archimedean
