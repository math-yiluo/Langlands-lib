import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.EllipticCartanStructure

/-!
# The ρ-cover of an elliptic Cartan subgroup

For an elliptic Cartan subalgebra `𝔥` (θ-stable with `𝔥 ∩ 𝔭 = 𝔞_G`), every root is imaginary
(`IsEllipticCartan.isImaginaryCartanRoot`), so the imaginary signature of two positive systems is
`ε_I(P, P') = (−1)^{#(P' \ P)}`. This module also compares the Weyl denominators of two positive
systems through the identification of ρ-covers (`weylDenominator_rhoCoverTransferMap`), and
defines the characters `(h, z) ↦ z ψ(h)` of the ρ-cover (`rhoCoverCharacter`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

open Classical

/-! ### Roots of an elliptic Cartan subalgebra are imaginary -/

/-- For a `†`-stable `𝔥` and a root `α`, the functional `Y ↦ −conj(α(Y†))` is `−α`. -/
theorem daggerConjRoot_eq_neg (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot 𝔥 α) : R.daggerConjRoot h𝔥 α = -α := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hne := R.complexTraceForm_complexDagger_ne_zero hX0
  have hmem := complexDagger_mem_cartanRootSpace h𝔥 hX
  have hsum := add_eq_zero_of_complexTraceForm_ne_zero hX hmem hne
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)

/-- For an elliptic Cartan subalgebra `𝔥`, `𝔥 ∩ 𝔭 = 𝔞_G`. -/
theorem IsEllipticCartan.inf_pSpace_eq (h𝔥 : R.IsEllipticCartan 𝔥) :
    𝔥.toSubmodule ⊓ R.pSpace = R.lieSplitComponent := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro A hA
    exact ⟨lieSplitComponent_le_cartan h𝔥.1.1 hA, (R.mem_lieSplitComponent.1 hA).1⟩
  · have h := h𝔥.2
    unfold splitRank at h
    omega

/-- **The roots of an elliptic Cartan subalgebra are imaginary.** For `Y ∈ 𝔥`, `Y + Y†` lies in
`𝔥 ∩ 𝔭 = 𝔞_G`, on which roots vanish, while `α(Y†) = conj(α(Y))` (`daggerConjRoot_eq_neg`);
hence `2 Re α(Y) = Re α(Y + Y†) = 0`. -/
theorem IsEllipticCartan.isImaginaryCartanRoot (h𝔥 : R.IsEllipticCartan 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot 𝔥 α) : R.IsImaginaryCartanRoot 𝔥 α := by
  refine ⟨hα, fun Y => ?_⟩
  have hdag := daggerLie_mem_of_isThetaStableCartan h𝔥.1
  let Yd : 𝔥 := ⟨R.daggerLie Y, hdag Y Y.2⟩
  have hD := LinearMap.congr_fun (daggerConjRoot_eq_neg hdag hα) Y
  have h1 : starRingEnd ℂ (α Yd) = α Y := by
    simpa [daggerConjRoot, Yd] using hD
  have hp : ((Y + Yd : 𝔥) : R.lieAlgebra) ∈ R.lieSplitComponent := by
    rw [← h𝔥.inf_pSpace_eq]
    refine ⟨(Y + Yd).2, ?_⟩
    change R.dagger ((Y : 𝔸) + R.dagger (Y : 𝔸)) = (Y : 𝔸) + R.dagger (Y : 𝔸)
    rw [R.dagger.apply_add, R.dagger.apply_apply, add_comm]
  have h0 := cartanRoot_apply_eq_zero_of_mem_lieSplitComponent hα hp
  rw [map_add] at h0
  have h2 : (α Yd).re = (α Y).re := by
    rw [← h1, Complex.conj_re]
  have h3 := congrArg Complex.re h0
  rw [Complex.add_re, Complex.zero_re, h2] at h3
  linarith

/-! ### The imaginary signature of an elliptic Cartan subalgebra -/

/-- `#(P \ Q) = #(Q \ P)` for positive systems `P`, `Q`: `α ↦ −α` exchanges the two sets. -/
theorem card_sdiff_comm {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hQ : R.IsCartanPositiveSystem 𝔥 Q) : (P \ Q).card = (Q \ P).card := by
  refine Finset.card_nbij' (fun α => -α) (fun α => -α) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hα ⊢
    exact ⟨(hQ.neg_mem_iff (hP.isCartanRoot hα.1)).2 hα.2, hP.2.1 α hα.1⟩
  · intro α hα
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hα ⊢
    exact ⟨(hP.neg_mem_iff (hQ.isCartanRoot hα.1)).2 hα.2, hQ.2.1 α hα.1⟩
  · intro α _
    exact neg_neg α
  · intro α _
    exact neg_neg α

/-- **`ε_I(P, P') = (−1)^{#(P' \ P)}`** for an elliptic Cartan subalgebra, all of whose roots are
imaginary. -/
theorem IsEllipticCartan.imaginarySignature_eq (h𝔥 : R.IsEllipticCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP' : R.IsCartanPositiveSystem 𝔥 P') :
    R.imaginarySignature 𝔥 P P' = (-1) ^ (P' \ P).card := by
  rw [imaginarySignature, Finset.filter_true_of_mem]
  intro α hα
  exact h𝔥.isImaginaryCartanRoot (hP'.isCartanRoot (Finset.mem_sdiff.1 hα).1)

/-! ### Weyl denominators under the identification of ρ-covers -/

/-- `(h, z) ↦ (h, z ξ_{ρ'−ρ}(h))` maps the ρ-cover of `P` to that of `P'`. -/
theorem rhoCoverTransfer_mem (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    {x : R.cartanSubgroup 𝔥 × ℂˣ} (hx : x ∈ R.rhoCover 𝔥 P) :
    R.rhoCoverTransfer 𝔥 P P' x ∈ R.rhoCover 𝔥 P' := by
  have hf : ∀ α ∈ P, (fun β => R.cartanRootCharacter 𝔥 β x.1) (-α) =
      ((fun β => R.cartanRootCharacter 𝔥 β x.1) α)⁻¹ := fun α _ =>
    cartanRootCharacter_neg h𝔥 α x.1
  rw [mem_rhoCover] at hx ⊢
  rw [rhoCoverTransfer, mul_pow, hx, rhoSquareCharacter_apply, rhoSquareCharacter_apply]
  exact prod_mul_prod_sdiff_sq hP hP hP' _ hf

/-- The identification of the ρ-cover of `P` with that of `P'`, as a map of ρ-covers. -/
def rhoCoverTransferMap (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (x : R.rhoCover 𝔥 P) : R.rhoCover 𝔥 P' :=
  ⟨R.rhoCoverTransfer 𝔥 P P' x, rhoCoverTransfer_mem h𝔥 hP hP' x.2⟩

/-- **The Weyl denominators of two positive systems**: `Δ_{P'}(h, z ξ_{ρ'−ρ}(h)) =
(−1)^{#(P' \ P)} Δ_P(h, z)`. For `α ∈ P' \ P` one has `−α ∈ P \ P'`, and
`ξ_α (1 − ξ_α⁻¹) = ξ_α − 1 = −(1 − ξ_{−α}⁻¹)` since `ξ_{−α} = ξ_α⁻¹`. -/
theorem weylDenominator_rhoCoverTransferMap (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hP' : R.IsCartanPositiveSystem 𝔥 P') (x : R.rhoCover 𝔥 P) :
    R.weylDenominator 𝔥 P' (rhoCoverTransferMap h𝔥 hP hP' x) =
      (-1) ^ (P' \ P).card * R.weylDenominator 𝔥 P x := by
  set h := (x : R.cartanSubgroup 𝔥 × ℂˣ).1
  set z := (x : R.cartanSubgroup 𝔥 × ℂˣ).2
  let f : (𝔥 →ₗ[ℝ] ℂ) → ℂ := fun α => ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ)
  have hneg : ∀ α, R.IsCartanRoot 𝔥 α → f (-α) = (f α)⁻¹ := fun α _ => by
    simp only [f, cartanRootCharacter_neg h𝔥 α h, Units.val_inv_eq_inv_val]
  have hne : ∀ α, f α ≠ 0 := fun α => Units.ne_zero _
  -- the factor over `P \ P'`, reindexed by `α ↦ −α` over `P' \ P`
  have hswap : ∏ β ∈ P \ P', (1 - (f β)⁻¹) = ∏ α ∈ P' \ P, (1 - f α) := by
    refine Finset.prod_nbij' (fun β => -β) (fun α => -α) ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_sdiff] at hβ ⊢
      exact ⟨(hP'.neg_mem_iff (hP.isCartanRoot hβ.1)).2 hβ.2, hP.2.1 β hβ.1⟩
    · intro α hα
      simp only [Finset.mem_sdiff] at hα ⊢
      exact ⟨(hP.neg_mem_iff (hP'.isCartanRoot hα.1)).2 hα.2, hP'.2.1 α hα.1⟩
    · intro β _
      exact neg_neg β
    · intro α _
      exact neg_neg α
    · intro β hβ
      rw [hneg β (hP.isCartanRoot (Finset.mem_sdiff.1 hβ).1)]
  have hsd : (∏ α ∈ P' \ P, f α) * ∏ α ∈ P' \ P, (1 - (f α)⁻¹) =
      (-1) ^ (P' \ P).card * ∏ α ∈ P' \ P, (1 - f α) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [mul_sub, mul_one, mul_inv_cancel₀ (hne α)]
    ring
  have hL : R.weylDenominator 𝔥 P' (rhoCoverTransferMap h𝔥 hP hP' x) =
      (z : ℂ) * ((∏ α ∈ P' \ P, f α) * ∏ α ∈ P', (1 - (f α)⁻¹)) := by
    simp only [weylDenominator, rhoCoverTransferMap, rhoCoverTransfer, Units.val_mul,
      Units.coe_prod, Units.val_inv_eq_inv_val, f, h, z]
    ring
  have hR : R.weylDenominator 𝔥 P x = (z : ℂ) * ∏ α ∈ P, (1 - (f α)⁻¹) := by
    simp only [weylDenominator, Units.val_inv_eq_inv_val, f, h, z]
  rw [hL, hR, ← Finset.prod_inter_mul_prod_sdiff P' P, ← Finset.prod_inter_mul_prod_sdiff P P',
    hswap, Finset.inter_comm P' P]
  linear_combination (z : ℂ) * (∏ α ∈ P ∩ P', (1 - (f α)⁻¹)) * hsd

/-! ### Characters `(h, z) ↦ z ψ(h)` of the ρ-cover -/

variable (R 𝔥) in
/-- The character `(h, z) ↦ z ψ(h)` of the ρ-cover of `P`, for a character `ψ` of `B`. -/
def rhoCoverCharacter (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (ψ : R.cartanSubgroup 𝔥 →* ℂˣ) :
    R.rhoCover 𝔥 P →* ℂˣ :=
  ((MonoidHom.snd _ _ * ψ.comp (MonoidHom.fst _ _))).comp (R.rhoCover 𝔥 P).subtype

theorem rhoCoverCharacter_apply (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (ψ : R.cartanSubgroup 𝔥 →* ℂˣ)
    (x : R.rhoCover 𝔥 P) :
    R.rhoCoverCharacter 𝔥 P ψ x =
      (x : R.cartanSubgroup 𝔥 × ℂˣ).2 * ψ (x : R.cartanSubgroup 𝔥 × ℂˣ).1 :=
  rfl

/-- `(h, z) ↦ z ψ(h)` is a genuine character of the ρ-cover when `ψ` is continuous. -/
theorem isGenuineRhoCoverCharacter_rhoCoverCharacter (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    {ψ : R.cartanSubgroup 𝔥 →* ℂˣ} (hψ : Continuous ψ) :
    R.IsGenuineRhoCoverCharacter 𝔥 P (R.rhoCoverCharacter 𝔥 P ψ) := by
  refine ⟨?_, fun x y h1 h2 => ?_⟩
  · exact (continuous_snd.mul (hψ.comp continuous_fst)).comp continuous_subtype_val
  · rw [rhoCoverCharacter_apply, rhoCoverCharacter_apply, h1, h2, neg_mul]

end RealReductiveGroup

end Langlands.RealReductive
