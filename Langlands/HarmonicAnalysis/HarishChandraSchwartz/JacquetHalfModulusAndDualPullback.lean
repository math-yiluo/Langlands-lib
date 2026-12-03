import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Jacquet.SmoothTwist
import Langlands.Representation.Smooth.Contragredient.Definitions

/-! # Jacquet half moduli and pullback of smooth duals -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uW uH uX

open scoped NNReal

namespace Langlands.Aubert.General

section JacquetLevi

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- The closed half modulus and the closed inverse half modulus multiply to one. -/
theorem closedHalfCharacter_mul_closedInverseHalfCharacter (U M : Subgroup G)
    (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G)) (m : M) :
    ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) = 1 := by
  rw [← Units.val_mul]
  change ((Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter U hU M hMU)) m *
    (Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter U hU M hMU)))⁻¹ m : ℂˣ) : ℂ) = 1
  rw [MonoidHom.inv_apply, mul_inv_cancel, Units.val_one]

/-- In the normalized Jacquet module, the class of `m · v` is `δ^{1/2}(m)` times the normalized
action of `m` on the class of `v`. -/
theorem normalizedJacquetFunctor_mk_levi (U M : Subgroup G) (hU : IsClosed (U : Set G))
    (hMU : M ≤ Subgroup.normalizer (U : Set G)) (A : SmoothRep.{0, uG, uW} ℂ G) (m : M) (v : A) :
    Jacquet.Localization.mk A.representation U 1 (A.representation m v) =
      ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) •
        ((normalizedJacquetFunctor U M hU hMU).obj A).representation m
          (Jacquet.Localization.mk A.representation U 1 v) := by
  rw [normalizedJacquetFunctor_obj_apply]
  change Jacquet.Localization.mk A.representation U 1 (A.representation m v) =
    ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) •
      (((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) •
        Jacquet.Localization.mk A.representation U 1 (A.representation m v))
  rw [smul_smul, closedHalfCharacter_mul_closedInverseHalfCharacter, one_smul]

/-- If the closed restricted modulus at `m` is the inverse of a positive character `d` at `h`,
the closed half modulus at `m` is the inverse half character of `d` at `h`. -/
theorem closedHalfCharacter_eq_of_restrict_eq_inv {H : Type uH} [Group H] (U M : Subgroup G)
    (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G)) (m : M)
    (d : H →* ℝ≥0ˣ) (h : H) (hd : HaarModulus.closedRestrictCharacter U hU M hMU m = d⁻¹ h) :
    ((HaarModulus.closedHalfCharacter U hU M hMU m : ℂˣ) : ℂ) =
      ((Jacquet.inverseHalfCharacter d h : ℂˣ) : ℂ) := by
  change ((Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
    (HaarModulus.closedRestrictCharacter U hU M hMU)) m : ℂˣ) : ℂ) = _
  rw [Jacquet.complexCharacter_apply, Jacquet.positiveHalfCharacter_apply, hd,
    Jacquet.inverseHalfCharacter_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    NNReal.sqrt_inv, NNReal.coe_inv, Complex.ofReal_inv]

end JacquetLevi

section TwistedLift

variable {G : Type uG} [Group G] {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Multiplying by the inverse character cancels a character scalar. -/
theorem inv_character_smul_of_eq_smul {M : Type uH} [Group M] (χ : M →* ℂˣ) (m : M) {x y : W}
    (h : x = ((χ m : ℂˣ) : ℂ) • y) : ((χ⁻¹ m : ℂˣ) : ℂ) • x = y := by
  rw [h, smul_smul, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel, Units.val_one,
    one_smul]

/-- A linear map constant on the orbits of `N` and covariant under `M` with the character `χ`
descends to an intertwiner from the `χ`-twisted Jacquet action of `M`. -/
def twistedLiftIntertwining (ρ : Representation ℂ G V) (N M : Subgroup G)
    (hMN : M ≤ Subgroup.normalizer N) (χ : M →* ℂˣ) (σ : Representation ℂ M W)
    (L : V →ₗ[ℂ] W) (hN : ∀ n : N, L ∘ₗ ρ n = L)
    (hM : ∀ (m : M) (v : V), ((χ m : ℂˣ) : ℂ) • L (ρ m v) = σ m (L v)) :
    (Jacquet.characterTwistedAction ρ N M hMN χ).IntertwiningMap σ where
  toLinearMap := Jacquet.lift ρ N L hN
  isIntertwining' m := by
    apply Representation.Coinvariants.hom_ext
    apply LinearMap.ext
    intro v
    change Jacquet.lift ρ N L hN (((χ m : ℂˣ) : ℂ) • Jacquet.mk ρ N (ρ m v)) = σ m (L v)
    rw [map_smul]
    exact hM m v

theorem twistedLiftIntertwining_mk (ρ : Representation ℂ G V) (N M : Subgroup G)
    (hMN : M ≤ Subgroup.normalizer N) (χ : M →* ℂˣ) (σ : Representation ℂ M W)
    (L : V →ₗ[ℂ] W) (hN : ∀ n : N, L ∘ₗ ρ n = L)
    (hM : ∀ (m : M) (v : V), ((χ m : ℂˣ) : ℂ) • L (ρ m v) = σ m (L v)) (v : V) :
    twistedLiftIntertwining ρ N M hMN χ σ L hN hM (Jacquet.mk ρ N v) = L v :=
  rfl

/-- The descended intertwiner is nonzero as soon as the linear map is nonzero at some vector. -/
theorem twistedLiftIntertwining_ne_zero (ρ : Representation ℂ G V) (N M : Subgroup G)
    (hMN : M ≤ Subgroup.normalizer N) (χ : M →* ℂˣ) (σ : Representation ℂ M W)
    (L : V →ₗ[ℂ] W) (hN : ∀ n : N, L ∘ₗ ρ n = L)
    (hM : ∀ (m : M) (v : V), ((χ m : ℂˣ) : ℂ) • L (ρ m v) = σ m (L v)) {v : V}
    (hv : L v ≠ 0) : twistedLiftIntertwining ρ N M hMN χ σ L hN hM ≠ 0 := by
  intro h
  apply hv
  have h2 : twistedLiftIntertwining ρ N M hMN χ σ L hN hM (Jacquet.mk ρ N v) = 0 := by
    rw [h]
    rfl
  exact h2

/-- A factorization through subgroup elements gives a factorization by members. -/
theorem exists_mem_mul_of_exists {H : Type uH} [Group H] [TopologicalSpace H] {P : Subgroup H}
    {K : OpenSubgroup H} (h : ∀ g : H, ∃ q : P, ∃ k : K, g = (q : H) * (k : H)) :
    ∀ g : H, ∃ q ∈ P, ∃ k ∈ K, g = q * k := fun g => by
  obtain ⟨q, k, hg⟩ := h g
  exact ⟨q, q.property, k, k.property, hg⟩

end TwistedLift

section DualPullback

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A smooth functional of `ρ` is a smooth functional of the pullback of `ρ` along a topological
group isomorphism. -/
def smoothDualPullbackLinearEquiv (ρ : Representation ℂ G V) (e : H ≃ₜ* G) :
    SmoothDual ρ ≃ₗ[ℂ] SmoothDual (ρ.comp e.toMonoidHom) where
  toFun ℓ := ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ e ℓ.val).mpr ℓ.property⟩
  invFun ℓ := ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ e ℓ.val).mp ℓ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem smoothDualPullbackLinearEquiv_val (ρ : Representation ℂ G V) (e : H ≃ₜ* G)
    (ℓ : SmoothDual ρ) : (smoothDualPullbackLinearEquiv ρ e ℓ).val = ℓ.val :=
  rfl

/-- The identification intertwines the contragredient of `ρ` at `e h` with the contragredient
of the pullback at `h`. -/
theorem smoothDualPullbackLinearEquiv_map (ρ : Representation ℂ G V) (e : H ≃ₜ* G) (h : H)
    (ℓ : SmoothDual ρ) :
    smoothDualPullbackLinearEquiv ρ e (smoothContragredient ρ (e h) ℓ) =
      smoothContragredient (ρ.comp e.toMonoidHom) h (smoothDualPullbackLinearEquiv ρ e ℓ) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change ℓ.val (ρ ((e h)⁻¹) v) = ℓ.val (ρ (e h⁻¹) v)
  rw [map_inv e h]

end DualPullback

end Langlands.Aubert.General
