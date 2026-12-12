import Langlands.Representation.RealReductive.ParabolicCartanRho
import Langlands.Representation.RealReductive.InvariantIntegralLeviChart
import Langlands.Representation.RealReductive.CartanConjugateCompact
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter

/-!
# The prefactor of the Levi reduction formula is bounded

Let `P = MAN` be a parabolic pair with split component `𝔞 = 𝔥 ∩ 𝔭`, `Φ` a positive system
adapted to `P`, and write `h = t · exp Y` (`t` in the Cartan subgroup `T` of the Levi Cartan of
`⁰L`, `Y ∈ 𝔞 ∩ ⁰𝔤`). For `(h, z)` in the ρ-cover of `H` and `(t, w)` in the ρ-cover of `T`, the
prefactor `z e^{−ρ_P(Y)} / w` of the Levi reduction formula is bounded independently of the
point (`exists_bound_levi_prefactor`):

* `T` is compact (it is isomorphic to `H ∩ K`), so `|w| = 1` (`norm_leviRhoCover_eq_one`);
* `|z|² = ∏_{β ∈ Φ} |ξ_β(h)|` with `|ξ_β(h)| = |ξ_β(t)| e^{Re β(Y)}`, `t ∈ K` bounds `|ξ_β(t)|`,
  and `∑_{β ∈ Φ} Re β(Y) = 2 ρ_P(Y)` (`sum_cartanRoot_splitToCartan`).
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

open RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The Cartan subgroup of the Levi Cartan in `⁰L` is compact: it is isomorphic to `H ∩ K`. -/
theorem compactSpace_leviCartanSubgroup (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype) :
    CompactSpace (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) := by
  obtain ⟨e', -⟩ := P.exists_zeroLeviCartanGroup_equiv zeroLeviLieAlgebraStatement h𝔥 hSplit
  have : CompactSpace (R.cartanCompactPart 𝔥) :=
    isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔥)
  let L := P.leviCartanGroupEquiv h𝔥 hSplit zeroLeviLieAlgebraStatement
  exact (L.symm.surjective.comp e'.symm.surjective).compactSpace
    (L.symm.continuous.comp e'.symm.continuous)

/-- The elements of the Cartan subgroup of the Levi Cartan lie in `K`. -/
theorem coe_leviZeroToSlice_mem_maximalCompact (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) :
    (((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) : P.leviSlice) : R.zeroGroup) : G) ∈
      R.maximalCompact := by
  obtain ⟨e', he'⟩ := P.exists_zeroLeviCartanGroup_equiv zeroLeviLieAlgebraStatement h𝔥 hSplit
  let L := P.leviCartanGroupEquiv h𝔥 hSplit zeroLeviLieAlgebraStatement
  have ht : t = L.symm (L t) := (L.symm_apply_apply t).symm
  have h2 : (((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) : P.leviSlice) : R.zeroGroup) :
      G) = ((((L t : P.zeroLevi.cartanSubgroup (P.zeroLeviCartan zeroLeviLieAlgebraStatement 𝔥)) :
        P.zeroLevi.zeroGroup) : P.zeroLeviSubgroup) : G) := by
    conv_lhs => rw [ht]
    rfl
  rw [h2, he' (L t)]
  exact (e' (L t)).2.2

/-- On the ρ-cover of the Levi Cartan subgroup, `|w| = 1`. -/
theorem norm_leviRhoCover_eq_one (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (S : Finset (P.leviCartan 𝔥 →ₗ[ℝ] ℂ)) {t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)}
    {w : ℂˣ} (hw : (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥) S) : ‖(w : ℂ)‖ = 1 := by
  have := P.compactSpace_leviCartanSubgroup h𝔥 hSplit
  have hw' : w ^ 2 = P.leviGroup.rhoSquareCharacter (P.leviCartan 𝔥) S t := hw
  have h2 : ‖(w : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hw', RealReductiveGroup.rhoSquareCharacter,
      MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod]
    exact Finset.prod_eq_one fun β _ => P.leviGroup.norm_cartanRootCharacter_eq_one β t
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- **The prefactor of the Levi reduction formula is bounded**: there is `B` with
`|z e^{−ρ_P(Y)} / w| ≤ B` whenever `(h, z)` lies in the ρ-cover of `H`, `h = t · exp Y` in Levi
coordinates and `(t, w)` lies in the ρ-cover of the Levi Cartan subgroup. -/
theorem exists_bound_levi_prefactor (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)} (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hadapt : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re) :
    ∃ B : ℝ, ∀ (x : R.rhoCover 𝔥 Φ) (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))
      (Y : P.splitZeroPart),
      ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
          R.zeroGroup) = (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) :
            R.zeroGroup) →
      ∀ (w : ℂˣ) (S : Finset (P.leviCartan 𝔥 →ₗ[ℝ] ℂ)),
        (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥) S →
        ‖((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) * (Real.exp (-P.rho (Y : P.splitPart)) : ℂ) /
            (w : ℂ)‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := R.exists_bound_cartanRootCharacter_of_conj_mem h𝔥 R.isCompact_maximalCompact
  set B₁ := max B₀ 1 with hB₁
  have hM : 1 ≤ B₁ ^ Φ.card := one_le_pow₀ (le_max_right _ _)
  refine ⟨B₁ ^ Φ.card, fun x t Y he w S hw => ?_⟩
  rw [norm_div, P.norm_leviRhoCover_eq_one h𝔥 hSplit S hw, div_one, norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  set h := (x : R.cartanSubgroup 𝔥 × ℂˣ).1 with hhdef
  let hY := R.cartanZeroExpToSubgroup hR h𝔥.1 (P.splitToCartanZero hSplit Y)
  have hYG : (((hY : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) =
      ((P.splitZeroExp Y : R.zeroGroup) : G) :=
    P.coe_cartanZeroExp_splitToCartanZero hSplit Y
  have hhG : (((h : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) =
      (((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) : P.leviSlice) : R.zeroGroup) : G) *
        ((P.splitZeroExp Y : R.zeroGroup) : G) := by
    have := congrArg (fun z : R.zeroGroup => (z : G)) he
    simpa only [Subgroup.coe_mul] using this.symm
  have hK : ∀ β, R.IsCartanRoot 𝔥 β →
      ‖(R.cartanRootCharacter 𝔥 β (h * hY⁻¹) : ℂ)‖ ≤ B₁ := by
    intro β hβ
    refine (hB₀ β hβ (h * hY⁻¹) 1 ?_).trans (le_max_left _ _)
    rw [inv_one, one_mul, mul_one]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hhG, hYG, mul_inv_cancel_right]
    exact P.coe_leviZeroToSlice_mem_maximalCompact h𝔥 hSplit t
  have hexp : ∀ β, R.IsCartanRoot 𝔥 β →
      ‖(R.cartanRootCharacter 𝔥 β hY : ℂ)‖ = Real.exp (P.restrictedRoot hSplit β Y) := by
    intro β hβ
    rw [cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔥 hβ
      (R.cartanZeroToCartan 𝔥 (P.splitToCartanZero hSplit Y)) hY (R.coe_cartanZeroExp_apply 𝔥 _),
      Complex.norm_exp]
    have : R.cartanZeroToCartan 𝔥 (P.splitToCartanZero hSplit Y) =
        P.splitToCartan hSplit (Y : P.splitPart) :=
      Subtype.ext (Subtype.ext (by
        rw [R.coe_cartanZeroToCartan_apply, coe_splitToCartanZero, coe_splitToCartan]))
    rw [this]
    rfl
  have hsum : 2 * P.rho (Y : P.splitPart) =
      ∑ β ∈ Φ, P.restrictedRoot hSplit β (Y : P.splitPart) := by
    have h1 := congrArg Complex.re (sum_cartanRoot_splitToCartan hSplit h𝔥 hΦ hadapt
      (Y : P.splitPart))
    rw [Complex.re_sum, Complex.ofReal_re] at h1
    exact h1.symm
  have hz2 : ‖((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ)‖ ^ 2 ≤
      B₁ ^ Φ.card * Real.exp (2 * P.rho (Y : P.splitPart)) := by
    have hx : (x : R.cartanSubgroup 𝔥 × ℂˣ).2 ^ 2 = R.rhoSquareCharacter 𝔥 Φ h := x.2
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hx, RealReductiveGroup.rhoSquareCharacter,
      MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod, hsum, Real.exp_sum,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun β _ => norm_nonneg _) fun β hβ => ?_
    have hβr : R.IsCartanRoot 𝔥 β := (hΦ.1 β).2 (Or.inl hβ)
    have hsplit : h = (h * hY⁻¹) * hY := by group
    rw [hsplit, map_mul, Units.val_mul, norm_mul, hexp β hβr]
    exact mul_le_mul_of_nonneg_right (hK β hβr) (Real.exp_pos _).le
  have he1 : Real.exp (-P.rho (Y : P.splitPart)) ^ 2 *
      Real.exp (2 * P.rho (Y : P.splitPart)) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add,
      show -P.rho (Y : P.splitPart) + -P.rho (Y : P.splitPart) + 2 * P.rho (Y : P.splitPart) = 0
        by ring, Real.exp_zero]
  have ha2 : (‖((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ)‖ * Real.exp (-P.rho (Y : P.splitPart))) ^ 2
      ≤ B₁ ^ Φ.card := by
    calc (‖((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ)‖ * Real.exp (-P.rho (Y : P.splitPart))) ^ 2
        = ‖((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ)‖ ^ 2 *
            Real.exp (-P.rho (Y : P.splitPart)) ^ 2 := by ring
      _ ≤ B₁ ^ Φ.card * Real.exp (2 * P.rho (Y : P.splitPart)) *
            Real.exp (-P.rho (Y : P.splitPart)) ^ 2 :=
          mul_le_mul_of_nonneg_right hz2 (by positivity)
      _ = B₁ ^ Φ.card := by rw [mul_assoc, mul_comm (Real.exp _), he1, mul_one]
  have ha0 : 0 ≤ ‖((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ)‖ * Real.exp (-P.rho (Y : P.splitPart)) :=
    by positivity
  nlinarith

end ParabolicPair

end Langlands.RealReductive

end
