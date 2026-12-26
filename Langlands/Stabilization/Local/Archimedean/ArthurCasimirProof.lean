import Langlands.Stabilization.Local.Archimedean.ArthurCasimirTwist
import Langlands.Stabilization.Local.Archimedean.HarishChandraMapProof
import Langlands.Stabilization.Local.Archimedean.ArthurDecomposition

/-! # Arthur's constant of the Casimir element -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (D : RealLeviDatum L H E)

local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

/-- The summand `n_χ |χ(X)| (1 - c_χ)⁻¹ (1 - c_χ⁻¹)⁻¹` of `C^G_M` at a weight `χ`. -/
def casimirTerm (σ : L →ₗ[ℂ] L) (X : D.a) (χ : H → ℂ) : ℂ :=
  (twistOrbitLength H σ χ : ℂ) * ((‖χ (D.ι X)‖ : ℝ) : ℂ) *
    ((1 - twistRootValue H σ χ)⁻¹ * (1 - (twistRootValue H σ χ)⁻¹)⁻¹)

/-- Half of Arthur's constant of `Φ e Φ d + Φ d Φ e`, for root vectors `e` of weight `χ` and `d`
of weight `-χ` with `B(e, d) = 1`, is `-n_χ |χ(X)| (1 - c_χ)⁻¹ (1 - c_χ⁻¹)⁻¹` if `d = 1` and `0`
otherwise. -/
theorem arthurConstant_pair [FiniteDimensional ℂ L] (hAD : ArthurDecompositionStatement.{v})
    (hC : IsSplitCartan H) (hsymm : ∀ x y : L, D.B x y = D.B y x) (σ : L ≃ₗ⁅ℂ⁆ L)
    (hσH : ∀ h : L, h ∈ H → σ h ∈ H)
    (hσa : ∀ x : D.a, σ ((D.ι x : H) : L) = ((D.ι x : H) : L))
    (hσB : ∀ x y : L, D.B (σ x) (σ y) = D.B x y)
    (hq : ∀ x ∈ rootSubmodule H, σ.toLieHom.toLinearMap x ∈ rootSubmodule H)
    (hdet : starDiscriminant H σ.toLieHom.toLinearMap ≠ 0)
    (ν : D.A →ₗ[ℂ] ℂ) (hθ : ∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0)
    {X : D.a} (hX : ‖X‖ = 1) (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0)
    {χ : H → ℂ} (hχ0 : χ ≠ 0) {e d : rootSubmodule H} (he : (e : L) ∈ weightSpace L χ)
    (hd : (d : L) ∈ weightSpace L (-χ)) (hed : D.B e d = 1) :
    (1 / 2 : ℂ) * D.arthurConstant ν
      (ιU (twistInverse σ.toLieHom.toLinearMap hq hdet e : L) *
          ιU (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) +
        ιU (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) *
          ιU (twistInverse σ.toLieHom.toLinearMap hq hdet e : L)) =
      if D.codim = 1 then -casimirTerm D σ.toLieHom.toLinearMap X χ else 0 := by
  have he0 : (e : L) ≠ 0 := by
    intro h
    rw [h, LinearMap.map_zero₂] at hed
    exact zero_ne_one hed
  have hxw : ∀ u : D.a, ⁅((D.ι u : H) : L), (twistInverse σ.toLieHom.toLinearMap hq hdet e : L)⁆ =
      χ (D.ι u) • (twistInverse σ.toLieHom.toLinearMap hq hdet e : L) := fun u =>
    lie_twistInverse σ.toLieHom.toLinearMap hq hdet hC (fun a b => σ.map_lie a b) (D.ι u).2
      (hσa u) ((mem_weightSpace _ _).mp he (D.ι u))
  have hyw : ∀ u : D.a, ⁅((D.ι u : H) : L), (twistInverse σ.toLieHom.toLinearMap hq hdet d : L)⁆ =
      -χ (D.ι u) • (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) := fun u =>
    lie_twistInverse σ.toLieHom.toLinearMap hq hdet hC (fun a b => σ.map_lie a b) (D.ι u).2
      (hσa u) ((mem_weightSpace _ _).mp hd (D.ι u))
  obtain ⟨r, hrR, hr⟩ := D.root_restrict χ (weightSpace_ne_bot_of_mem he he0)
  by_cases h0 : ∀ u : D.a, χ (D.ι u) = 0
  · rw [arthurConstant_zero_weight D hAD hC ν (twistInverse σ.toLieHom.toLinearMap hq hdet e).2
      (twistInverse σ.toLieHom.toLinearMap hq hdet d).2 (fun u => by rw [hxw, h0, zero_smul])
      (fun u => by rw [hyw, h0, neg_zero, zero_smul]), mul_zero]
    split_ifs
    · simp [casimirTerm, h0 X]
    · rfl
  · push Not at h0
    obtain ⟨u₀, hu₀⟩ := h0
    have hrR' : r ∈ D.R := hrR.resolve_left (by
      rintro rfl
      apply hu₀
      rw [hr u₀, inner_zero_left, Complex.ofReal_zero])
    have hx' : ∀ u : D.a, ⁅((D.ι u : H) : L), (twistInverse σ.toLieHom.toLinearMap hq hdet e : L)⁆ =
        ((⟪r, (u : E)⟫ : ℝ) : ℂ) • (twistInverse σ.toLieHom.toLinearMap hq hdet e : L) :=
      fun u => by rw [hxw, hr]
    have hy' : ∀ u : D.a, ⁅((D.ι u : H) : L), (twistInverse σ.toLieHom.toLinearMap hq hdet d : L)⁆ =
        -((⟪r, (u : E)⟫ : ℝ) : ℂ) • (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) :=
      fun u => by rw [hyw, hr]
    split_ifs with hd1
    · have hrX : ⟪r, (X : E)⟫ ≠ 0 := by
        intro h
        apply hu₀
        rw [hr u₀, inner_eq_mul D hd1 hX hXc hrR' u₀.2, h, zero_mul, Complex.ofReal_zero]
      rw [arthurConstant_codim_one D hAD hC hsymm hd1 hX hXc ν hθ hrR' hrX hx' hy',
        form_twistInverse σ hσH hC hq hdet D.B D.B_invariant hσB hχ0 he hd hed]
      unfold casimirTerm
      rw [hr X, Complex.norm_real, Real.norm_eq_abs]
      ring
    · have hres : restrictedRoot D.a r ≠ 0 := by
        intro h
        apply hu₀
        rw [hr u₀, ← inner_restrictedRoot D r u₀, h, Submodule.coe_zero, inner_zero_left,
          Complex.ofReal_zero]
      rw [arthurConstant_of_ne_one D hAD hC hd1 ν hrR' hres hx' hy', mul_zero]

open Classical in
/-- `C^G_M` as a sum over the root vectors of a weight basis. -/
theorem casimirConstant_eq (σ : L →ₗ[ℂ] L) (X : D.a) (W : WeightBasis H) :
    D.casimirConstant σ X =
      if D.codim = 1 then -∑ r : RootIndex W, casimirTerm D σ X ⇑(W.w r) else 0 := by
  classical
  unfold RealLeviDatum.casimirConstant
  split_ifs with hd
  · congr 1
    have h1 : ∀ χ : H → ℂ, (∑ᶠ (_ : ∃ x : D.a, χ (D.ι x) ≠ 0), casimirTerm D σ X χ) =
        casimirTerm D σ X χ := by
      intro χ
      rw [finsum_eq_if]
      split_ifs with h
      · rfl
      · push Not at h
        simp [casimirTerm, h X]
    change ∑ᶠ (χ : H → ℂ) (_ : χ ∈ cartanRoots H) (_ : ∃ x : D.a, χ (D.ι x) ≠ 0),
      casimirTerm D σ X χ = _
    simp only [h1]
    have hbij : Set.BijOn (fun r : RootIndex W => ⇑(W.w r)) Set.univ (cartanRoots H) := by
      refine ⟨fun r _ => ⟨r.2, W.weightSpace_ne_bot r⟩, fun r _ r' _ h => ?_, fun χ hχ => ?_⟩
      · exact Subtype.ext (W.line r r' r.2 (DFunLike.coe_injective h))
      · obtain ⟨i, hi⟩ := W.exists_index hχ.2
        exact ⟨⟨i, by rw [hi]; exact hχ.1⟩, Set.mem_univ _, hi⟩
    rw [← finsum_mem_eq_of_bijOn _ hbij (fun r _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  · rfl

/-- Mœglin–Waldspurger IX.1.7, Proposition, from Harish-Chandra's lemma (IX.1.5) and the
existence and uniqueness of Arthur's decomposition of `U(𝔤)`. -/
theorem arthurCasimir_of (hHC : HarishChandraMapStatement.{v})
    (hAD : ArthurDecompositionStatement.{v}) : ArthurCasimirStatement.{v} := by
  intro L _ _ _ H hC E _ _ _ D hB hsymm hd1 σ hσ hσa hσB ν hθ X hX hXc w hw ιY ιB Y Bs a hexp
  classical
  obtain ⟨hq, hdet, hbij⟩ := hHC L H hC σ hσ
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  obtain ⟨z, s, hzs⟩ := exists_symmetricHarishChandraMap_eq hC W D.B D.B_invariant hB
    σ.toLieHom.toLinearMap (twistInverse σ.toLieHom.toLinearMap hq hdet)
    (twistInverse_spec σ.toLieHom.toLinearMap hq hdet) hw
  rw [← hzs] at hexp
  refine (symbol_eq_of_injective σ.toLieHom.toLinearMap hbij.1 Y Bs a
    (arthurConstantLinear D hAD hC ν) (arthurConstant_one D hAD hC hd1 ν) _ s hexp).trans
    (congrArg _ ?_)
  have hed : ∀ r : RootIndex W, D.B (rootVec W r : L) (corootVec D.B D.B_invariant hB W r : L) = 1 :=
    fun r => by
      show D.B (W.b r) (D.B.dualBasis hB W.b r) = 1
      rw [hsymm, LinearMap.BilinForm.apply_dualBasis_left]
      simp
  have hadd : ∀ Y Z : UniversalEnvelopingAlgebra ℂ L,
      D.arthurConstant ν (Y + Z) = D.arthurConstant ν Y + D.arthurConstant ν Z :=
    fun Y Z => map_add (arthurConstantLinear D hAD hC ν) Y Z
  have hpair : ∀ r : RootIndex W, (1 / 2 : ℂ) *
      (D.arthurConstant ν
          (ιU (twistInverse σ.toLieHom.toLinearMap hq hdet (rootVec W r) : L) *
            ιU (twistInverse σ.toLieHom.toLinearMap hq hdet
              (corootVec D.B D.B_invariant hB W r) : L)) +
        D.arthurConstant ν
          (ιU (twistInverse σ.toLieHom.toLinearMap hq hdet
              (corootVec D.B D.B_invariant hB W r) : L) *
            ιU (twistInverse σ.toLieHom.toLinearMap hq hdet (rootVec W r) : L))) =
      if D.codim = 1 then -casimirTerm D σ.toLieHom.toLinearMap X ⇑(W.w r) else 0 := fun r => by
    rw [← hadd]
    exact arthurConstant_pair D hAD hC hsymm σ hσ.1 hσa hσB hq hdet ν hθ hX hXc r.2 (W.mem r)
      (dualBasis_mem_weightSpace D.B D.B_invariant hB W.b (fun i => ⇑(W.w i)) W.mem r) (hed r)
  simp only [casimirTensor, rootTensorEnveloping, map_add, map_sum, map_smul, map_mul,
    TensorAlgebra.lift_ι_apply, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LieHom.coe_toLinearMap, arthurConstantLinear_apply, smul_eq_mul]
  rw [arthurConstant_ι D hAD hC ν z.2, add_zero, casimirConstant_eq D _ X W,
    Finset.sum_congr rfl fun r _ => hpair r]
  split_ifs <;> simp [Finset.sum_neg_distrib]

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir

namespace Langlands.Stabilization.Local.Archimedean

universe v

/-- Mœglin–Waldspurger IX.1.7, Proposition: Arthur's symbol of every element of
`Ω + Sym(𝔷(𝔤))` is the constant `C^G_M(σ)`. -/
theorem arthurCasimir : ArthurCasimirStatement.{v} :=
  ArthurCasimir.arthurCasimir_of harishChandraMap_isomorphism arthurDecomposition

end Langlands.Stabilization.Local.Archimedean
