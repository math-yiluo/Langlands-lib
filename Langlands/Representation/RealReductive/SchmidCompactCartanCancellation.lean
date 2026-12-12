import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Langlands.Representation.RealReductive.ConnectedCompactCartan

/-! # Cancellation of the compact-Cartan terms in Schmid's identity -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

/-- Two functions sum to zero at every regular point of the given compact Cartan in `⁰G`. -/
def HasVanishingCompactCartanSum (Θ₁ Θ₂ : R.zeroGroup → ℂ) : Prop :=
  ∀ (g : R.zeroGroup), (g : G) ∈ R.compactCartanSubgroup 𝔱 → R.IsRegular (g : G) →
    Θ₁ g + Θ₂ g = 0

private theorem compactCartan_exp_surjective [ConnectedSpace G] (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.compactCartanSubgroup 𝔱) : ∃ X : 𝔱, (b : G) = R.exp (X : R.lieAlgebra) := by
  let e := R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)
  let hconn : ConnectedSpace R.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  let b₀ := R.connectedCompactCartanEquiv h𝔱 b
  obtain ⟨Y, hY⟩ := ellipticCartanSubgroupExp R hconn 𝔱 h𝔱.isEllipticCartan
    (b₀ : R.zeroGroup) b₀.property
  refine ⟨R.cartanZeroToCartan 𝔱 Y, ?_⟩
  rw [← R.coe_cartanZeroExp, hY]
  rfl

private theorem compactCartan_root_eigenvalue_eq_exp {α : 𝔱 →ₗ[ℝ] ℂ}
    (hα : R.IsRoot 𝔱 α) (X : 𝔱) (c : ℂ)
    (hc : ∀ Y ∈ R.rootSpace 𝔱 α, R.complexAdjoint (R.exp (X : R.lieAlgebra)) Y = c • Y) :
    c = Complex.exp (α X) := by
  obtain ⟨Y, hY, hY₀⟩ := (R.rootSpace 𝔱 α).ne_bot_iff.mp hα.2
  exact smul_left_injective ℂ hY₀ ((hc Y hY).symm.trans
    (R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hY X))

private theorem compactCartan_root_exp_ne_one (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (b : R.compactCartanSubgroup 𝔱)
    (hb : R.IsRegular (b : G)) (X : 𝔱) (hX : (b : G) = R.exp (X : R.lieAlgebra)) :
    Complex.exp (α X) ≠ 1 := by
  intro he
  obtain ⟨Y, hY, hY₀⟩ := (R.rootSpace 𝔱 α).ne_bot_iff.mp hα.2
  apply complexAdjoint_ne_self_of_regular_compactCartan h𝔱.1 b hb hα.1 hY hY₀
  rw [hX, R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hY X, he, one_smul]

set_option maxHeartbeats 600000 in
open Classical in
/-- The compact-Cartan formulae of the same parameter cancel when the two positive systems
are related by reversing one root. -/
theorem hasVanishingCompactCartanSum_of_single_root_flip [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) (S : Finset (𝔱 →ₗ[ℝ] ℂ)) (α : 𝔱 →ₗ[ℝ] ℂ)
    (hα : α ∉ S) (hnegα : -α ∉ S)
    (hpos₁ : R.IsPositiveSystem 𝔱 (↑(insert α S) : Set (𝔱 →ₗ[ℝ] ℂ)))
    (hpos₂ : R.IsPositiveSystem 𝔱 (↑(insert (-α) S) : Set (𝔱 →ₗ[ℝ] ℂ)))
    (lam : 𝔱 →ₗ[ℝ] ℂ) {Θ₁ Θ₂ : R.zeroGroup → ℂ}
    (h₁ : R.IsCompactCartanCharacterFormula 𝔱 lam (↑(insert α S) : Set (𝔱 →ₗ[ℝ] ℂ)) Θ₁)
    (h₂ : R.IsCompactCartanCharacterFormula 𝔱 lam (↑(insert (-α) S) : Set (𝔱 →ₗ[ℝ] ℂ)) Θ₂) :
    R.HasVanishingCompactCartanSum 𝔱 Θ₁ Θ₂ := by
  obtain ⟨ξ₁, d₁, ζ₁, -, hdiff₁, hroot₁, hformula₁⟩ := h₁
  obtain ⟨ξ₂, d₂, ζ₂, -, hdiff₂, hroot₂, hformula₂⟩ := h₂
  intro g hg hreg
  let b : R.compactCartanSubgroup 𝔱 := ⟨g, hg⟩
  obtain ⟨X, hX⟩ := compactCartan_exp_surjective R 𝔱 h𝔱 b
  have hrho : rho (↑(insert (-α) S) : Set (𝔱 →ₗ[ℝ] ℂ)) =
      rho (↑(insert α S) : Set (𝔱 →ₗ[ℝ] ℂ)) - α := by
    unfold rho
    rw [finsum_mem_coe_finset (fun β => β) (insert (-α) S),
      finsum_mem_coe_finset (fun β => β) (insert α S),
      Finset.sum_insert hnegα, Finset.sum_insert hα]
    ext Y
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.sub_apply]
    ring
  let p := Complex.exp (α X)
  have hp : p ≠ 0 := Complex.exp_ne_zero _
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  let preserve (n : N) : ∀ Y ∈ 𝔱, R.adjoint (n : G) Y ∈ 𝔱 :=
    (compactCartanCharacterData R 𝔱 h𝔱).2.1 (n : G) n.property
  have hnum (w : R.compactWeylGroup 𝔱) :
      d₂ w * (ξ₂ w b : ℂ) = p * (d₁ w * (ξ₁ w b : ℂ)) := by
    refine QuotientGroup.induction_on w fun (n : N) => ?_
    have hn' : ∀ Y ∈ 𝔱, R.adjoint (n : G)⁻¹ Y ∈ 𝔱 := preserve n⁻¹
    rw [(hdiff₂ n (preserve n) hn').2, ← (hdiff₁ n (preserve n) hn').2,
      (hdiff₁ n (preserve n) hn').1 X b hX,
      (hdiff₂ n (preserve n) hn').1 X b hX, hrho]
    simp only [LinearMap.sub_apply]
    have he (z t : ℂ) : Complex.exp (z - (t - α X)) = p * Complex.exp (z - t) := by
      rw [show z - (t - α X) = α X + (z - t) by ring, Complex.exp_add]
    rw [he]
    ring
  have hnegativeRoot {P : Finset (𝔱 →ₗ[ℝ] ℂ)}
      (hP : R.IsPositiveSystem 𝔱 (P : Set (𝔱 →ₗ[ℝ] ℂ)))
      {β : 𝔱 →ₗ[ℝ] ℂ} (hβ : β ∈ P) : R.IsRoot 𝔱 (-β) :=
    (compactCartanRootNegation R 𝔱 h𝔱 β (IsPositiveSystem.isRoot R 𝔱 hP hβ)).2
  have hfactor₁ (β : 𝔱 →ₗ[ℝ] ℂ) (hβ : β ∈ insert α S) :
      (ζ₁ β b : ℂ) = Complex.exp ((-β) X) := by
    refine compactCartan_root_eigenvalue_eq_exp R 𝔱 (hnegativeRoot hpos₁ hβ) X _ ?_
    simpa only [← hX] using hroot₁ β hβ b
  have hfactor₂ (β : 𝔱 →ₗ[ℝ] ℂ) (hβ : β ∈ insert (-α) S) :
      (ζ₂ β b : ℂ) = Complex.exp ((-β) X) := by
    refine compactCartan_root_eigenvalue_eq_exp R 𝔱 (hnegativeRoot hpos₂ hβ) X _ ?_
    simpa only [← hX] using hroot₂ β hβ b
  let D := ∏ β ∈ S, (1 - Complex.exp ((-β) X))
  have hD : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun β hβ => sub_ne_zero.mpr ?_
    exact (compactCartan_root_exp_ne_one R 𝔱 h𝔱
      (hnegativeRoot hpos₁ (Finset.mem_insert_of_mem hβ)) b hreg X hX).symm
  let D₁ := (1 - p⁻¹) * D
  have hD₁ : D₁ ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr ?_) hD
    have hne := compactCartan_root_exp_ne_one R 𝔱 h𝔱
      (hnegativeRoot hpos₁ (Finset.mem_insert_self α S)) b hreg X hX
    simpa only [LinearMap.neg_apply, Complex.exp_neg] using hne.symm
  let q := (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)
  let : Finite (R.compactWeylGroup 𝔱) := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  let : Fintype (R.compactWeylGroup 𝔱) := Fintype.ofFinite _
  have hsum₁ : Θ₁ g * D₁ = q * ∑ w : R.compactWeylGroup 𝔱, d₁ w * (ξ₁ w b : ℂ) := by
    have h := hformula₁ g hg hreg
    rw [finprod_mem_coe_finset, finsum_eq_sum_of_fintype] at h
    rw [Finset.prod_congr rfl fun β hβ => congrArg (1 - ·) (hfactor₁ β hβ),
      Finset.prod_insert hα, LinearMap.neg_apply, Complex.exp_neg] at h
    exact h
  have hsum₂ : Θ₂ g * ((1 - p) * D) =
      q * ∑ w : R.compactWeylGroup 𝔱, d₂ w * (ξ₂ w b : ℂ) := by
    have h := hformula₂ g hg hreg
    rw [finprod_mem_coe_finset, finsum_eq_sum_of_fintype] at h
    rw [Finset.prod_congr rfl fun β hβ => congrArg (1 - ·) (hfactor₂ β hβ),
      Finset.prod_insert hnegα, neg_neg] at h
    exact h
  have hD₂ : (1 - p) * D = -p * D₁ := by
    dsimp only [D₁]
    rw [← mul_assoc, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hp]
    ring
  rw [hD₂, Finset.sum_congr rfl (fun w _ => hnum w), ← Finset.mul_sum,
    mul_left_comm q p, ← hsum₁] at hsum₂
  have hz : (Θ₁ g + Θ₂ g) * (p * D₁) = 0 := by
    calc
      _ = p * (Θ₁ g * D₁) - Θ₂ g * (-p * D₁) := by ring
      _ = 0 := sub_eq_zero.mpr hsum₂.symm
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hp hD₁)

end Langlands.RealReductive.RealReductiveGroup
