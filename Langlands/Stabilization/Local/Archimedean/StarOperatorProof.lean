import Langlands.Stabilization.Local.Archimedean.TwistedTorusDiscriminant
import Langlands.Stabilization.Local.Archimedean.StarOperatorExpansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Proof of the Lemma of MW IX.1.4: `∂_{S,⋆} = ∑_u p_u ∂_{B_u}`

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.4, printed
p. 987. In the coordinates `X = ∑ vᵢ eᵢ` of the twisted torus, each root `ρ` has
`(ρ)(σ_X) = (ρ)(σ₀) exp(ℓ_ρ(v))` with `ℓ_ρ` real-linear, and `D_⋆ = ∏_ρ (1 - (ρ)(σ_X))` over
one root of each orbit of the twist. The functions `w_ρ = (1 - (ρ)(σ_X))⁻¹` then satisfy
`∂_{eⱼ} w_ρ = ℓ_ρ(eⱼ) (w_ρ - w_ρ²)` and `½ (∂D_⋆/∂vⱼ) / D_⋆ = ½ ∑_ρ ℓ_ρ(eⱼ) (1 - w_ρ)`, so the
generic expansion of `∂_{S,⋆}` applies; finally `w_ρ = 1 - w_{-ρ}` expresses the `w_ρ` of the
negative roots through the positive ones. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra Filter Topology
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

universe v

section Exponential

variable {n : ℕ}

/-- The real-linear form `v ↦ ∑ᵢ vᵢ aᵢ` on `ℝⁿ`, with complex values. -/
def coordForm (a : Fin n → ℂ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  ∑ i, (EuclideanSpace.proj i).smulRight (a i)

theorem coordForm_apply (a : Fin n → ℂ) (v : EuclideanSpace ℝ (Fin n)) :
    coordForm a v = ∑ i, ((v i : ℝ) : ℂ) * a i := by
  simp [coordForm, Complex.real_smul]

theorem coordForm_single (a : Fin n → ℂ) (j : Fin n) :
    coordForm a (EuclideanSpace.single j 1) = a j := by
  rw [coordForm_apply]
  simp [apply_ite (fun r : ℝ => (r : ℂ)), ite_mul]

theorem contDiff_expAffine (c : ℂ) (a : Fin n → ℂ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => c * Complex.exp (coordForm a x) :=
  contDiff_const.mul (coordForm a).contDiff.cexp

theorem hasFDerivAt_expAffine (c : ℂ) (a : Fin n → ℂ) (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => c * Complex.exp (coordForm a x))
      ((c * Complex.exp (coordForm a v)) • coordForm a) v := by
  have h := (((coordForm a).hasFDerivAt (x := v)).cexp).const_mul c
  rwa [smul_smul] at h

/-- `∂_{eⱼ} (1 - c exp ℓ)⁻¹ = ℓ(eⱼ) (w - w²)` for `w = (1 - c exp ℓ)⁻¹`. -/
theorem torusPartial_inv_one_sub (c : ℂ) (a : Fin n → ℂ) (j : Fin n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : 1 - c * Complex.exp (coordForm a v) ≠ 0) :
    torusPartial j (fun x => (1 - c * Complex.exp (coordForm a x))⁻¹) v =
      a j * ((1 - c * Complex.exp (coordForm a v))⁻¹ -
        ((1 - c * Complex.exp (coordForm a v))⁻¹) ^ 2) := by
  have hf := (hasFDerivAt_expAffine c a v).const_sub 1
  have hg := (hasDerivAt_inv hv).comp_hasFDerivAt v hf
  have hfun : (fun x => (1 - c * Complex.exp (coordForm a x))⁻¹) =
      (fun y : ℂ => y⁻¹) ∘ fun x => 1 - c * Complex.exp (coordForm a x) := rfl
  simp only [torusPartial, euclideanPartial]
  rw [hfun, hg.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply,
    Pi.neg_apply, coordForm_single, smul_eq_mul]
  field_simp
  ring

/-- The logarithmic derivative of a product is the sum of the logarithmic derivatives. -/
theorem euclideanPartial_prod_div {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℂ) (f' : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)
    {v : EuclideanSpace ℝ (Fin n)} (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) v)
    (h0 : ∀ i ∈ s, f i v ≠ 0) (j : Fin n) :
    euclideanPartial j (fun x => ∏ i ∈ s, f i x) v / ∏ i ∈ s, f i v =
      ∑ i ∈ s, f' i (EuclideanSpace.single j 1) / f i v := by
  simp only [euclideanPartial]
  rw [(HasFDerivAt.finsetProd hf).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : ∏ k ∈ s.erase i, f k v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => h0 k (Finset.mem_of_mem_erase hk)
  rw [← Finset.prod_erase_mul s (fun k => f k v) hi]
  have hi0 := h0 i hi
  field_simp

end Exponential

section Roots

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- `-χ` is a root with `χ`: the `𝔰𝔩₂`-triple `(e, f, h)` of `χ` has `f ≠ 0` of weight `-χ`. -/
theorem neg_mem_cartanRoots (hC : IsSplitCartan H) {χ : H → ℂ} (hχ : χ ∈ cartanRoots H) :
    -χ ∈ cartanRoots H := by
  obtain ⟨hχ0, hχ⟩ := hχ
  obtain ⟨e, he, f, hf, h, hef, hval⟩ := hC.exists_sl2 χ hχ0 hχ
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [show χ 0 = 0 from (weightForm hχ).map_zero] at hval
    exact two_ne_zero hval.symm
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [lie_zero] at hef
    exact hh0 (Subtype.ext hef.symm)
  exact ⟨neg_ne_zero.mpr hχ0, weightSpace_ne_bot_of_mem hf hf0⟩

variable (H) in
open Classical in
/-- The polynomial in the variables `X_χ` of the positive roots that gives `(1 - r_ρ)⁻¹` when
`X_χ = (1 - r_χ)⁻¹` and `r_{-ρ} r_ρ = 1`: `X_ρ` for `ρ` positive and `1 - X_{-ρ}` for `-ρ`
positive. -/
def rootInverse (X₀ : H) (ρ : H → ℂ) : MvPolynomial (positiveRoots H X₀) ℂ :=
  if h : ρ ∈ cartanRoots H ∧ 0 < (ρ X₀).re then MvPolynomial.X ⟨ρ, h⟩
  else if h' : -ρ ∈ cartanRoots H ∧ 0 < ((-ρ) X₀).re then 1 - MvPolynomial.X ⟨-ρ, h'⟩
  else 0

/-- `(1 - r_{-ρ})⁻¹ = 1 - (1 - r_ρ)⁻¹` when `r_{-ρ} r_ρ = 1`, so `rootInverse` evaluates to
`(1 - r_ρ)⁻¹`. -/
theorem eval_rootInverse (hC : IsSplitCartan H) {X₀ : H} (hX₀ : IsRealRegular H X₀)
    {ρ : H → ℂ} (hρ : ρ ∈ cartanRoots H) (r : (H → ℂ) → ℂ) (hr : r (-ρ) * r ρ = 1)
    (hr1 : 1 - r ρ ≠ 0) :
    MvPolynomial.eval (fun χ : positiveRoots H X₀ => (1 - r χ.1)⁻¹) (rootInverse H X₀ ρ) =
      (1 - r ρ)⁻¹ := by
  unfold rootInverse
  split_ifs with h h'
  · simp
  · have hρ0 : r ρ ≠ 0 := right_ne_zero_of_mul_eq_one hr
    have hneg : r (-ρ) = (r ρ)⁻¹ := eq_inv_of_mul_eq_one_left hr
    have h1 : r ρ - 1 ≠ 0 := fun h1 => hr1 (by rw [← neg_sub, h1, neg_zero])
    simp only [map_sub, map_one, MvPolynomial.eval_X, hneg]
    rw [show (1 : ℂ) - (r ρ)⁻¹ = (r ρ - 1) / r ρ by field_simp, inv_div]
    field_simp
    ring
  · exfalso
    have hre := hX₀ ρ hρ.1 hρ.2
    have hneg := neg_mem_cartanRoots hC hρ
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · exact h' ⟨hneg, by simpa using hlt⟩
    · exact h ⟨hρ, hgt⟩

end Roots

section Star

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)
  {n : ℕ} (e : Module.Basis (Fin n) ℂ H)

/-- The coefficients `N_χ(eᵢ)` of the orbit sum `N_χ` of a root in the basis `e`. -/
def orbitCoeff (χ : H → ℂ) : Fin n → ℂ := fun i => orbitSum σ₀ hσ₀ χ (e i)

theorem orbitSum_torusPoint {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥)
    (v : EuclideanSpace ℝ (Fin n)) :
    orbitSum σ₀ hσ₀ χ (torusPoint e v) = coordForm (orbitCoeff σ₀ hσ₀ e χ) v := by
  rw [← coe_orbitForm σ₀ hσ₀ hχ, torusPoint, map_sum, coordForm_apply]
  simp only [map_smul, smul_eq_mul, orbitCoeff, coe_orbitForm]

include hτ hC in
/-- `(χ)(σ_X) = (χ)(σ₀) exp(∑ᵢ vᵢ N_χ(eᵢ))` for `X = ∑ vᵢ eᵢ`. -/
theorem twistRootValue_torusPoint {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥)
    (v : EuclideanSpace ℝ (Fin n)) :
    twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) χ =
      twistRootValue H σ₀.toLieHom.toLinearMap χ *
        Complex.exp (coordForm (orbitCoeff σ₀ hσ₀ e χ) v) := by
  rw [twistRootValue_torus σ₀ hσ₀ τ hτ hC _ hχ0 hχ, orbitSum_torusPoint σ₀ hσ₀ e hχ]

include hσ₀ hτ hC in
/-- MW IX.1.4, Lemma: `∂_{S,⋆} = ∑_u p_u ∂_{B_u}` on smooth functions on the regular set, with
`p_u` polynomials in the `(1 - (χ)(σ_X))⁻¹` of the positive roots `χ`. -/
theorem starOperator_eq_sum {X₀ : H} (hX₀ : IsRealRegular H X₀) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (S : SymmetricAlgebra ℂ H) :
    ∃ (s : Finset ιB) (p : ιB → MvPolynomial (positiveRoots H X₀) ℂ),
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ φ (torusRegular H σ₀ τ e) →
      ∀ v ∈ torusRegular H σ₀ τ e,
        starOperator e (torusDiscriminant σ₀ τ e) S φ v =
          ∑ u ∈ s, MvPolynomial.eval
              (fun χ : positiveRoots H X₀ =>
                (1 - twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) χ.1)⁻¹) (p u) *
            torusOperator e (B u) φ v := by
  classical
  obtain ⟨Rep, hRep, hDprod⟩ := exists_starDiscriminant_torus_eq_prod σ₀ hσ₀ τ hτ hC
  have hroot : ∀ ρ ∈ Rep, ρ ∈ cartanRoots H := fun ρ hρ =>
    (Set.Finite.mem_toFinset (cartanRoots_finite hC)).mp (hRep hρ)
  -- `c ρ v = (ρ)(σ₀) exp(ℓ_ρ v)` is the value `(ρ)(σ_X)`
  let c : (H → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ := fun ρ x =>
    twistRootValue H σ₀.toLieHom.toLinearMap ρ * Complex.exp (coordForm (orbitCoeff σ₀ hσ₀ e ρ) x)
  have hval : ∀ ρ ∈ Rep, ∀ v,
      twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) ρ = c ρ v := fun ρ hρ v =>
    twistRootValue_torusPoint σ₀ hσ₀ τ hτ hC e (hroot ρ hρ).1 (hroot ρ hρ).2 v
  have hDv : torusDiscriminant σ₀ τ e = fun v => ∏ ρ ∈ Rep, (1 - c ρ v) := by
    funext v
    rw [torusDiscriminant, hDprod]
    exact Finset.prod_congr rfl fun ρ hρ => by rw [hval ρ hρ v]
  have hUeq : torusRegular H σ₀ τ e = {v | ∏ ρ ∈ Rep, (1 - c ρ v) ≠ 0} := by
    ext v
    rw [torusRegular, Set.mem_ofPred_eq, isRegularTwist_torus_iff σ₀ hσ₀ τ hτ hC,
      show starDiscriminant H (torusTwist σ₀ τ (torusPoint e v)) = torusDiscriminant σ₀ τ e v
        from rfl, hDv, Set.mem_ofPred_eq]
  have hcd : ∀ ρ, ContDiff ℝ ∞ (c ρ) := fun ρ => contDiff_expAffine _ _
  have hopen : IsOpen (torusRegular H σ₀ τ e) := by
    rw [hUeq]
    exact isOpen_ne_fun (continuous_finsetProd _ fun ρ _ =>
      continuous_const.sub (hcd ρ).continuous) continuous_const
  have hne : ∀ v ∈ torusRegular H σ₀ τ e, ∀ ρ ∈ Rep, 1 - c ρ v ≠ 0 := by
    intro v hv
    rw [hUeq, Set.mem_ofPred_eq] at hv
    exact Finset.prod_ne_zero_iff.mp hv
  -- the functions `w_ρ = (1 - (ρ)(σ_X))⁻¹`
  let w : EuclideanSpace ℝ (Fin n) → Rep → ℂ := fun x ρ => (1 - c ρ x)⁻¹
  have hw : ∀ ρ : Rep, ContDiffOn ℝ ∞ (fun x => w x ρ) (torusRegular H σ₀ τ e) := fun ρ =>
    (contDiff_const.sub (hcd ρ)).contDiffOn.inv fun x hx => hne x hx ρ ρ.2
  let dw : Fin n → Rep → MvPolynomial Rep ℂ := fun j ρ =>
    MvPolynomial.C (orbitCoeff σ₀ hσ₀ e ρ j) * (MvPolynomial.X ρ - MvPolynomial.X ρ ^ 2)
  have hdw : ∀ j ρ, ∀ v ∈ torusRegular H σ₀ τ e,
      torusPartial j (fun x => w x ρ) v = MvPolynomial.eval (w v) (dw j ρ) := by
    intro j ρ v hv
    rw [torusPartial_inv_one_sub _ _ j (hne v hv ρ ρ.2)]
    simp [dw, w, c]
  let G : Fin n → MvPolynomial Rep ℂ := fun j =>
    MvPolynomial.C (1 / 2 : ℂ) *
      ∑ ρ : Rep, MvPolynomial.C (orbitCoeff σ₀ hσ₀ e ρ j) * (1 - MvPolynomial.X ρ)
  have hG : ∀ j, ∀ v ∈ torusRegular H σ₀ τ e,
      (1 / 2 : ℂ) * (euclideanPartial j (torusDiscriminant σ₀ τ e) v /
        torusDiscriminant σ₀ τ e v) = MvPolynomial.eval (w v) (G j) := by
    intro j v hv
    have key := euclideanPartial_prod_div Rep (fun ρ x => 1 - c ρ x)
      (fun ρ => -((twistRootValue H σ₀.toLieHom.toLinearMap ρ *
        Complex.exp (coordForm (orbitCoeff σ₀ hσ₀ e ρ) v)) • coordForm (orbitCoeff σ₀ hσ₀ e ρ)))
      (fun ρ _ => (hasFDerivAt_expAffine _ _ v).const_sub 1) (hne v hv) j
    beta_reduce at key
    rw [hDv]
    beta_reduce
    rw [key]
    simp only [G, w, map_mul, MvPolynomial.eval_C, map_sum, map_sub, map_one,
      MvPolynomial.eval_X]
    congr 1
    rw [← Finset.sum_coe_sort Rep]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have h1 := hne v hv ρ ρ.2
    simp only [neg_apply, smul_apply, coordForm_single, smul_eq_mul]
    simp only [c] at h1 ⊢
    field_simp
    ring
  obtain ⟨Sl, hSl⟩ := isFoldCombination_starOperator hopen hw dw hdw
    (torusDiscriminant σ₀ τ e) G hG e S
  obtain ⟨s, p, hp⟩ := exists_sum_basis_of_list e B Sl
  refine ⟨s, fun u => MvPolynomial.bind₁ (fun ρ : Rep => rootInverse H X₀ ρ.1) (p u),
    fun φ hφ v hv => ?_⟩
  refine (hSl φ hφ v hv).trans ?_
  rw [hp (w v) φ v]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_bind₁]
  refine congrArg (· * _) (congrArg (MvPolynomial.eval · (p u)) (funext fun ρ => ?_))
  have hρ := hroot ρ.1 ρ.2
  rw [eval_rootInverse hC hX₀ hρ _
    (twistRootValue_torus_neg_mul σ₀ hσ₀ τ hτ hC _ hρ.1 hρ.2)
    (by rw [hval ρ.1 ρ.2 v]; exact hne v hv ρ.1 ρ.2), hval ρ.1 ρ.2 v]

end Star

/-- Mœglin–Waldspurger IX.1.4, Lemma (`StarOperatorStatement`). -/
theorem starOperatorStatement : StarOperatorStatement.{v} := by
  intro L _ _ _ H hC σ₀ hσ₀ τ hτ n e X₀ hX₀ ιB B S
  exact starOperator_eq_sum σ₀ hσ₀ τ hτ hC e hX₀ B S

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
