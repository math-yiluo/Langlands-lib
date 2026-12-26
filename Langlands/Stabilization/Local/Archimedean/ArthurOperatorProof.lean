import Langlands.Stabilization.Local.Archimedean.ArthurOperatorRational
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Proof of the Proposition of MW IX.1.3: the coefficients of `δ^G_M(z)`

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.3, printed
p. 986, proved in IX.1.6, pp. 992–994. At a regular point `X` of the twisted torus the symbol of
`δ^G_M(γ, z)` is `∑_l s_l(X) B_l` over a finite set of `l` independent of `X`, and
`∂_{B_l,⋆} = ∑_u p_{l,u}(w) ∂_{B_u}` with polynomials `p_{l,u}` in the functions
`w_ρ = (1 - (ρ)(σ_X))⁻¹`; so `δ^G_M(γ, z) = ∑_u q_u ∂_{B_u}` with
`q_u = ∑_l s_l p_{l,u}(w)`. Both the `s_l` and the `w_ρ` are quotients of exponential polynomials
with `σ₀`-invariant frequencies in the root lattice by powers of `D_⋆`, and along `X + Yⱼ` the
`s_l` tend to `0` (MW IX.1.5 (ii) and `c^G_M(1) = 0`) while the `w_ρ` converge. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra TensorProduct Langlands.GMFamily Filter Topology
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Star

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)
  {n : ℕ} (e : Module.Basis (Fin n) ℂ H)

include hσ₀ hτ hC in
/-- `∂_{S,⋆} = ∑_u p_u(w) ∂_{B_u}` on smooth functions on the regular set, with `p_u` polynomials
in the `w_ρ = (1 - (ρ)(σ_X))⁻¹` of a set `Rep` of roots with `D_⋆ = ∏_{ρ ∈ Rep} (1 - (ρ)(σ_X))`. -/
theorem starOperator_eq_sum_rep {Rep : Finset (H → ℂ)} (hroot : ∀ ρ ∈ Rep, ρ ∈ cartanRoots H)
    (hDprod : ∀ X : H, starDiscriminant H (torusTwist σ₀ τ X) =
      ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ))
    {ιB : Type*} (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (S : SymmetricAlgebra ℂ H) :
    ∃ (s : Finset ιB) (p : ιB → MvPolynomial Rep ℂ),
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ φ (torusRegular H σ₀ τ e) →
      ∀ v ∈ torusRegular H σ₀ τ e,
        starOperator e (torusDiscriminant σ₀ τ e) S φ v =
          ∑ u ∈ s, MvPolynomial.eval
              (fun ρ : Rep => (1 - twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) ρ.1)⁻¹)
              (p u) * torusOperator e (B u) φ v := by
  classical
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
  refine ⟨s, p, fun φ hφ v hv => ?_⟩
  refine (hSl φ hφ v hv).trans ?_
  have hwv : w v = fun ρ : Rep =>
      (1 - twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) ρ.1)⁻¹ :=
    funext fun ρ => by simp only [w]; rw [hval ρ.1 ρ.2 v]
  rw [hp (w v) φ v, hwv]

omit [FiniteDimensional ℂ L] in
/-- `∂_{S,⋆}` at a point is linear in `S`. -/
theorem starOperator_sum_smul {ι : Type*} (D : EuclideanSpace ℝ (Fin n) → ℂ) (T : Finset ι)
    (c : ι → ℂ) (S : ι → SymmetricAlgebra ℂ H) (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (v : EuclideanSpace ℝ (Fin n)) :
    starOperator e D (∑ l ∈ T, c l • S l) φ v = ∑ l ∈ T, c l * starOperator e D (S l) φ v := by
  have h : ∀ S' : SymmetricAlgebra ℂ H, starOperator e D S' φ v =
      ((operatorPolynomialₗ (starPartial D) φ v).comp
        (SymmetricAlgebra.equivMvPolynomial e).toLinearMap) S' := fun _ => rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, h]

end Star

section Limits

theorem inv_one_sub_eq_div {c : ℂ} (hc : c ≠ 0) : (1 - c)⁻¹ = c⁻¹ / (c⁻¹ - 1) := by
  by_cases h1 : c = 1
  · subst h1
    simp
  · have h2 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h3 : c⁻¹ - 1 ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      apply h1
      rw [← inv_inv c, h, inv_one]
    rw [eq_div_iff h3, inv_mul_eq_iff_eq_mul₀ h2, sub_mul, one_mul, mul_inv_cancel₀ hc]

/-- `(1 - c₀ exp f_j)⁻¹` converges when `Re f_j → +∞` or `Re f_j → -∞`. -/
theorem exists_tendsto_inv_one_sub_mul_exp (c₀ : ℂ) {f : ℕ → ℂ}
    (hf : Tendsto (fun j => (f j).re) atTop atTop ∨ Tendsto (fun j => (f j).re) atTop atBot) :
    ∃ w : ℂ, Tendsto (fun j => (1 - c₀ * Complex.exp (f j))⁻¹) atTop (𝓝 w) := by
  rcases hf with hf | hf
  · by_cases hc : c₀ = 0
    · refine ⟨1, ?_⟩
      simp only [hc, zero_mul, sub_zero, inv_one]
      exact tendsto_const_nhds
    · have hexp : Tendsto (fun j => Complex.exp (-f j)) atTop (𝓝 0) :=
        Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.mpr (by
          simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hf))
      have hg : Tendsto (fun j => c₀⁻¹ * Complex.exp (-f j)) atTop (𝓝 0) := by
        simpa using hexp.const_mul c₀⁻¹
      have key : ∀ j, (1 - c₀ * Complex.exp (f j))⁻¹ =
          c₀⁻¹ * Complex.exp (-f j) / (c₀⁻¹ * Complex.exp (-f j) - 1) := fun j => by
        rw [inv_one_sub_eq_div (mul_ne_zero hc (Complex.exp_ne_zero _)), mul_inv,
          Complex.exp_neg]
      simp_rw [key]
      exact ⟨_, hg.div (hg.sub_const 1) (by norm_num)⟩
  · have hexp : Tendsto (fun j => Complex.exp (f j)) atTop (𝓝 0) :=
      Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.mpr hf)
    exact ⟨_, ((tendsto_const_nhds (x := (1 : ℂ))).sub (hexp.const_mul c₀)).inv₀ (by simp)⟩

end Limits

section Roots

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)

theorem orbitSum_add {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) (X Y : H) :
    orbitSum σ₀ hσ₀ χ (X + Y) = orbitSum σ₀ hσ₀ χ X + orbitSum σ₀ hσ₀ χ Y := by
  rw [← coe_orbitForm σ₀ hσ₀ hχ, map_add]

/-- At a `σ₀`-fixed point, `N_χ(Y) = n_χ χ(Y)`. -/
theorem orbitSum_of_fixed (χ : H → ℂ) {Y : H} (hY : σ₀ (Y : L) = Y) :
    orbitSum σ₀ hσ₀ χ Y = (twistOrbitLength H σ₀.toLieHom.toLinearMap χ : ℂ) * χ Y := by
  have hfix : (cartanTwist σ₀ hσ₀).symm Y = Y := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext hY.symm
  simp only [orbitSum, iterate_twistWeight_apply, Function.iterate_fixed hfix, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

variable (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)

omit [FiniteDimensional ℂ L] in
include hτ hC in
theorem twist_trans_torus (X Y : H) : (σ₀.trans (τ X)).trans (τ Y) = σ₀.trans (τ (X + Y)) := by
  ext x
  change τ Y (τ X (σ₀ x)) = τ (X + Y) (σ₀ x)
  rw [torus_mul τ hτ hC, add_comm]

include hσ₀ hτ hC in
/-- Along `X + Yⱼ`, `Yⱼ` fixed by `σ₀` and going to infinity in the positive chamber, every
`w_ρ = (1 - (ρ)(σ_{X+Yⱼ}))⁻¹` converges. -/
theorem exists_tendsto_inv_oneSub_twistRootValue {X₀ : H} (hX₀ : IsRealRegular H X₀) (X : H)
    (Yⱼ : ℕ → H) (hfix : ∀ j, σ₀ (Yⱼ j : L) = Yⱼ j)
    (hgrow : ∀ χ ∈ cartanRoots H, 0 < (χ X₀).re →
      Tendsto (fun j => (χ (Yⱼ j)).re) atTop atTop)
    {ρ : H → ℂ} (hρ : ρ ∈ cartanRoots H) :
    ∃ w : ℂ, Tendsto (fun j => (1 - twistRootValue H (torusTwist σ₀ τ (X + Yⱼ j)) ρ)⁻¹)
      atTop (𝓝 w) := by
  obtain ⟨hn, -, -⟩ := twistOrbitLength_spec σ₀ hσ₀ hC hρ.2
  set N := twistOrbitLength H σ₀.toLieHom.toLinearMap ρ with hN_def
  have hval : ∀ j, twistRootValue H (torusTwist σ₀ τ (X + Yⱼ j)) ρ =
      twistRootValue H σ₀.toLieHom.toLinearMap ρ *
        Complex.exp (orbitSum σ₀ hσ₀ ρ (X + Yⱼ j)) := fun j =>
    twistRootValue_torus σ₀ hσ₀ τ hτ hC _ hρ.1 hρ.2
  simp_rw [hval]
  apply exists_tendsto_inv_one_sub_mul_exp
  have hre : ∀ j, (orbitSum σ₀ hσ₀ ρ (X + Yⱼ j)).re =
      (orbitSum σ₀ hσ₀ ρ X).re + (N : ℝ) * (ρ (Yⱼ j)).re := by
    intro j
    rw [orbitSum_add σ₀ hσ₀ hρ.2, orbitSum_of_fixed σ₀ hσ₀ ρ (hfix j), ← hN_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero]
  simp_rw [hre]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  rcases lt_or_gt_of_ne (hX₀ ρ hρ.1 hρ.2) with hlt | hgt
  · right
    have hneg := hgrow (-ρ) (neg_mem_cartanRoots hC hρ) (by simpa using hlt)
    have hbot : Tendsto (fun j => (ρ (Yⱼ j)).re) atTop atBot := by
      simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hneg
    exact tendsto_const_nhds.add_atBot (hbot.const_mul_atBot hN)
  · left
    exact tendsto_const_nhds.add_atTop ((hgrow ρ hρ hgt).const_mul_atTop hN)

end Roots

section Arthur

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : RealLeviDatum L H E) (ν : D.A →ₗ[ℂ] ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ L

include hσ₀ hτ in
/-- Along `X + Yⱼ` the coordinates `s_l` of the symbol of a central `z` tend to `0`: by
MW IX.1.5 (ii) every coefficient of `Γ_σ⁻¹(z)` off the unit tends to `0`, and the unit has
`c^G_M(1) = 0`. -/
theorem tendsto_symbolCoeff (hd : 1 ≤ D.codim) {z : U} (hz : z ∈ Subalgebra.center ℂ U)
    {ιB : Type*} (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (l : ιB) {X₀ : H}
    (hX₀ : IsRealRegular H X₀) (X : H) (Yⱼ : ℕ → H) (hfix : ∀ j, σ₀ (Yⱼ j : L) = Yⱼ j)
    (hgrow : ∀ χ ∈ cartanRoots H, 0 < (χ X₀).re →
      Tendsto (fun j => (χ (Yⱼ j)).re) atTop atTop)
    (hreg : ∀ j, IsRegularTwist H (σ₀.trans (τ (X + Yⱼ j)))) :
    Tendsto (fun j => symbolCoeff D hC ν σ₀ τ z B l (X + Yⱼ j)) atTop (𝓝 0) := by
  classical
  set Y' := unitBasis (rootSubmodule H)
  set B' := Module.Basis.ofVectorSpace ℂ (SymmetricAlgebra ℂ H)
  obtain ⟨P, hP⟩ := exists_finset_support_hcPreimage hC z (Y'.tensorProduct B')
  have heq : ∀ j, (σ₀.trans (τ X)).trans (τ (Yⱼ j)) = σ₀.trans (τ (X + Yⱼ j)) := fun j =>
    twist_trans_torus σ₀ τ hτ hC X (Yⱼ j)
  have hlim := harishChandraCoefficients.2 L H hC (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X)
    X₀ hX₀ Yⱼ (fun j => by
      change τ X (σ₀ (Yⱼ j : L)) = Yⱼ j
      rw [hfix j]
      exact torus_apply_cartan τ hτ hC X (Yⱼ j).2)
    hgrow (fun j => τ (Yⱼ j)) (fun j => hτ (Yⱼ j)) (fun j => by rw [heq j]; exact hreg j) z
    (fun Z _ => Subalgebra.mem_center_iff.mp hz _) Y' B' (Sum.inl ())
    (isUnitNormalized_unitBasis _)
    (fun j => (Y'.tensorProduct B').repr (hcPreimage H (torusTwist σ₀ τ (X + Yⱼ j)) z))
    (fun j => by
      rw [heq j]
      exact isHarishChandraExpansion_repr_hcPreimage hC (hreg j) Y' B' z)
  have hsum : ∀ j, symbolCoeff D hC ν σ₀ τ z B l (X + Yⱼ j) =
      ∑ p ∈ P, (Y'.tensorProduct B').repr (hcPreimage H (torusTwist σ₀ τ (X + Yⱼ j)) z) p *
        B.repr (symbolMap D hC ν (Y' p.1 ⊗ₜ B' p.2)) l := fun j =>
    symbolCoeff_eq_sum D hC ν σ₀ τ z B Y' B' l _ (hP _ (hreg j))
  simp_rw [hsum]
  rw [show (0 : ℂ) = ∑ p ∈ P, 0 by simp]
  refine tendsto_finsetSum _ fun p _ => ?_
  rcases p with ⟨k, b⟩
  by_cases hk : k = Sum.inl ()
  · subst hk
    have h0 : B.repr (symbolMap D hC ν (Y' (Sum.inl ()) ⊗ₜ B' b)) l = 0 := by
      rw [symbolMap_tmul, (isUnitNormalized_unitBasis _).1, map_one,
        ArthurCasimir.arthurConstant_one D arthurDecomposition hC hd ν, zero_smul, map_zero,
        Finsupp.zero_apply]
    simp only [h0, mul_zero]
    exact tendsto_const_nhds
  · simpa using (hlim k hk b).mul_const (B.repr (symbolMap D hC ν (Y' k ⊗ₜ B' b)) l)

end Arthur

/-- Mœglin–Waldspurger IX.1.3, Proposition (`ArthurOperatorStatement`). -/
theorem arthurOperatorStatement : ArthurOperatorStatement.{v} := by
  intro L _ _ _ H hC E _ _ _ D hd ν _ σ₀ hσ₀ τ hτ n e z hz ιY ιB Y B a ha
  classical
  obtain ⟨Rep, hRep, hDprod⟩ := exists_starDiscriminant_torus_eq_prod σ₀ hσ₀ τ hτ hC
  have hroot : ∀ ρ ∈ Rep, ρ ∈ cartanRoots H := fun ρ hρ =>
    (Set.Finite.mem_toFinset (cartanRoots_finite hC)).mp (hRep hρ)
  obtain ⟨T, hT⟩ := exists_finset_symbolCoeff D hC ν σ₀ τ z B
  have hstar := fun l => starOperator_eq_sum_rep σ₀ hσ₀ τ hτ hC e hroot hDprod B (B l)
  choose s p hsp using hstar
  let w : H → Rep → ℂ := fun X ρ => (1 - twistRootValue H (torusTwist σ₀ τ X) ρ.1)⁻¹
  let p' : ιB → ιB → MvPolynomial Rep ℂ := fun l u => if u ∈ s l then p l u else 0
  let Q : ιB → H → ℂ := fun u X =>
    ∑ l ∈ T, symbolCoeff D hC ν σ₀ τ z B l X * MvPolynomial.eval (w X) (p' l u)
  have hQmem : ∀ u, Q u ∈ expFractions (twistDisc σ₀ τ) (invariantRootLattice σ₀ hσ₀)
      (twistDisc_mem σ₀ hσ₀ hC τ hτ) := by
    intro u
    have h : Q u = ∑ l ∈ T, symbolCoeff D hC ν σ₀ τ z B l *
        fun X => MvPolynomial.eval (w X) (p' l u) := by
      funext X
      simp only [Q, Finset.sum_apply, Pi.mul_apply]
    rw [h]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _
      (symbolCoeff_mem σ₀ hσ₀ hC τ hτ D ν hz B l)
      (eval_inv_oneSub_twistRootValue_mem σ₀ hσ₀ hC τ hτ hroot hDprod (p' l u))
  choose m P hP hQP using fun u => exists_sum_exp_of_mem_expFractions (hQmem u)
  refine ⟨T.biUnion s, fun u v => Q u (torusPoint e v), m, P, ?_, ?_, ?_, ?_⟩
  · intro φ hφ v hv
    have hreg : IsRegularTwist H (σ₀.trans (τ (torusPoint e v))) := hv
    have hS : D.arthurSymbol ν Y B (a v) =
        ∑ l ∈ T, symbolCoeff D hC ν σ₀ τ z B l (torusPoint e v) • B l := by
      rw [arthurSymbol_eq_hcPreimage D hC ν hreg Y B (ha v hv)]
      exact hT _ hreg
    change starOperator e (torusDiscriminant σ₀ τ e) (D.arthurSymbol ν Y B (a v)) φ v = _
    rw [hS, starOperator_sum_smul]
    calc ∑ l ∈ T, symbolCoeff D hC ν σ₀ τ z B l (torusPoint e v) *
          starOperator e (torusDiscriminant σ₀ τ e) (B l) φ v
        = ∑ l ∈ T, ∑ u ∈ T.biUnion s, symbolCoeff D hC ν σ₀ τ z B l (torusPoint e v) *
            MvPolynomial.eval (w (torusPoint e v)) (p' l u) * torusOperator e (B u) φ v := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [hsp l φ hφ v hv, Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem s hl)
            (f := fun u => symbolCoeff D hC ν σ₀ τ z B l (torusPoint e v) *
              MvPolynomial.eval (w (torusPoint e v)) (p' l u) * torusOperator e (B u) φ v)
            (fun u _ hu => by simp [p', hu])]
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [p', hu, ↓reduceIte, mul_assoc]
          rfl
      _ = ∑ u ∈ T.biUnion s, Q u (torusPoint e v) * torusOperator e (B u) φ v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Q, Finset.sum_mul]
  · intro u v hv
    exact hQP u _ ((isRegularTwist_torus_iff σ₀ hσ₀ τ hτ hC _).mp hv)
  · intro u μ hμ
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.mp (hP u μ hμ)
    exact ⟨h1, h2⟩
  · intro u X₀ hX₀ X Yⱼ hfix hgrow hreg
    have hwlim : ∀ ρ : Rep, ∃ c : ℂ, Tendsto (fun j => w (X + Yⱼ j) ρ) atTop (𝓝 c) := fun ρ =>
      exists_tendsto_inv_oneSub_twistRootValue σ₀ hσ₀ τ hτ hC hX₀ X Yⱼ hfix hgrow
        (hroot ρ.1 ρ.2)
    choose W hW using hwlim
    have hev : ∀ q : MvPolynomial Rep ℂ, Tendsto (fun j => MvPolynomial.eval (w (X + Yⱼ j)) q)
        atTop (𝓝 (MvPolynomial.eval W q)) := fun q =>
      ((MvPolynomial.continuous_eval q).tendsto W).comp (tendsto_pi_nhds.mpr hW)
    have hQ : Tendsto (fun j => Q u (X + Yⱼ j)) atTop (𝓝 0) := by
      have h := tendsto_finsetSum T fun l (_ : l ∈ T) =>
        (tendsto_symbolCoeff σ₀ hσ₀ τ hτ hC D ν hd hz B l hX₀ X Yⱼ hfix hgrow hreg).mul
          (hev (p' l u))
      simp only [zero_mul, Finset.sum_const_zero] at h
      exact h
    refine hQ.congr fun j => ?_
    exact hQP u _ ((isRegularTwist_torus_iff σ₀ hσ₀ τ hτ hC _).mp (hreg j))

/-- Mœglin–Waldspurger IX.1.3, Proposition, and IX.1.4, Lemma (`OperatorCoefficientsStatement`). -/
theorem operatorCoefficientsStatement : OperatorCoefficientsStatement.{v} :=
  ⟨starOperatorStatement, arthurOperatorStatement⟩

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
