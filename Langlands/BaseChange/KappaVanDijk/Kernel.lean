import Langlands.BaseChange.TwistedVanDijk.Diagonal
import Langlands.BaseChange.TwistedVanDijk.LevelExistence
import Langlands.BaseChange.CyclicInductionInducedIntertwiner

/-! # The kernel of `i(π)(φ) ∘ A` for a `κ`-intertwiner

For a nonarchimedean local field `F`, a continuous character `κ` of `Fˣ`, a block shape `B` of
`n`, admissible block representations `π i` with nonzero operators `A i` satisfying
`π_i(g) A_i = κ(det g) A_i π_i(g)` for every `g` (`IsKappaIntertwiner`), and a test function
`φ` on `G = GL_n(F)`, this module computes the operator `i(π)(φ) ∘ A`,
`A = inducedKappaIntertwiner`, on the vectors fixed by a level of `φ` contained in the kernel of
`κ ∘ det`:

`(i(π)(φ) A ξ)(g) = ∑_x c κ(det k_x) ρ(k(g, k_x)) A_M ξ(k_x)`,

a finite sum over the cosets `x = k_x K'` of the level in `K = GL_n(𝒪_F)`, with `c` the mass of
the level, `ρ = π₁ ⊗ ⋯ ⊗ π_r`, `A_M = A₁ ⊗ ⋯ ⊗ A_r` and the kernel
`k(g, y)(m) = δ_P(m)^{1/2} ∫_U φ(g⁻¹ m u y) du`. It also proves that the weighted diagonal sum
`∑_x c κ(det k_x) k(k_x, k_x)` is `δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u k) κ(det k) dk du`. The
kernel functions, levels and measure facts are those of the twisted van Dijk formula
(`Langlands.BaseChange.TwistedVanDijk`), used with the identity automorphism of `F`. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange.KappaVanDijk

open MeasureTheory Measure GeneralLinear HarmonicAnalysis TwistedVanDijk
open scoped ENNReal NNReal

universe u uV

section Level

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse of the entrywise action of the identity automorphism is the identity. -/
theorem entrywiseAut_one_symm_apply (g : GeneralLinear n F) :
    entrywiseAut (1 : F ≃ₐ[F] F).symm n g = g := by
  ext i j
  rfl

/-- Every test function on `GL_n(F)` has a level (for the identity automorphism of `F`) on which
`κ ∘ det` is trivial. -/
theorem exists_kappaLevel (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (φ : SchwartzBruhat (GeneralLinear n F)) :
    ∃ L : Level (1 : F ≃ₐ[F] F) ⇑φ,
      ∀ k ∈ L.K', ((κ (determinant k) : Circle) : ℂ) = 1 := by
  obtain ⟨L⟩ := exists_level (1 : F ≃ₐ[F] F) φ
  refine ⟨⟨L.K' ⊓ kappaDeterminantKernel κ hκ n, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    exact L.le (OpenSubgroup.mem_inf.mp hk).1
  · intro k hk
    rwa [entrywiseAut_one_apply]
  · intro k hk
    rwa [entrywiseAut_one_symm_apply]
  · intro k hk x
    exact L.left k (OpenSubgroup.mem_inf.mp hk).1 x
  · intro x k hk
    exact L.right x k (OpenSubgroup.mem_inf.mp hk).1
  · intro k hk
    have h2 : kappaDeterminantCharacter κ n k = 1 := (OpenSubgroup.mem_inf.mp hk).2
    rw [← coe_kappaDeterminantCharacter, h2, Units.val_one]

end Level

section Kernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  parabolic_secondCountable parabolic_locallyCompact integralGL_compactSpace
  integralGL_secondCountable

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure] (κ : Fˣ →* Circle)

omit [BorelSpace (GeneralLinear n F)] [μU.IsHaarMeasure] in
/-- The kernel value for the identity automorphism: `δ_P(m)^{1/2} ∫_U φ(g⁻¹ m u y) du`. -/
theorem kernelValue_one (φ : GeneralLinear n F → ℂ) (g y : GeneralLinear n F) (m : B.Levi F) :
    kernelValue (1 : F ≃ₐ[F] F) B μU φ g y m =
      ((LocalFieldData.ofInstances F).leviHalfModulus B m : ℂ) *
        ∫ u, φ (g⁻¹ * (B.leviEmbedding F m * (u : GeneralLinear n F) * y)) ∂μU := by
  simp only [kernelValue, entrywiseAut_one_apply]

/-- The `κ`-weighted kernel `m ↦ κ(det y) δ_P(m)^{1/2} ∫_U φ(g⁻¹ m u y) du`, a test function on
the Levi. -/
def kappaKernelTest {φ : SchwartzBruhat (GeneralLinear n F)} (L : Level (1 : F ≃ₐ[F] F) ⇑φ)
    (g y : GeneralLinear n F) : SchwartzBruhat (B.Levi F) :=
  ((κ (determinant y) : Circle) : ℂ) • kernelTest (1 : F ≃ₐ[F] F) B μU L g y

theorem kappaKernelTest_apply {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (g y : GeneralLinear n F) (m : B.Levi F) :
    kappaKernelTest B μU κ L g y m =
      ((κ (determinant y) : Circle) : ℂ) * kernelValue (1 : F ≃ₐ[F] F) B μU φ g y m := rfl

/-- Covariance of the kernel in `g` under the parabolic. -/
theorem kappaKernelTest_mul {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (p : B.parabolic F) (g y : GeneralLinear n F) :
    kappaKernelTest B μU κ L (p * g) y =
      ((LocalFieldData.ofInstances F).leviHalfModulus B (B.leviProjection F p) : ℂ) •
        Hecke.TestFunction.leftTranslate (B.leviProjection F p) (kappaKernelTest B μU κ L g y) := by
  apply Subtype.ext
  funext m
  have h := kernelValue_entrywiseAut_mul (1 : F ≃ₐ[F] F) B μU (⇑φ) p g y m
  rw [entrywiseAut_one_apply] at h
  change ((κ (determinant y) : Circle) : ℂ) *
      kernelValue (1 : F ≃ₐ[F] F) B μU φ ((p : GeneralLinear n F) * g) y m =
    ((LocalFieldData.ofInstances F).leviHalfModulus B (B.leviProjection F p) : ℂ) *
      (((κ (determinant y) : Circle) : ℂ) *
        kernelValue (1 : F ≃ₐ[F] F) B μU φ g y ((B.leviProjection F p)⁻¹ * m))
  rw [h]
  ring

/-- Left invariance of `φ` under the level makes the kernel right invariant in `g`. -/
theorem kappaKernelTest_mul_right_left {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (g y : GeneralLinear n F) {k : GeneralLinear n F}
    (hk : k ∈ L.K') :
    kappaKernelTest B μU κ L (g * k) y = kappaKernelTest B μU κ L g y := by
  simp only [kappaKernelTest, kernelTest_mul_right_left (1 : F ≃ₐ[F] F) B μU L g y hk]

/-- Right invariance of `φ` under the level, and triviality of `κ ∘ det` on it, make the kernel
right invariant in `y`. -/
theorem kappaKernelTest_mul_right_right {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (hL : ∀ k ∈ L.K', ((κ (determinant k) : Circle) : ℂ) = 1)
    (g y : GeneralLinear n F) {k : GeneralLinear n F} (hk : k ∈ L.K') :
    kappaKernelTest B μU κ L g (y * k) = kappaKernelTest B μU κ L g y := by
  simp only [kappaKernelTest, kernelTest_mul_right_right (1 : F ≃ₐ[F] F) B μU L g y hk, map_mul,
    Circle.coe_mul, hL k hk, mul_one]

variable [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
  (μM : Measure (B.Levi F)) [μM.IsHaarMeasure]
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i)}
  (hπ : ∀ i, IsAdmissible (π i)) (A : ∀ i, Module.End ℂ (V i))

/-- The kernel operator `ρ(κ(det y) k(g, y)) ∘ A_M` on the Levi tensor space, with
`ρ = π₁ ⊗ ⋯ ⊗ π_r` and `A_M = A₁ ⊗ ⋯ ⊗ A_r`. -/
def kappaKernelOperator {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (g y : GeneralLinear n F) :
    Module.End ℂ (PiTensorProduct ℂ V) :=
  Hecke.integratedAction μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ).1
      (kappaKernelTest B μU κ L g y) ∘ₗ leviTensorOperator B A

/-- Covariance of the kernel operator in `g` under the parabolic. -/
theorem kappaKernelOperator_mul {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (p : B.parabolic F) (g y : GeneralLinear n F) :
    kappaKernelOperator B μU κ μM hπ A L (p * g) y =
      ((LocalFieldData.ofInstances F).leviHalfModulus B (B.leviProjection F p) : ℂ) •
        (B.blockTensor π (B.leviProjection F p) ∘ₗ kappaKernelOperator B μU κ μM hπ A L g y) := by
  apply LinearMap.ext
  intro v
  simp only [kappaKernelOperator, LinearMap.comp_apply, LinearMap.smul_apply,
    kappaKernelTest_mul, map_smul, Hecke.integratedAction_leftTranslate]

variable (μK : Measure (integralGL F n))

/-- The function `g ↦ ∑_x c ρ(κ(det k_x) k(g, k_x)) A_M f(x)`, with `c` the mass of the
level. -/
def kappaCompactSum {φ : SchwartzBruhat (GeneralLinear n F)} (L : Level (1 : F ≃ₐ[F] F) ⇑φ)
    (f : L.Cosets → PiTensorProduct ℂ V) (g : GeneralLinear n F) : PiTensorProduct ℂ V :=
  ∑ x : L.Cosets, (μK.real (L.inner : Set (integralGL F n)) : ℂ) •
    kappaKernelOperator B μU κ μM hπ A L g (L.rep x) (f x)

theorem kappaCompactSum_mul_left {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (f : L.Cosets → PiTensorProduct ℂ V) (p : B.parabolic F)
    (g : GeneralLinear n F) :
    kappaCompactSum B μU κ μM hπ A μK L f (p * g) =
      twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
        ((B.blockTensor π).comp (B.leviProjection F)) p
          (kappaCompactSum B μU κ μM hπ A μK L f g) := by
  simp only [kappaCompactSum, kappaKernelOperator_mul, LinearMap.smul_apply,
    LinearMap.comp_apply, _root_.map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x _
  rfl

theorem kappaCompactSum_mul_right {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (f : L.Cosets → PiTensorProduct ℂ V)
    (g : GeneralLinear n F) {k : GeneralLinear n F} (hk : k ∈ L.K') :
    kappaCompactSum B μU κ μM hπ A μK L f (g * k) = kappaCompactSum B μU κ μM hπ A μK L f g := by
  have h := fun y => kappaKernelTest_mul_right_left B μU κ L g y hk
  simp only [kappaCompactSum, kappaKernelOperator, h]

/-- The linear map from functions on the cosets of the level to the normalized product
induction given by `kappaCompactSum`. -/
def kappaCompactOperator {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) :
    (L.Cosets → PiTensorProduct ℂ V) →ₗ[ℂ]
      Induction.SmoothFunctions (B.parabolic F)
        (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
          ((B.blockTensor π).comp (B.leviProjection F))) where
  toFun f := Induction.smoothFunctionOf (B.parabolic F) _
    (kappaCompactSum B μU κ μM hπ A μK L f)
    (fun p x => kappaCompactSum_mul_left B μU κ μM hπ A μK L f p x) L.K'
    (fun k x => kappaCompactSum_mul_right B μU κ μM hπ A μK L f x k.property)
  map_add' f f' := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change kappaCompactSum B μU κ μM hπ A μK L (f + f') g =
      kappaCompactSum B μU κ μM hπ A μK L f g + kappaCompactSum B μU κ μM hπ A μK L f' g
    simp only [kappaCompactSum, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change kappaCompactSum B μU κ μM hπ A μK L (a • f) g =
      a • kappaCompactSum B μU κ μM hπ A μK L f g
    simp only [kappaCompactSum, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm a]

/-- The values of `kappaCompactOperator` are fixed by the level. -/
theorem kappaCompactOperator_mem_fixedVectors {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (f : L.Cosets → PiTensorProduct ℂ V) :
    kappaCompactOperator B μU κ μM hπ A μK L f ∈
      fixedVectors ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (L.K' : Subgroup (GeneralLinear n F)) := by
  intro k
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact kappaCompactSum_mul_right B μU κ μM hπ A μK L f g k.property

end Kernel

section Formula

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i)}
  (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
  (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  parabolic_secondCountable parabolic_locallyCompact integralGL_compactSpace
  integralGL_secondCountable

include hκ in
/-- `g ↦ κ(det g)` is continuous on `GL_n(F)`. -/
theorem continuous_kappaDet :
    Continuous (fun g : GeneralLinear n F => ((κ (determinant g) : Circle) : ℂ)) :=
  continuous_subtype_val.comp (hκ.comp Matrix.GeneralLinearGroup.continuous_det)

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
  (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
  (μM : Measure (B.Levi F)) [μM.IsHaarMeasure]
  (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure]
  (μK : Measure (integralGL F n)) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]

/-- The kernel formula: for `ξ` fixed by a level `K'` of `φ` on which `κ ∘ det` is trivial,
`(i(π)(φ) A ξ)(g) = ∑_x c ρ(κ(det k_x) k(g, k_x)) A_M ξ(k_x)`. -/
theorem eval_integratedAction_inducedKappaIntertwiner
    (hG : μG (integralGL F n) = 1)
    (hM : μM {x | ∀ i, x i ∈ integralGL F (B.size i)} = 1)
    (hU : μU {y | (y : GeneralLinear n F) ∈ integralGL F n} = 1)
    {φ : SchwartzBruhat (GeneralLinear n F)} (L : Level (1 : F ≃ₐ[F] F) ⇑φ)
    (hL : ∀ k ∈ L.K', ((κ (determinant k) : Circle) : ℂ) = 1)
    (ξ : Induction.SmoothFunctions (B.parabolic F)
        (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
          ((B.blockTensor π).comp (B.leviProjection F))))
    (hξ : ξ ∈ fixedVectors ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
      (L.K' : Subgroup (GeneralLinear n F)))
    (g : GeneralLinear n F) :
    Induction.eval _ _ (Hecke.integratedAction μG
        ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ).1 φ
        (inducedKappaIntertwiner B κ hκ π A hA ξ)) g =
      kappaCompactSum B μU κ μM hπ A μK L (fun x => Induction.eval _ _ ξ (L.rep x)) g := by
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro Λ
  let ℓ : PiTensorProduct ℂ V →ₗ[ℂ] ℂ := Λ ∘ₗ leviTensorOperator B A
  let ev : GeneralLinear n F → PiTensorProduct ℂ V := Induction.eval (B.parabolic F)
    (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
      ((B.blockTensor π).comp (B.leviProjection F))) ξ
  let χ : GeneralLinear n F → ℂ := fun h => ((κ (determinant h) : Circle) : ℂ)
  change Λ (evalLinear B g _) = Λ (kappaCompactSum B μU κ μM hπ A μK L _ g)
  -- Step 1: the integrated action against the functional `Λ ∘ eval_g`.
  have h1 : Λ (evalLinear B g (Hecke.integratedAction μG
        ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ).1 φ
        (inducedKappaIntertwiner B κ hκ π A hA ξ))) =
      ∫ h, φ h * Λ (χ (g * h) • leviTensorOperator B A (ev (g * h))) ∂μG :=
    Hecke.integratedAction_dual μG _ _ φ _ (Λ ∘ₗ evalLinear B g)
  -- Step 2: the change of variables `h ↦ g h`.
  let H : GeneralLinear n F → ℂ := fun h => φ (g⁻¹ * h) * (χ h * ℓ (ev h))
  have hχc : Continuous χ := continuous_kappaDet κ hκ
  have hHc : Continuous H :=
    (φ.continuous.comp (continuous_const.mul continuous_id)).mul
      (hχc.mul ((isLocallyConstant_eval B ξ).comp ℓ).continuous)
  have h2 : (∫ h, φ h * Λ (χ (g * h) • leviTensorOperator B A (ev (g * h))) ∂μG) =
      ∫ h, H h ∂μG := by
    rw [← integral_mul_left_eq_self H g]
    congr 1
    funext h
    simp only [H, ℓ, inv_mul_cancel_left, map_smul, smul_eq_mul, LinearMap.comp_apply]
  -- Step 3: the Iwasawa decomposition `dg = dm du dk`.
  let F₃ : (B.Levi F × B.unipotentSubgroup F) × integralGL F n → GeneralLinear n F :=
    fun x => B.leviEmbedding F x.1.1 * (x.1.2 : GeneralLinear n F) * (x.2 : GeneralLinear n F)
  have hF₃c : Continuous F₃ :=
    (((B.leviEmbeddingContinuous F).continuous.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)
  have h3 : ∫ h, H h ∂μG = ∫ x, H (F₃ x) ∂((μM.prod μU).prod μK) := by
    conv_lhs => rw [iwasawa_measure_eq B μG μM μU μK hG hM hU]
    exact integral_map hF₃c.measurable.aemeasurable hHc.aestronglyMeasurable
  -- Compact support of the integrand.
  obtain ⟨S, hS, hSx⟩ := exists_isCompact_iwasawa_preimage B
    ((Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr φ.hasCompactSupport)
  have hzero : ∀ x : (B.Levi F × B.unipotentSubgroup F) × integralGL F n,
      x.1 ∉ S → H (F₃ x) = 0 := by
    intro x hx
    have hnot : g⁻¹ * F₃ x ∉ tsupport φ := fun h => hx (hSx x.1 x.2 h)
    simp only [H, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hint : Integrable (fun x => H (F₃ x)) ((μM.prod μU).prod μK) :=
    (hHc.comp hF₃c).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hS.prod isCompact_univ) fun x hx =>
        hzero x fun h => hx ⟨h, Set.mem_univ _⟩)
  -- Step 4: the covariance of `ξ`, `det u = 1` and the intertwining relation of `A_M`.
  have hcov : ∀ x : (B.Levi F × B.unipotentSubgroup F) × integralGL F n,
      H (F₃ x) = φ (g⁻¹ * (B.leviEmbedding F x.1.1 * (x.1.2 : GeneralLinear n F) *
          (x.2 : GeneralLinear n F))) *
        (χ x.2 * (((LocalFieldData.ofInstances F).leviHalfModulus B x.1.1 : ℂ) *
          Λ (B.blockTensor π x.1.1 (leviTensorOperator B A (ev x.2))))) := by
    intro x
    have h := (LocalFieldData.ofInstances F).normalizedProductInduced_covariant B π ξ
      (parabolicProduct B x.1) x.2
    rw [leviProjection_parabolicProduct] at h
    have hp := Langlands.Classification.CuspidalProductContragredient.determinant_parabolic B
      (parabolicProduct B x.1)
    rw [leviProjection_parabolicProduct] at hp
    have hχ : χ (F₃ x) =
        (∏ i, ((Circle.toUnits (κ (determinant (x.1.1 i))) : ℂˣ) : ℂ)) * χ x.2 := by
      change ((κ (determinant ((parabolicProduct B x.1 : GeneralLinear n F) *
        (x.2 : GeneralLinear n F))) : Circle) : ℂ) = _
      rw [map_mul, map_mul, Circle.coe_mul, hp]
      congr 1
      rw [← Units.coe_prod, ← map_prod Circle.toUnits, ← map_prod κ]
      rfl
    have hev : ev (F₃ x) = ((LocalFieldData.ofInstances F).leviHalfModulus B x.1.1 : ℂ) •
        B.blockTensor π x.1.1 (ev x.2) := by
      rw [LocalFieldData.leviHalfModulus_apply]
      exact h
    have hA' := blockTensor_leviTensorOperator B κ π A hA x.1.1 (ev x.2)
    show φ (g⁻¹ * F₃ x) * (χ (F₃ x) * ℓ (ev (F₃ x))) = _
    rw [hχ, hev, hA']
    simp only [ℓ, LinearMap.comp_apply, map_smul, smul_eq_mul]
    ring
  -- Steps 5 and 6: Fubini and the inner integrals.
  have hinner : ∀ k : integralGL F n,
      (∫ y, H (F₃ (y, k)) ∂(μM.prod μU)) =
        Λ (kappaKernelOperator B μU κ μM hπ A L g (k : GeneralLinear n F) (ev k)) := by
    intro k
    have hsec : Integrable (fun y => H (F₃ (y, k))) (μM.prod μU) :=
      (hHc.comp (hF₃c.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hS fun y hy => hzero (y, k) hy)
    rw [integral_prod _ hsec]
    simp only [kappaKernelOperator, LinearMap.comp_apply]
    rw [Hecke.integratedAction_dual]
    congr 1
    funext m
    simp only [hcov]
    rw [kappaKernelTest_apply, kernelValue_one, integral_mul_const]
    ring
  -- Step 7: the integral over `K` is a finite sum over the cosets of the level.
  have hK : (∫ k : integralGL F n,
        Λ (kappaKernelOperator B μU κ μM hπ A L g (k : GeneralLinear n F) (ev k)) ∂μK) =
      ∑ x : L.Cosets, (μK.real (L.inner : Set (integralGL F n)) : ℂ) *
        Λ (kappaKernelOperator B μU κ μM hπ A L g (L.rep x) (ev (L.rep x))) := by
    refine integral_eq_sum_quotient_out μK L.inner
      ((L.K'.isOpen.preimage continuous_subtype_val).measurableSet) _ ?_
    intro h h' hh'
    have hk : ((h' : integralGL F n) : GeneralLinear n F) ∈ L.K' := hh'
    simp only [Subgroup.coe_mul]
    have hfix := hξ ⟨_, hk⟩
    have hev : ev ((h : GeneralLinear n F) * ((h' : integralGL F n) : GeneralLinear n F)) =
        ev h :=
      congrArg (fun ζ => Induction.eval _ _ ζ (h : GeneralLinear n F)) hfix
    rw [hev]
    simp only [kappaKernelOperator,
      kappaKernelTest_mul_right_right B μU κ L hL g (h : GeneralLinear n F) hk]
  rw [h1, h2, h3, integral_prod_symm _ hint]
  simp_rw [hinner]
  rw [hK]
  simp only [kappaCompactSum, _root_.map_sum, map_smul, smul_eq_mul]
  rfl

omit [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)] in
include hκ in
/-- The weighted diagonal sum `∑_x c κ(det k_x) k(k_x, k_x)` is the `κ`-twisted constant term
`δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u k) κ(det k) dk du`. -/
theorem sum_kappaKernelTest_diag {φ : SchwartzBruhat (GeneralLinear n F)}
    (L : Level (1 : F ≃ₐ[F] F) ⇑φ) (hL : ∀ k ∈ L.K', ((κ (determinant k) : Circle) : ℂ) = 1)
    (m : B.Levi F) :
    ∑ x : L.Cosets, (μK.real (L.inner : Set (integralGL F n)) : ℂ) *
        kappaKernelTest B μU κ L (L.rep x) (L.rep x) m =
      ((LocalFieldData.ofInstances F).leviHalfModulus B m : ℂ) *
        ∫ y, ∫ k, φ ((k : GeneralLinear n F)⁻¹ * B.leviEmbedding F m *
          (y : GeneralLinear n F) * (k : GeneralLinear n F)) *
            ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ) ∂μK ∂μU := by
  -- The finite sum is the integral over `K`.
  have hsum : (∑ x : L.Cosets, (μK.real (L.inner : Set (integralGL F n)) : ℂ) *
        kappaKernelTest B μU κ L (L.rep x) (L.rep x) m) =
      ∫ k : integralGL F n, kappaKernelTest B μU κ L k k m ∂μK := by
    refine (integral_eq_sum_quotient_out μK L.inner
      ((L.K'.isOpen.preimage continuous_subtype_val).measurableSet)
      (fun k : integralGL F n => kappaKernelTest B μU κ L k k m) ?_).symm
    intro h h' hh'
    have hk : ((h' : integralGL F n) : GeneralLinear n F) ∈ L.K' := hh'
    simp only [Subgroup.coe_mul]
    rw [kappaKernelTest_mul_right_left B μU κ L _ _ hk,
      kappaKernelTest_mul_right_right B μU κ L hL _ _ hk]
  rw [hsum]
  have hpt : ∀ k : integralGL F n, kappaKernelTest B μU κ L k k m =
      ((LocalFieldData.ofInstances F).leviHalfModulus B m : ℂ) *
        ∫ u, φ ((k : GeneralLinear n F)⁻¹ * B.leviEmbedding F m *
          (u : GeneralLinear n F) * (k : GeneralLinear n F)) *
            ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ) ∂μU := by
    intro k
    rw [kappaKernelTest_apply, kernelValue_one, integral_mul_const]
    simp only [mul_assoc]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  -- Fubini: integrate over `U` first.
  let f : integralGL F n → B.unipotentSubgroup F → ℂ := fun k u =>
    φ ((k : GeneralLinear n F)⁻¹ * B.leviEmbedding F m * (u : GeneralLinear n F) *
      (k : GeneralLinear n F)) * ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ)
  have hfc : Continuous (fun p : integralGL F n × B.unipotentSubgroup F => f p.1 p.2) :=
    (φ.continuous.comp ((((continuous_subtype_val.comp continuous_fst).inv.mul
      continuous_const).mul (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst))).mul
      ((continuous_kappaDet κ hκ).comp (continuous_subtype_val.comp continuous_fst))
  -- Compact support in `u`.
  let C : Set (GeneralLinear n F) := (fun p : GeneralLinear n F × GeneralLinear n F =>
    (B.leviEmbedding F m)⁻¹ * (p.1 * p.2) * p.1⁻¹) ''
      ((integralGL F n : Set (GeneralLinear n F)) ×ˢ tsupport φ)
  have hC : IsCompact C := ((isCompact_integralGL n).prod φ.hasCompactSupport).image
    ((continuous_const.mul (continuous_fst.mul continuous_snd)).mul continuous_fst.inv)
  have hUC : IsCompact {u : B.unipotentSubgroup F | (u : GeneralLinear n F) ∈ C} :=
    (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal.isCompact_preimage hC
  have hint : Integrable (Function.uncurry f) (μK.prod μU) := by
    refine hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_univ.prod hUC) fun p hp => ?_)
    by_contra hne
    apply hp
    refine ⟨Set.mem_univ _, ?_⟩
    refine ⟨((p.1 : GeneralLinear n F), (p.1 : GeneralLinear n F)⁻¹ * B.leviEmbedding F m *
      (p.2 : GeneralLinear n F) * p.1), ⟨p.1.property,
        subset_tsupport φ (left_ne_zero_of_mul hne)⟩, ?_⟩
    change (B.leviEmbedding F m)⁻¹ * ((p.1 : GeneralLinear n F) *
      ((p.1 : GeneralLinear n F)⁻¹ * B.leviEmbedding F m * (p.2 : GeneralLinear n F) *
        (p.1 : GeneralLinear n F))) * (p.1 : GeneralLinear n F)⁻¹ = (p.2 : GeneralLinear n F)
    group
  exact integral_integral_swap hint

end Formula

end Langlands.BaseChange.KappaVanDijk
