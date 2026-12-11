import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Shimura.Unitary.Involution

/-!
# The differential of the identity and of `g ↦ s(g)⁻¹`

Let `σ` be a smooth automorphism of `G` preserving `K` that is either the identity or
`g ↦ s(g)⁻¹` for an involution `s` of `𝔸` commuting with `†`, and let `D` be a linear map of
`𝔤` with `σ(exp X) = exp(D X)`. Then `D X = X`, respectively `D X = -s(X)`, in `𝔸`. Hence `D` is
an involutive Lie algebra automorphism of `𝔤` preserving `𝔨` and `𝔭`, with
`D ∘ Ad(g) = Ad(σ g) ∘ D`, and `σ` is an involution of `G`.

See `SmoothKAutomorphismDifferential.md`.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The hypothesis on `σ` in the Lefschetz relation: `σ` is the identity, or `g ↦ s(g)⁻¹` for
an involution `s` of `𝔸` commuting with `†`. -/
def IsIdOrInvolutionInverse (R : RealReductiveGroup 𝔸 G) (σ : R.SmoothKAutomorphism) : Prop :=
  σ.toMulEquiv = MulEquiv.refl G ∨ ∃ s : AlgebraInvolution ℝ 𝔸,
    (∀ a : 𝔸, s (R.dagger a) = R.dagger (s a)) ∧
    ∀ g : G, R.toUnits (σ.toMulEquiv g) = (s.units (R.toUnits g))⁻¹

/-- The differential of the identity: `D X = X`. -/
theorem coe_diff_of_refl (σ : R.SmoothKAutomorphism) (hσ : σ.toMulEquiv = MulEquiv.refl G)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (X : R.lieAlgebra) : ((D X : R.lieAlgebra) : 𝔸) = X := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  have h1 := R.hasDerivAt_toUnits_exp_smul X
  have h2 := R.hasDerivAt_toUnits_exp_smul (D X)
  have he : (fun t : ℝ => ((R.toUnits (R.exp (t • D X)) : 𝔸ˣ) : 𝔸)) =
      fun t : ℝ => ((R.toUnits (R.exp (t • X)) : 𝔸ˣ) : 𝔸) := by
    funext t
    rw [← map_smul, ← hD, hσ]
    rfl
  rw [he] at h2
  exact h2.unique h1

/-- The differential of `g ↦ s(g)⁻¹`: `D X = -s(X)`. -/
theorem coe_diff_of_involution (σ : R.SmoothKAutomorphism) (s : AlgebraInvolution ℝ 𝔸)
    (hs : ∀ g : G, R.toUnits (σ.toMulEquiv g) = (s.units (R.toUnits g))⁻¹)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (X : R.lieAlgebra) : ((D X : R.lieAlgebra) : 𝔸) = -s (X : 𝔸) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let u : ℝ → 𝔸 := fun t => R.toUnits (R.exp (t • X))
  let v : ℝ → 𝔸 := fun t => R.toUnits (R.exp (t • D X))
  have hu : HasDerivAt u (X : 𝔸) 0 := R.hasDerivAt_toUnits_exp_smul X
  have hv : HasDerivAt v ((D X : R.lieAlgebra) : 𝔸) 0 := R.hasDerivAt_toUnits_exp_smul (D X)
  have hsu : HasDerivAt (fun t => s (u t)) (s (X : 𝔸)) 0 :=
    s.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
  have hp := hv.fun_mul hsu
  have he : (fun t => v t * s (u t)) = fun _ => (1 : 𝔸) := by
    funext t
    have h : R.toUnits (R.exp (t • D X)) = (s.units (R.toUnits (R.exp (t • X))))⁻¹ := by
      rw [← map_smul, ← hD, hs]
    change ((R.toUnits (R.exp (t • D X)) : 𝔸ˣ) : 𝔸) * s ((R.toUnits (R.exp (t • X)) : 𝔸ˣ) : 𝔸) =
      1
    rw [h, ← AlgebraInvolution.units_val, Units.inv_mul]
  have hu₀ : u 0 = 1 := by simp [u]
  have hv₀ : v 0 = 1 := by simp [v]
  rw [he, hu₀, hv₀, AlgebraInvolution.apply_one, mul_one, one_mul] at hp
  exact eq_neg_of_add_eq_zero_left (hp.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸)))

/-- In both cases `D` is the restriction of a linear map `f` of `𝔸` that commutes with `†`, is
involutive, respects commutators, and satisfies `f(u a u⁻¹) = σ(u) f(a) σ(u)⁻¹` for `u` in the
image of `G`; and `σ` is involutive. -/
theorem exists_ambient_of_isIdOrInvolutionInverse (σ : R.SmoothKAutomorphism)
    (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X)) :
    ∃ f : 𝔸 →ₗ[ℝ] 𝔸, (∀ X : R.lieAlgebra, ((D X : R.lieAlgebra) : 𝔸) = f X) ∧
      (∀ a, f (R.dagger a) = R.dagger (f a)) ∧ (∀ a, f (f a) = a) ∧
      (∀ a b, f (a * b - b * a) = f a * f b - f b * f a) ∧
      (∀ (g : G) (a : 𝔸), f (((R.toUnits g : 𝔸ˣ) : 𝔸) * a * ((R.toUnits g)⁻¹ : 𝔸ˣ)) =
        ((R.toUnits (σ.toMulEquiv g) : 𝔸ˣ) : 𝔸) * f a * ((R.toUnits (σ.toMulEquiv g))⁻¹ : 𝔸ˣ)) ∧
      ∀ g : G, σ.toMulEquiv (σ.toMulEquiv g) = g := by
  rcases hσ with hσ | ⟨s, hsd, hs⟩
  · refine ⟨LinearMap.id, fun X => coe_diff_of_refl σ hσ D hD X, fun a => rfl, fun a => rfl,
      fun a b => rfl, fun g a => ?_, fun g => ?_⟩
    · simp [hσ]
    · simp [hσ]
  · refine ⟨-s.linear, fun X => coe_diff_of_involution σ s hs D hD X, fun a => ?_, fun a => ?_,
      fun a b => ?_, fun g a => ?_, fun g => ?_⟩
    · change -s (R.dagger a) = R.dagger (-s a)
      rw [hsd, ← R.dagger.linear.map_neg]
    · change -(s.linear (-(s.linear a))) = a
      rw [map_neg, neg_neg]
      exact s.involutive a
    · change -s (a * b - b * a) = (-s a) * (-s b) - (-s b) * (-s a)
      rw [s.linear.map_sub]
      change -(s (a * b) - s (b * a)) = _
      rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul]
      noncomm_ring
    · change -s (((R.toUnits g : 𝔸ˣ) : 𝔸) * a * ((R.toUnits g)⁻¹ : 𝔸ˣ)) =
        ((R.toUnits (σ.toMulEquiv g) : 𝔸ˣ) : 𝔸) * (-s a) * ((R.toUnits (σ.toMulEquiv g))⁻¹ : 𝔸ˣ)
      rw [hs, inv_inv, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul]
      have h1 : s (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸) = (((s.units (R.toUnits g))⁻¹ : 𝔸ˣ) : 𝔸) := by
        rw [← AlgebraInvolution.units_inv, AlgebraInvolution.units_val]
      rw [h1, AlgebraInvolution.units_val]
      noncomm_ring
    · apply R.toUnits_injective
      rw [hs, hs, ← AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]

section Consequences

variable (σ : R.SmoothKAutomorphism) (hσ : R.IsIdOrInvolutionInverse σ)
  (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))

include hσ hD

/-- `σ` is involutive. -/
theorem apply_apply_of_isIdOrInvolutionInverse (g : G) : σ.toMulEquiv (σ.toMulEquiv g) = g :=
  (exists_ambient_of_isIdOrInvolutionInverse σ hσ D hD).choose_spec.2.2.2.2.2 g

/-- `D` is involutive. -/
theorem diff_diff (X : R.lieAlgebra) : D (D X) = X := by
  obtain ⟨f, hf, -, hff, -⟩ := exists_ambient_of_isIdOrInvolutionInverse σ hσ D hD
  apply Subtype.ext
  rw [hf, hf, hff]

/-- `D` respects the bracket. -/
theorem diff_lie (X Y : R.lieAlgebra) : D ⁅X, Y⁆ = ⁅D X, D Y⁆ := by
  obtain ⟨f, hf, -, -, hfl, -⟩ := exists_ambient_of_isIdOrInvolutionInverse σ hσ D hD
  apply Subtype.ext
  simp only [hf, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
  exact hfl _ _

/-- `D` preserves `𝔨`. -/
theorem diff_mem_realKAlgebra {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra) :
    D X ∈ R.realKAlgebra := by
  obtain ⟨f, hf, hfd, -⟩ := exists_ambient_of_isIdOrInvolutionInverse σ hσ D hD
  rw [mem_realKAlgebra] at hX ⊢
  rw [hf, ← hfd, hX, map_neg]

/-- `D` preserves `𝔭`. -/
theorem diff_mem_pSpace {X : R.lieAlgebra} (hX : X ∈ R.pSpace) : D X ∈ R.pSpace := by
  obtain ⟨f, hf, hfd, -⟩ := exists_ambient_of_isIdOrInvolutionInverse σ hσ D hD
  rw [mem_pSpace] at hX ⊢
  rw [hf, ← hfd, hX]

/-- `D ∘ Ad(g) = Ad(σ g) ∘ D`. -/
theorem diff_adjoint (g : G) (X : R.lieAlgebra) :
    D (R.adjoint g X) = R.adjoint (σ.toMulEquiv g) (D X) := by
  obtain ⟨f, hf, -, -, -, hfa, -⟩ := exists_ambient_of_isIdOrInvolutionInverse σ hσ D hD
  apply Subtype.ext
  rw [hf, coe_adjoint_apply, coe_adjoint_apply, hfa, hf]

/-- The restriction of `D` to `𝔭`. -/
def diffP : R.pSpace →ₗ[ℝ] R.pSpace :=
  D.restrict fun _ hX => diff_mem_pSpace σ hσ D hD hX

theorem coe_diffP_apply (X : R.pSpace) : (diffP σ hσ D hD X : R.lieAlgebra) = D X :=
  rfl

/-- The projection onto `𝔭` along `𝔨` commutes with `D`. -/
theorem projectionOnto_comp_diff :
    Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
        R.isCompl_realKAlgebra_pSpace.symm ∘ₗ D =
      diffP σ hσ D hD ∘ₗ Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
        R.isCompl_realKAlgebra_pSpace.symm := by
  refine LinearMap.ext fun X => ?_
  have hX : X ∈ R.pSpace ⊔ R.realKAlgebra.toSubmodule := by
    rw [R.isCompl_realKAlgebra_pSpace.symm.sup_eq_top]
    trivial
  obtain ⟨p, hp, k, hk, rfl⟩ := Submodule.mem_sup.mp hX
  have hk' : D k ∈ R.realKAlgebra.toSubmodule := diff_mem_realKAlgebra σ hσ D hD hk
  have hp' : D p ∈ R.pSpace := diff_mem_pSpace σ hσ D hD hp
  simp only [LinearMap.comp_apply, map_add,
    (Submodule.projectionOnto_apply_eq_zero_iff _).mpr hk,
    (Submodule.projectionOnto_apply_eq_zero_iff _).mpr hk',
    Submodule.projectionOnto_apply_of_mem_left _ hp,
    Submodule.projectionOnto_apply_of_mem_left _ hp', add_zero, map_zero]
  rfl

/-- The inclusion of `𝔭` intertwines the restriction of `D` with `D`. -/
theorem diff_comp_subtype :
    D ∘ₗ R.pSpace.subtype = R.pSpace.subtype ∘ₗ diffP σ hσ D hD :=
  rfl

/-- The complexified projection onto `𝔭_ℂ` commutes with `D_ℂ`. -/
theorem complexPProjection_comp_diff :
    R.complexPProjection ∘ₗ D.baseChange ℂ =
      (diffP σ hσ D hD).baseChange ℂ ∘ₗ R.complexPProjection := by
  rw [complexPProjection, ← LinearMap.baseChange_comp, projectionOnto_comp_diff σ hσ D hD,
    LinearMap.baseChange_comp]

/-- The complexified inclusion of `𝔭_ℂ` intertwines the restriction of `D_ℂ` with `D_ℂ`. -/
theorem diff_comp_complexPInclusion :
    D.baseChange ℂ ∘ₗ R.complexPInclusion =
      R.complexPInclusion ∘ₗ (diffP σ hσ D hD).baseChange ℂ := by
  rw [complexPInclusion, ← LinearMap.baseChange_comp, diff_comp_subtype σ hσ D hD,
    LinearMap.baseChange_comp]

/-- `D` as a Lie algebra automorphism of `𝔤`, its own inverse. -/
def diffLieEquiv : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
  { D with
    map_lie' := fun {X Y} => diff_lie σ hσ D hD X Y
    invFun := D
    left_inv := diff_diff σ hσ D hD
    right_inv := diff_diff σ hσ D hD }

theorem diffLieEquiv_apply (X : R.lieAlgebra) : diffLieEquiv σ hσ D hD X = D X :=
  rfl

/-- `D_ℂ ∘ D_ℂ = 1`. -/
theorem baseChange_diff_comp_self : D.baseChange ℂ ∘ₗ D.baseChange ℂ = LinearMap.id := by
  rw [← LinearMap.baseChange_comp,
    show D ∘ₗ D = LinearMap.id from LinearMap.ext (diff_diff σ hσ D hD), LinearMap.baseChange_id]

/-- `D_ℂ` respects the bracket of `𝔤_ℂ`. -/
theorem baseChange_diff_lie (x y : R.complexLieAlgebra) :
    D.baseChange ℂ ⁅x, y⁆ = ⁅D.baseChange ℂ x, D.baseChange ℂ y⁆ :=
  baseChange_lie ℂ (diffLieEquiv σ hσ D hD : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra) x y

/-- `D_ℂ ∘ Ad(g) = Ad(σ g) ∘ D_ℂ` on `𝔤_ℂ`. -/
theorem baseChange_diff_comp_complexAdjoint (g : G) :
    D.baseChange ℂ ∘ₗ (R.complexAdjoint g).toLinearEquiv.toLinearMap =
      (R.complexAdjoint (σ.toMulEquiv g)).toLinearEquiv.toLinearMap ∘ₗ D.baseChange ℂ := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a X =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv,
      complexAdjoint_tmul, LinearMap.baseChange_tmul, diff_adjoint σ hσ D hD]
  | add x y hx hy => simp only [map_add, hx, hy]

end Consequences

/-- **Sylvester's determinant identity** for linear maps: `det(1 - g f) = det(1 - f g)`. -/
theorem det_one_sub_comp_comm {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    LinearMap.det (1 - g ∘ₗ f) = LinearMap.det (1 - f ∘ₗ g) := by
  let bV := Module.finBasis K V
  let bW := Module.finBasis K W
  rw [← LinearMap.det_toMatrix bV, ← LinearMap.det_toMatrix bW, map_sub, map_sub,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp bV bW bV,
    LinearMap.toMatrix_comp bW bV bW, Matrix.det_one_sub_mul_comm]

/-- **The Lefschetz determinant on `𝔤_ℂ` and on `𝔭_ℂ`.** For `σ` the identity or
`g ↦ s(g)⁻¹` with differential `D`, and any linear map `A` of `𝔤_ℂ`,
`det(1 - D_ℂ A Q | 𝔤_ℂ) = det(1 - P A D_ℂ | 𝔭_ℂ)`, where `Q = ι P` is the projection of `𝔤_ℂ`
onto `𝔭_ℂ` along `𝔨_ℂ`. -/
theorem det_one_sub_diff_comp_projection (σ : R.SmoothKAutomorphism)
    (hσ : R.IsIdOrInvolutionInverse σ)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (A : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra) :
    LinearMap.det (1 - (D.baseChange ℂ ∘ₗ A) ∘ₗ (R.complexPInclusion ∘ₗ R.complexPProjection)) =
      LinearMap.det (1 - R.complexPProjection ∘ₗ A ∘ₗ D.baseChange ℂ ∘ₗ R.complexPInclusion) := by
  set Dc := D.baseChange ℂ
  set Dp := (diffP σ hσ D hD).baseChange ℂ
  set P := R.complexPProjection
  set ι := R.complexPInclusion
  have hP : ∀ X : TensorProduct ℝ ℂ R.pSpace →ₗ[ℂ] R.complexLieAlgebra,
      P ∘ₗ (Dc ∘ₗ X) = Dp ∘ₗ (P ∘ₗ X) := fun X => by
    rw [← LinearMap.comp_assoc, complexPProjection_comp_diff σ hσ D hD, LinearMap.comp_assoc]
  have hι : Dc ∘ₗ ι = ι ∘ₗ Dp := diff_comp_complexPInclusion σ hσ D hD
  calc LinearMap.det (1 - (Dc ∘ₗ A) ∘ₗ (ι ∘ₗ P))
      = LinearMap.det (1 - (Dc ∘ₗ A ∘ₗ ι) ∘ₗ P) := by simp only [LinearMap.comp_assoc]
    _ = LinearMap.det (1 - P ∘ₗ (Dc ∘ₗ A ∘ₗ ι)) := det_one_sub_comp_comm P _
    _ = LinearMap.det (1 - Dp ∘ₗ (P ∘ₗ A ∘ₗ ι)) := by rw [hP]
    _ = LinearMap.det (1 - (P ∘ₗ A ∘ₗ ι) ∘ₗ Dp) := det_one_sub_comp_comm _ Dp
    _ = LinearMap.det (1 - P ∘ₗ A ∘ₗ Dc ∘ₗ ι) := by
        rw [hι]
        simp only [LinearMap.comp_assoc]

end Langlands.RealReductive.RealReductiveGroup
