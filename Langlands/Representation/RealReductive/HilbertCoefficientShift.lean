import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.ComplexNilradical

/-! # Shifting matrix coefficients along root vectors -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace CoefficientShift

/-- `1 ⊗ (c Y) = c (1 ⊗ Y)` for a real scalar `c`, the right side with the complex action. -/
theorem one_tmul_real_smul (c : ℝ) (Y : R.lieAlgebra) :
    ((1 : ℂ) ⊗ₜ[ℝ] (c • Y) : R.complexLieAlgebra) = (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
  rw [TensorProduct.tmul_smul]
  exact (algebraMap_smul ℂ c ((1 : ℂ) ⊗ₜ[ℝ] Y : R.complexLieAlgebra)).symm

/-- On a Hilbert space with a unitary action of `K`, `⟨x, π(k) y⟩ = ⟨π(k⁻¹) x, y⟩`. -/
theorem inner_action_eq_inv (π : HilbertRepresentation.{v, w} G)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (k : R.maximalCompact) (x y : π.Space) :
    ⟪x, π.action (k : G) y⟫_ℂ = ⟪π.action ((k⁻¹ : R.maximalCompact) : G) x, y⟫_ℂ := by
  rw [← hK k (π.action ((k⁻¹ : R.maximalCompact) : G) x) y]
  congr 1
  rw [← mul_apply_eq_comp, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
    one_apply_eq_self]

variable {π : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}

/-- A Harish-Chandra vector of a Hilbert representation, as a vector of the Hilbert space. -/
abbrev vec (v : harishChandraSpace R π.toFrechet) : π.Space :=
  (v : π.toFrechet.Space)

@[simp] theorem vec_add (v w : harishChandraSpace R π.toFrechet) :
    vec (v + w) = vec v + vec w := rfl

@[simp] theorem vec_smul (c : ℂ) (v : harishChandraSpace R π.toFrechet) :
    vec (c • v) = c • vec v := rfl

@[simp] theorem vec_zero : vec (0 : harishChandraSpace R π.toFrechet) = 0 := rfl

@[simp] theorem vec_neg (v : harishChandraSpace R π.toFrechet) :
    vec (-v) = -vec v := rfl

/-- Along `t ↦ exp (t W)`, the orbit of a Harish-Chandra vector `v` has derivative
`π(exp (s W)) dπ(W) v` at every `s`. -/
theorem hasDerivAt_action_exp_smul_dπ (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (W : R.lieAlgebra) (v : harishChandraSpace R π.toFrechet) (s : ℝ) :
    HasDerivAt (fun t : ℝ => π.action (R.exp (t • W)) (vec v))
      (π.action (R.exp (s • W)) (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] W) v))) s :=
  hasDerivAt_action_exp_smul π (RealReductiveGroup.hasLieDerivativeFrechet_dπ h W v) s

/-- `exp (-(t Z)) = (exp (t Z))⁻¹`. -/
theorem exp_neg_smul (Z : R.lieAlgebra) (t : ℝ) : R.exp ((-t) • Z) = (R.exp (t • Z))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.exp_add_smul, neg_add_cancel, zero_smul, R.exp_zero]

/-- `exp (-H) = (exp H)⁻¹` on the split part. -/
theorem splitPartExp_neg (P₀ : ParabolicPair R) (H : P₀.splitPart) :
    (P₀.splitPartExp (-H) : G) = (P₀.splitPartExp H : G)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← Subgroup.coe_mul, ← P₀.splitPartExp_add, neg_add_cancel,
    ParabolicPair.coe_splitPartExp]
  have : (⟨((0 : P₀.splitPart) : 𝔸), P₀.splitPart_le (0 : P₀.splitPart).2⟩ : R.lieAlgebra) = 0 :=
    rfl
  rw [this, R.exp_zero]

/-- The Cartan involution carries `𝔤_β` into `𝔤_{-β}`. -/
theorem lieCartan_mem_rootSpace (P₀ : ParabolicPair R) {β : Module.Dual ℝ P₀.splitPart}
    {Y : R.lieAlgebra} (hY : (Y : 𝔸) ∈ P₀.rootSpace β) :
    ((R.lieCartan Y : R.lieAlgebra) : 𝔸) ∈ P₀.rootSpace (-β) := by
  rw [RealReductiveGroup.coe_lieCartan]
  exact neg_mem (P₀.dagger_mem_rootSpace hY)

/-- `Y + θ Y` lies in `𝔨₀`. -/
theorem add_lieCartan_mem_realKAlgebra (Y : R.lieAlgebra) :
    Y + R.lieCartan Y ∈ R.realKAlgebra := by
  rw [RealReductiveGroup.mem_realKAlgebra]
  change R.dagger ((Y : 𝔸) + ((R.lieCartan Y : R.lieAlgebra) : 𝔸)) =
    -((Y : 𝔸) + ((R.lieCartan Y : R.lieAlgebra) : 𝔸))
  rw [RealReductiveGroup.coe_lieCartan, Langlands.Shimura.AlgebraInvolution.apply_add]
  rw [show (-R.dagger (Y : 𝔸)) = (-1 : ℝ) • R.dagger (Y : 𝔸) by simp,
    Langlands.Shimura.AlgebraInvolution.apply_smul,
    Langlands.Shimura.AlgebraInvolution.apply_apply]
  simp only [neg_smul, one_smul, neg_add_rev, neg_neg]

/-- `Ad(exp H)⁻¹` acts on `𝔤_β` by `e^{-β(H)}`. -/
theorem adjoint_inv_splitPartExp (P₀ : ParabolicPair R) {β : Module.Dual ℝ P₀.splitPart}
    {Y : R.lieAlgebra} (hY : (Y : 𝔸) ∈ P₀.rootSpace β) (H : P₀.splitPart) :
    R.adjoint ((P₀.splitPartExp H : G)⁻¹) Y = Real.exp (-β H) • Y := by
  apply Subtype.ext
  rw [RealReductiveGroup.coe_adjoint_apply, ← RealReductiveGroup.ad_apply, ← splitPartExp_neg,
    P₀.ad_splitPartExp_of_mem_rootSpace (-H) hY, map_neg]
  rfl

/-- **Shift along a root vector.** For `Y ∈ 𝔤_β`, `a = exp H` with `H ∈ 𝔞` and Harish-Chandra
vectors `x, v` of a representation unitary on `K`,
`⟨x, π(a) dπ(Y) v⟩ = -e^{β(H)} ⟨dπ(Y + θY) x, π(a) v⟩ - e^{2β(H)} ⟨x, π(a) dπ(θY) v⟩`. -/
theorem inner_action_dπ_rootVector (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (P₀ : ParabolicPair R) {β : Module.Dual ℝ P₀.splitPart} {Y : R.lieAlgebra}
    (hY : (Y : 𝔸) ∈ P₀.rootSpace β) (H : P₀.splitPart)
    (x v : harishChandraSpace R π.toFrechet) :
    ⟪(vec x), π.action (P₀.splitPartExp H : G)
        (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) v))⟫_ℂ =
      -(Real.exp (β H) : ℂ) *
          ⟪(vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] (Y + R.lieCartan Y)) x)), π.action (P₀.splitPartExp H : G) (vec v)⟫_ℂ -
        (Real.exp (2 * β H) : ℂ) *
          ⟪(vec x), π.action (P₀.splitPartExp H : G)
            (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] R.lieCartan Y) v))⟫_ℂ := by
  set a : G := (P₀.splitPartExp H : G)
  set Z : R.lieAlgebra := Y + R.lieCartan Y
  set Y' : R.lieAlgebra := R.lieCartan Y
  have hY' : (Y' : 𝔸) ∈ P₀.rootSpace (-β) := lieCartan_mem_rootSpace P₀ hY
  have hZK : Z ∈ R.realKAlgebra := add_lieCartan_mem_realKAlgebra Y
  -- `Ad(a⁻¹) Z = e^{-β(H)} Y + e^{β(H)} Y'`.
  set W : R.lieAlgebra := Real.exp (-β H) • Y + Real.exp (β H) • Y'
  have hW : R.adjoint a⁻¹ Z = W := by
    have h2 := adjoint_inv_splitPartExp P₀ hY' H
    rw [LinearMap.neg_apply, neg_neg] at h2
    rw [map_add, adjoint_inv_splitPartExp P₀ hY H, h2]
  -- `exp (t Z) a = a exp (t W)`.
  have hconj (t : ℝ) : R.exp (t • Z) * a = a * R.exp (t • W) := by
    rw [← hW, ← map_smul, RealReductiveGroup.exp_adjoint_eq, inv_inv]
    group
  -- The function `t ↦ ⟨x, π(exp (t Z)) π(a) v⟩`, differentiated in two ways.
  let F : ℝ → ℂ := fun t => ⟪(vec x), π.action (R.exp (t • Z)) (π.action a (vec v))⟫_ℂ
  have hk (t : ℝ) : R.exp (t • Z) ∈ R.maximalCompact :=
    R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hZK)
  have hF₁ : F = fun t => ⟪π.action (R.exp ((-t) • Z)) (vec x),
      π.action a (vec v)⟫_ℂ := by
    funext t
    have := inner_action_eq_inv π hK ⟨R.exp (t • Z), hk t⟩ (vec x)
      (π.action a (vec v))
    simp only [Subgroup.coe_inv] at this
    simp only [F, this, exp_neg_smul]
  have hF₂ : F = fun t => ⟪(vec x), π.action a (π.action (R.exp (t • W)) (vec v))⟫_ℂ := by
    funext t
    simp only [F]
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
  have hd₁ : HasDerivAt F ⟪-(vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] Z) x)), π.action a (vec v)⟫_ℂ 0 := by
    rw [hF₁]
    have hx := (hasDerivAt_action_exp_smul_dπ h Z x (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have := hx.inner ℂ (hasDerivAt_const (0 : ℝ) (π.action a (vec v)))
    refine this.congr_deriv ?_
    simp only [neg_zero, zero_smul, R.exp_zero, map_one, one_apply_eq_self, neg_one_smul,
      inner_zero_right, zero_add]
  have hd₂ : HasDerivAt F ⟪(vec x), π.action a
      (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] W) v))⟫_ℂ 0 := by
    rw [hF₂]
    have hv := hasDerivAt_action_exp_smul_dπ h W v 0
    simp only [zero_smul, R.exp_zero, map_one, one_apply_eq_self] at hv
    have hv' : HasDerivAt (fun t : ℝ => π.action a (π.action (R.exp (t • W)) (vec v)))
        (π.action a (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] W) v))) 0 :=
      ((π.action a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
    have := (hasDerivAt_const (0 : ℝ) (vec x)).inner ℂ hv'
    refine this.congr_deriv ?_
    simp only [inner_zero_left, add_zero]
  have heq := hd₁.unique hd₂
  -- Expand `dπ(W)`.
  have hdW : dπ ((1 : ℂ) ⊗ₜ[ℝ] W) =
      (Real.exp (-β H) : ℂ) • dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) +
        (Real.exp (β H) : ℂ) • dπ ((1 : ℂ) ⊗ₜ[ℝ] Y') := by
    simp only [W, TensorProduct.tmul_add, one_tmul_real_smul, map_add, map_smul]
  rw [hdW] at heq
  simp only [LinearMap.add_apply, LinearMap.smul_apply, vec_add, vec_smul,
    map_add, map_smul, inner_add_right, inner_smul_right, inner_neg_left] at heq
  have hexp : (Real.exp (β H) : ℂ) * (Real.exp (-β H) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hexp2 : (Real.exp (2 * β H) : ℂ) = (Real.exp (β H) : ℂ) * (Real.exp (β H) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
  rw [hexp2]
  set A := ⟪(vec x), π.action a
    (vec (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) v))⟫_ℂ
  linear_combination (-(Real.exp (β H) : ℂ)) * heq - A * hexp

/-- Multiplication of functions on `𝔞` by `H ↦ e^{-δ(H)}`. -/
def mulExpNeg (P₀ : ParabolicPair R) (δ : Module.Dual ℝ P₀.splitPart) :
    (P₀.splitPart → ℂ) →ₗ[ℂ] (P₀.splitPart → ℂ) where
  toFun φ H := (Real.exp (-δ H) : ℂ) * φ H
  map_add' φ ψ := by
    funext H
    simp only [Pi.add_apply, mul_add]
  map_smul' c φ := by
    funext H
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem mulExpNeg_apply (P₀ : ParabolicPair R) (δ : Module.Dual ℝ P₀.splitPart)
    (φ : P₀.splitPart → ℂ) (H : P₀.splitPart) :
    mulExpNeg P₀ δ φ H = (Real.exp (-δ H) : ℂ) * φ H :=
  rfl

/-- The matrix coefficient `H ↦ ⟨x, π(exp H) w⟩` on `𝔞`. -/
def splitCoefficient (π : HilbertRepresentation.{v, w} G) (P₀ : ParabolicPair R)
    (x w : harishChandraSpace R π.toFrechet) : P₀.splitPart → ℂ :=
  fun H => ⟪vec x, π.action (P₀.splitPartExp H : G) (vec w)⟫_ℂ

variable (π) in
/-- The span `S_k` of the functions `H ↦ e^{-γ(H)} ⟨x, π(exp H) w⟩` with `x, w`
Harish-Chandra vectors and `γ` a sum of positive roots with `k m ≤ γ(H₀)`. -/
def shiftSpan (P₀ : ParabolicPair R) (H₀ : P₀.splitPart) (m : ℝ) (k : ℕ) :
    Submodule ℂ (P₀.splitPart → ℂ) :=
  Submodule.span ℂ {φ | ∃ γ ∈ AddSubmonoid.closure P₀.positiveRoots, (k : ℝ) * m ≤ γ H₀ ∧
    ∃ x w : harishChandraSpace R π.toFrechet, φ = mulExpNeg P₀ γ (splitCoefficient π P₀ x w)}

/-- Multiplying by `e^{-δ}` with `δ` a sum of positive roots and `m ≤ δ(H₀)` carries `S_k`
into `S_{k+1}`. -/
theorem map_mulExpNeg_shiftSpan_le (P₀ : ParabolicPair R) (H₀ : P₀.splitPart) {m : ℝ}
    {δ : Module.Dual ℝ P₀.splitPart} (hδ : δ ∈ AddSubmonoid.closure P₀.positiveRoots)
    (hδm : m ≤ δ H₀) (k : ℕ) :
    (shiftSpan π P₀ H₀ m k).map (mulExpNeg P₀ δ) ≤ shiftSpan π P₀ H₀ m (k + 1) := by
  rw [shiftSpan, Submodule.map_span_le]
  rintro φ ⟨γ, hγ, hk, x, w, rfl⟩
  refine Submodule.subset_span ⟨δ + γ, add_mem hδ hγ, ?_, x, w, ?_⟩
  · rw [LinearMap.add_apply]
    push_cast
    linarith
  · funext H
    simp only [mulExpNeg_apply, LinearMap.add_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add]

/-- **Iterated shift.** If every Harish-Chandra vector is a sum of vectors `dπ(Y) z` with
`Y ∈ 𝔤_{-β}` and `β` a positive root, then every coefficient `H ↦ ⟨x, π(exp H) v⟩` lies
in `S_k` for every `k`. -/
theorem splitCoefficient_mem_shiftSpan (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (P₀ : ParabolicPair R) (H₀ : P₀.splitPart) {m : ℝ} (hm : 0 ≤ m)
    (hmβ : ∀ β ∈ P₀.positiveRoots, m ≤ β H₀)
    (hV : ∀ w : harishChandraSpace R π.toFrechet, w ∈ Submodule.span ℂ
      {u | ∃ β ∈ P₀.positiveRoots, ∃ Y : R.lieAlgebra, (Y : 𝔸) ∈ P₀.rootSpace (-β) ∧
        ∃ z, u = dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) z})
    (k : ℕ) (x v : harishChandraSpace R π.toFrechet) :
    splitCoefficient π P₀ x v ∈ shiftSpan π P₀ H₀ m k := by
  induction k generalizing x v with
  | zero =>
    refine Submodule.subset_span ⟨0, zero_mem _, by simp, x, v, ?_⟩
    funext H
    simp [mulExpNeg_apply]
  | succ k ih =>
    induction hV v using Submodule.span_induction generalizing x with
    | mem u hu =>
      obtain ⟨β, hβ, Y, hY, z, rfl⟩ := hu
      have hβc : β ∈ AddSubmonoid.closure P₀.positiveRoots :=
        AddSubmonoid.subset_closure hβ
      have hβm := hmβ β hβ
      have hshift : splitCoefficient π P₀ x (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) z) =
          -(mulExpNeg P₀ β (splitCoefficient π P₀
              (dπ ((1 : ℂ) ⊗ₜ[ℝ] (Y + R.lieCartan Y)) x) z)) -
            mulExpNeg P₀ (β + β) (splitCoefficient π P₀ x
              (dπ ((1 : ℂ) ⊗ₜ[ℝ] R.lieCartan Y) z)) := by
        funext H
        simp only [splitCoefficient, Pi.sub_apply, Pi.neg_apply, mulExpNeg_apply]
        rw [inner_action_dπ_rootVector h hK P₀ hY H x z]
        have e1 : ((-β) H : ℝ) = -β H := LinearMap.neg_apply β H
        rw [e1]
        have e2 : (2 * -β H : ℝ) = -(β + β) H := by
          rw [LinearMap.add_apply]
          ring
        rw [e2]
        ring
      rw [hshift]
      refine sub_mem (neg_mem ?_) ?_
      · exact map_mulExpNeg_shiftSpan_le P₀ H₀ hβc hβm k
          (Submodule.mem_map_of_mem (ih _ z))
      · refine map_mulExpNeg_shiftSpan_le P₀ H₀ (add_mem hβc hβc) ?_ k
          (Submodule.mem_map_of_mem (ih x _))
        rw [LinearMap.add_apply]
        linarith
    | zero =>
      have h0 : splitCoefficient π P₀ x 0 = 0 := by
        funext H
        simp only [splitCoefficient, vec_zero, map_zero, inner_zero_right, Pi.zero_apply]
      rw [h0]
      exact zero_mem _
    | add u w _ _ hu hw =>
      have hadd : splitCoefficient π P₀ x (u + w) =
          splitCoefficient π P₀ x u + splitCoefficient π P₀ x w := by
        funext H
        simp only [splitCoefficient, Pi.add_apply, vec_add, map_add, inner_add_right]
      rw [hadd]
      exact add_mem (hu x) (hw x)
    | smul c u _ hu =>
      have hsmul : splitCoefficient π P₀ x (c • u) = c • splitCoefficient π P₀ x u := by
        funext H
        simp only [splitCoefficient, Pi.smul_apply, vec_smul, map_smul, inner_smul_right,
          smul_eq_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ c (hu x)

end CoefficientShift

end Langlands.RealReductive
