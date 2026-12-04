import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.Unitary.SimilitudeSmoothFunctions

/-!
# The differentiated right action on the smooth norm-one quotient

For a subgroup `Δ` of the norm-one group, `harrisUnitarySmoothRealDerivative Y` differentiates
right translation `harrisUnitarySmoothRightAction` along `t ↦ exp(tY)` for `Y` in the real Lie
model. Smooth quotient functions are extended locally to the ambient matrix algebra, which turns
the derivative into a derivative along a linear vector field and gives smoothness and the
commutator identity. `harrisUnitarySmoothLieAction Δ` is its complex-linear extension, a Lie
algebra homomorphism from `HarrisUnitaryLieAlgebra n I`, and
`isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction` proves the derivative
relation `IsHarrisUnitarySmoothQuotientDifferential`. See `HarrisUnitarySmoothLieAction.md`.
-/

noncomputable section

open Filter NormedSpace Set
open scoped ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration SimilitudeCalculus

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "E" => harrisUnitaryExp n I d
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)
local notation "hG" => (isExpLieAlgebra_of_isClosed G (isClosed_harrisUnitaryGroup n I d))

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)}
local notation "Q" => LeftQuotient Δ
local notation "q" => leftQuotientMap Δ
local notation "V" => harrisUnitarySmoothQuotient n I d Δ

/-- Continuous real-linear endomorphisms, with the topology coming from the norm. -/
private abbrev NormedEnd (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] : Type := N →L[ℝ] N

private def ambientRightMul (Y : M) : NormedEnd M := (ContinuousLinearMap.mul ℝ M).flip Y

omit [DecidableEq I] in
private theorem ambientRightMul_apply (Y A : M) : ambientRightMul Y A = A * Y := rfl

private def chartDomain (x : G) : Set M := ambientRightMul (v x⁻¹) ⁻¹' (hG).nhdOne

private def logAt (x : G) (a : M) : S :=
  subspaceProj S ((expPartialHomeomorph M).symm (ambientRightMul (v x⁻¹) a))

private theorem isOpen_chartDomain (x : G) : IsOpen (chartDomain x) :=
  (hG).isOpen_nhdOne.preimage (ambientRightMul (v x⁻¹)).continuous

private theorem mem_chartDomain (x : G) : v x ∈ chartDomain x := by
  change v x * v x⁻¹ ∈ (hG).nhdOne
  rw [show v x * v x⁻¹ = 1 from Units.mul_inv x.val]
  exact (hG).one_mem_nhdOne

private theorem logAt_self (x : G) : logAt x (v x) = 0 := by
  unfold logAt
  rw [ambientRightMul_apply, show v x * v x⁻¹ = 1 from Units.mul_inv x.val,
    expPartialHomeomorph_symm_one, map_zero]

private theorem contDiffOn_logAt (x : G) : ContDiffOn ℝ ∞ (logAt x) (chartDomain x) :=
  (subspaceProj S).contDiff.comp_contDiffOn
    ((contDiffOn_expPartialHomeomorph_symm M).comp (ambientRightMul (v x⁻¹)).contDiff.contDiffOn
      fun _ ha => (hG).nhdOne_subset_target ha)

private theorem exp_logAt_mul (x g : G) (hg : v g ∈ chartDomain x) : E (logAt x (v g)) * x = g := by
  change v (g * x⁻¹) ∈ (hG).nhdOne at hg
  have h : E (logAt x (v g)) = g * x⁻¹ := by
    apply Subtype.ext
    apply Units.ext
    change v (E (logAt x (v g))) = v (g * x⁻¹)
    rw [harrisUnitaryMatrix_exp]
    change exp (↑(subspaceProj S ((expPartialHomeomorph M).symm (v (g * x⁻¹)))) : M) =
      v (g * x⁻¹)
    rw [subspaceProj_of_mem ((hG).symm_mem_lie hg)]
    exact (hG).exp_symm hg
  rw [h, inv_mul_cancel_right]

private def extension (f : Q → ℂ) (x : G) (a : M) : ℂ := f (q (E (logAt x a) * x))

private theorem extension_eq (f : Q → ℂ) {x g : G} (hg : v g ∈ chartDomain x) :
    extension f x (v g) = f (q g) := by
  rw [extension, exp_logAt_mul x g hg]

private theorem contDiffAt_extension (f : V) (x : G) :
    ContDiffAt ℝ ∞ (extension f.val x) (v x) := by
  have h := (contDiffOn_logAt x).contDiffAt ((isOpen_chartDomain x).mem_nhds (mem_chartDomain x))
  have hf : ContDiffAt ℝ ∞ (fun Y : S => f.val (q (E Y * x))) (logAt x (v x)) := by
    rw [logAt_self]
    exact f.property x
  exact hf.fun_comp (v x) h

private theorem contDiff_exp_mul_matrix (x : G) : ContDiff ℝ ∞ (fun Y : S => v (E Y * x)) := by
  change ContDiff ℝ ∞ (fun Y : S => exp (Y : M) * v x)
  exact ((contDiff_exp M).comp (S : Submodule ℝ M).subtypeL.contDiff).mul contDiff_const

/-- The pullback along each right-translated exponential is smooth at every model point. -/
theorem contDiff_harrisUnitarySmoothQuotient_exp (f : V) (x : G) :
    ContDiff ℝ ∞ (fun Y : S => f.val (q (E Y * x))) := by
  rw [contDiff_iff_contDiffAt]
  intro Y
  let g : G := E Y * x
  have hγ := contDiff_exp_mul_matrix x
  apply ((contDiffAt_extension f g).fun_comp Y hγ.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_chartDomain g).mem_nhds (mem_chartDomain g))] with Z hZ
  exact (extension_eq f.val hZ).symm

private theorem contDiffOn_extension (f : V) (x : G) :
    ContDiffOn ℝ ∞ (extension f.val x) (chartDomain x) :=
  (contDiff_harrisUnitarySmoothQuotient_exp f x).comp_contDiffOn (contDiffOn_logAt x)

private def orbitDerivative (Y : S) (f : Q → ℂ) (z : Q) : ℂ :=
  deriv (fun t : ℝ => f (rightTranslate Δ (E (t • Y)) z)) 0

private theorem hasDerivAt_of_local_extension {f : Q → ℂ} {U : Set M} {F : M → ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hf : ∀ g : G, v g ∈ U → f (q g) = F (v g))
    {g : G} (hg : v g ∈ U) {γ : ℝ → G} {Y : M}
    (h0 : γ 0 = 1) (hγ : HasDerivAt (fun t => v (γ t)) Y 0) :
    HasDerivAt (fun t => f (rightTranslate Δ (γ t) (q g))) (fderiv ℝ F (v g) (v g * Y)) 0 := by
  have hc : HasDerivAt (fun t => v (g * γ t)) (v g * Y) 0 := hγ.const_mul (v g)
  have he : v (g * γ 0) = v g := by rw [h0, mul_one]
  have hd := ((hF.contDiffAt (hU.mem_nhds hg)).differentiableAt (by simp)).hasFDerivAt
  apply (hd.comp_hasDerivAt_of_eq 0 hc he.symm).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.preimage_mem_nhds (by rw [he]; exact hU.mem_nhds hg)] with t ht
  exact hf (g * γ t) ht

private theorem orbitDerivative_eq_fieldDerivative {f : Q → ℂ} {U : Set M} {F : M → ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hf : ∀ g : G, v g ∈ U → f (q g) = F (v g))
    (Y : S) (g : G) (hg : v g ∈ U) :
    orbitDerivative Y f (q g) = fieldDerivative F (ambientRightMul Y) (v g) := by
  have hγ := isHarrisUnitaryTangent_exp Y
  exact (hasDerivAt_of_local_extension hU hF hf hg hγ.1 hγ.hasDerivAt_matrix).deriv

private theorem orbitDerivative_eq (Y : S) (f : V) (g : G) :
    orbitDerivative Y f.val (q g) = fderiv ℝ (extension f.val g) (v g) (v g * (Y : M)) :=
  orbitDerivative_eq_fieldDerivative (isOpen_chartDomain g) (contDiffOn_extension f g)
    (fun _ hx => (extension_eq _ hx).symm) Y g (mem_chartDomain g)

private theorem hasDerivAt_orbitDerivative (Y : S) (f : V) (z : Q) :
    HasDerivAt (fun t : ℝ => f.val (rightTranslate Δ (E (t • Y)) z))
      (orbitDerivative Y f.val z) 0 := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  have hγ := isHarrisUnitaryTangent_exp Y
  rw [show Quotient.mk (QuotientGroup.rightRel Δ) g = q g from rfl, orbitDerivative_eq]
  exact hasDerivAt_of_local_extension (isOpen_chartDomain g) (contDiffOn_extension f g)
    (fun _ hx => (extension_eq _ hx).symm) (mem_chartDomain g) hγ.1 hγ.hasDerivAt_matrix

private theorem orbitDerivative_mem (Y : S) (f : V) : orbitDerivative Y f.val ∈ V := by
  intro x
  let F := extension f.val x
  have hU := isOpen_chartDomain x
  have hF := contDiffOn_extension f x
  have h₀ : v (E (0 : S) * x) = v x := by
    rw [harrisUnitaryExp_zero, one_mul]
  have hγ := contDiff_exp_mul_matrix x
  have hc : ContDiffAt ℝ ∞ (fieldDerivative F (ambientRightMul Y)) (v (E (0 : S) * x)) :=
    (contDiffOn_fieldDerivative hU hF _).contDiffAt (by rw [h₀]; exact hU.mem_nhds (mem_chartDomain x))
  apply (hc.fun_comp 0 hγ.contDiffAt).congr_of_eventuallyEq
  have hx : chartDomain x ∈ 𝓝 (v (E (0 : S) * x)) := by
    rw [h₀]
    exact hU.mem_nhds (mem_chartDomain x)
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds hx] with Z hZ
  exact orbitDerivative_eq_fieldDerivative hU hF (fun _ hx => (extension_eq _ hx).symm) Y _ hZ

/-- The real infinitesimal action of right translation on the smooth left quotient. -/
def harrisUnitarySmoothRealDerivative (Y : S) : Module.End ℂ V where
  toFun f := ⟨orbitDerivative Y f.val, orbitDerivative_mem Y f⟩
  map_add' f f' := by
    apply Subtype.ext
    funext z
    exact ((hasDerivAt_orbitDerivative Y f z).add (hasDerivAt_orbitDerivative Y f' z)).deriv
  map_smul' c f := by
    apply Subtype.ext
    funext z
    exact ((hasDerivAt_orbitDerivative Y f z).const_smul c).deriv

@[simp]
theorem harrisUnitarySmoothRealDerivative_apply (Y : S) (f : V) (z : Q) :
    (harrisUnitarySmoothRealDerivative Y f).val z =
      deriv (fun t : ℝ => (harrisUnitarySmoothRightAction n I d Δ (E (t • Y)) f).val z) 0 := rfl

def harrisUnitaryRealDerivativeLinear : S →ₗ[ℝ] Module.End ℂ V where
  toFun := harrisUnitarySmoothRealDerivative
  map_add' Y Z := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext z
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    change orbitDerivative (Y + Z) f.val (q g) =
      orbitDerivative Y f.val (q g) + orbitDerivative Z f.val (q g)
    simp only [orbitDerivative_eq, Submodule.coe_add, mul_add, map_add]
  map_smul' c Y := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext z
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    change orbitDerivative (c • Y) f.val (q g) = c • orbitDerivative Y f.val (q g)
    simp only [orbitDerivative_eq, Submodule.coe_smul, mul_smul_comm, map_smul]

/-- The commutator of two model tangents, as a model tangent. -/
private def modelBracket (Y Z : S) : S :=
  ⟨(Y : M) * Z - Z * Y, commutator_mem_harrisUnitaryLieModel Y.property Z.property⟩

private theorem realDerivative_bracket (Y Z : S) :
    harrisUnitaryRealDerivativeLinear (Δ := Δ) (modelBracket Y Z) =
      ⁅harrisUnitaryRealDerivativeLinear (Δ := Δ) Y, harrisUnitaryRealDerivativeLinear (Δ := Δ) Z⁆ := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext z
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  have hU := isOpen_chartDomain g
  have hF := contDiffOn_extension f g
  have hg := mem_chartDomain g
  have hY := orbitDerivative_eq_fieldDerivative hU hF
    (fun _ hx => (extension_eq _ hx).symm) Y
  have hZ := orbitDerivative_eq_fieldDerivative hU hF
    (fun _ hx => (extension_eq _ hx).symm) Z
  change orbitDerivative (modelBracket Y Z) f.val (q g) =
    orbitDerivative Y (orbitDerivative Z f.val) (q g) -
    orbitDerivative Z (orbitDerivative Y f.val) (q g)
  rw [orbitDerivative_eq_fieldDerivative hU (contDiffOn_fieldDerivative hU hF _) hZ Y g hg,
    orbitDerivative_eq_fieldDerivative hU (contDiffOn_fieldDerivative hU hF _) hY Z g hg,
    fieldDerivative_commutator hU hF _ _ hg, orbitDerivative_eq]
  congr 1
  simp only [modelBracket, ambientRightMul_apply, mul_sub, mul_assoc]

private def realProjection : M →ₗ[ℝ] S where
  toFun X := ⟨(2 : ℝ)⁻¹ • (X - σ X), by
    rw [mem_harrisUnitaryLieModel_iff, (σ).apply_smul, map_sub (σ).linear]
    change (2 : ℝ)⁻¹ • (σ X - σ (σ X)) = -((2 : ℝ)⁻¹ • (X - σ X))
    rw [(σ).apply_apply, ← smul_neg, neg_sub]⟩
  map_add' X Y := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • ((X + Y) - σ (X + Y)) =
      (2 : ℝ)⁻¹ • (X - σ X) + (2 : ℝ)⁻¹ • (Y - σ Y)
    rw [(σ).apply_add, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • (c • X - σ (c • X)) = c • ((2 : ℝ)⁻¹ • (X - σ X))
    rw [(σ).apply_smul, ← smul_sub, smul_comm]

private def imaginaryProjection (X : M) : S := realProjection (-Complex.I • X)

private theorem star_I : star Complex.I = -Complex.I := Complex.conj_I

private theorem projection_decomposition (X : M) :
    (realProjection (d := d) X : M) + Complex.I • (imaginaryProjection (d := d) X : M) = X := by
  have hσ : σ (-Complex.I • X) = Complex.I • σ X := by
    rw [harrisUnitaryAdjoint_smul, star_neg, star_I, neg_neg]
  change (2 : ℝ)⁻¹ • (X - σ X) +
    Complex.I • ((2 : ℝ)⁻¹ • (-Complex.I • X - σ (-Complex.I • X))) = X
  rw [hσ]
  funext i
  ext a b
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, Complex.real_smul, neg_mul]
  push_cast
  linear_combination (-(X i a b + σ X i a b) / 2) * Complex.I_sq

private theorem realProjection_coe (Y : S) : realProjection (Y : M) = Y := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • ((Y : M) - σ (Y : M)) = (Y : M)
  rw [mem_harrisUnitaryLieModel_iff.mp Y.property, sub_neg_eq_add, ← two_smul ℝ (Y : M), smul_smul]
  norm_num

private theorem imaginaryProjection_coe (Y : S) : imaginaryProjection (d := d) (Y : M) = 0 := by
  apply Subtype.ext
  have hσ : σ (-Complex.I • (Y : M)) = -Complex.I • (Y : M) := by
    rw [harrisUnitaryAdjoint_smul, mem_harrisUnitaryLieModel_iff.mp Y.property, star_neg, star_I,
      neg_neg, smul_neg, neg_smul]
  change (2 : ℝ)⁻¹ • (-Complex.I • (Y : M) - σ (-Complex.I • (Y : M))) = 0
  rw [hσ, sub_self, smul_zero]

private def complexDerivativeAux : M →ₗ[ℝ] Module.End ℂ V where
  toFun X := harrisUnitaryRealDerivativeLinear (realProjection X) + Complex.I • harrisUnitaryRealDerivativeLinear (imaginaryProjection X)
  map_add' X Y := by
    simp only [imaginaryProjection, smul_add, map_add]
    abel
  map_smul' c X := by
    change harrisUnitaryRealDerivativeLinear (realProjection (c • X)) +
      Complex.I • harrisUnitaryRealDerivativeLinear (realProjection (-Complex.I • (c • X))) =
      c • (harrisUnitaryRealDerivativeLinear (realProjection X) +
        Complex.I • harrisUnitaryRealDerivativeLinear (realProjection (-Complex.I • X)))
    rw [smul_comm (-Complex.I) c]
    simp only [map_smul, smul_add, smul_comm Complex.I c]

private theorem neg_add_I_smul {N : Type*} [AddCommGroup N] [Module ℂ N] (a b : N) :
    -a + Complex.I • b = Complex.I • (b + Complex.I • a) := by
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

private theorem complexDerivativeAux_I (X : M) :
    complexDerivativeAux (Δ := Δ) (Complex.I • X) = Complex.I • complexDerivativeAux (Δ := Δ) X := by
  change harrisUnitaryRealDerivativeLinear (realProjection (d := d) (Complex.I • X)) +
    Complex.I • harrisUnitaryRealDerivativeLinear (realProjection (d := d) (-Complex.I • (Complex.I • X))) =
    Complex.I • (harrisUnitaryRealDerivativeLinear (realProjection (d := d) X) +
      Complex.I • harrisUnitaryRealDerivativeLinear (realProjection (d := d) (-Complex.I • X)))
  have h1 : -Complex.I • (Complex.I • X) = X := by
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have h2 : Complex.I • X = -(-Complex.I • X) := by rw [neg_smul, neg_neg]
  rw [h1, h2, map_neg, map_neg]
  exact neg_add_I_smul _ _

private def complexDerivative : L →ₗ[ℂ] Module.End ℂ V where
  toFun X := complexDerivativeAux X.matrices
  map_add' X Y := by rw [HarrisUnitaryLieAlgebra.matrices_add, map_add]
  map_smul' c X := by
    change complexDerivativeAux (c • X.matrices) = c • complexDerivativeAux X.matrices
    have hc : c • X.matrices = c.re • X.matrices + c.im • (Complex.I • X.matrices) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]
      try rfl
    have hd : c • complexDerivativeAux (Δ := Δ) X.matrices =
        c.re • complexDerivativeAux X.matrices +
          c.im • (Complex.I • complexDerivativeAux X.matrices) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]
      try rfl
    rw [hc, hd, map_add, map_smul, map_smul, complexDerivativeAux_I]

private theorem complexDerivative_coe (Y : S) :
    complexDerivative (Δ := Δ) (HarrisUnitaryLieAlgebra.mk (Y : M)) = harrisUnitaryRealDerivativeLinear Y := by
  change harrisUnitaryRealDerivativeLinear (realProjection (Y : M)) +
    Complex.I • harrisUnitaryRealDerivativeLinear (imaginaryProjection (d := d) (Y : M)) = harrisUnitaryRealDerivativeLinear Y
  rw [realProjection_coe, imaginaryProjection_coe, map_zero, smul_zero, add_zero]

/-- The real Lie model spans the Harris complex matrix Lie algebra. -/
theorem harrisUnitaryLieModel_span :
    Submodule.span ℂ {X : L | X.matrices ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M)} = ⊤ := by
  apply eq_top_iff.mpr
  intro X _
  let A := realProjection (d := d) X.matrices
  let B := imaginaryProjection (d := d) X.matrices
  have he : HarrisUnitaryLieAlgebra.mk (A : M) + Complex.I • HarrisUnitaryLieAlgebra.mk (B : M) = X :=
    HarrisUnitaryLieAlgebra.ext (projection_decomposition X.matrices)
  rw [← he]
  exact Submodule.add_mem _ (Submodule.subset_span A.property)
    (Submodule.smul_mem _ _ (Submodule.subset_span B.property))

/-- A linear map into an associative algebra that preserves brackets on a spanning set preserves
all brackets. -/
private theorem map_lie_of_span {R 𝔤 B : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] [Ring B]
    [Algebra R B] (φ : 𝔤 →ₗ[R] B) {s : Set 𝔤} (hs : Submodule.span R s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ s, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) (x y : 𝔤) : φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := by
  have hx : x ∈ Submodule.span R s := by rw [hs]; exact Submodule.mem_top
  have hy : y ∈ Submodule.span R s := by rw [hs]; exact Submodule.mem_top
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy => exact h x hx y hy
  | zero_left _ _ => simp only [zero_lie, map_zero]
  | zero_right _ _ => simp only [lie_zero, map_zero]
  | add_left _ _ _ _ _ _ h₁ h₂ => simp only [add_lie, map_add, h₁, h₂]
  | add_right _ _ _ _ _ _ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂]
  | smul_left _ _ _ _ _ h => simp only [smul_lie, map_smul, h]
  | smul_right _ _ _ _ _ h => simp only [lie_smul, map_smul, h]

variable (Δ) in
/-- The genuine complexified Lie action on the smooth quotient, obtained from the matrix
exponential curves of right translation. -/
def harrisUnitarySmoothLieAction : L →ₗ⁅ℂ⁆ Module.End ℂ V :=
  { complexDerivative with
    map_lie' := fun {X Y} => by
      refine map_lie_of_span (R := ℂ) (B := Module.End ℂ V) (complexDerivative (Δ := Δ))
        (harrisUnitaryLieModel_span (d := d)) ?_ X Y
      intro X hX Y hY
      let A : S := ⟨X.matrices, hX⟩
      let B : S := ⟨Y.matrices, hY⟩
      change complexDerivative (HarrisUnitaryLieAlgebra.mk ((modelBracket A B : S) : M)) =
        ⁅complexDerivative (HarrisUnitaryLieAlgebra.mk (A : M)),
          complexDerivative (HarrisUnitaryLieAlgebra.mk (B : M))⁆
      rw [complexDerivative_coe, complexDerivative_coe, complexDerivative_coe]
      exact realDerivative_bracket A B }

/-- The action agrees with the pointwise derivative along every tangent curve in the statement. -/
theorem isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction :
    IsHarrisUnitarySmoothQuotientDifferential n I d Δ (harrisUnitarySmoothLieAction Δ) := by
  intro γ X hγ f z
  let Y : S := ⟨X.matrices, hγ.mem_lieModel⟩
  have he : harrisUnitarySmoothLieAction Δ X = harrisUnitaryRealDerivativeLinear Y :=
    complexDerivative_coe Y
  rw [he]
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  change HasDerivAt (fun t => f.val (rightTranslate Δ (γ t) (q g))) (orbitDerivative Y f.val (q g)) 0
  rw [orbitDerivative_eq]
  exact hasDerivAt_of_local_extension (isOpen_chartDomain g) (contDiffOn_extension f g)
    (fun _ hx => (extension_eq _ hx).symm) (mem_chartDomain g) hγ.1 hγ.hasDerivAt_matrix

end Langlands.Shimura
