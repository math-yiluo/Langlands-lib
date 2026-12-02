import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions

/-!
# The pair `(𝔤, K_∞)` of the Harris similitude group

Let `GG` be the similitude group of `σ = D.rationalInvolution` for
`D : CentralSimpleUnitaryData E K A n`, with Harris charts `C`. The module
`Langlands.Shimura.Unitary.SimilitudeArchimedean` defines its real Lie algebra
`𝔤 = D.realLieAlgebra = {X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1}`, the complexification
`𝔤_ℂ = D.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`, the group `K_∞ = D.archimedeanCentralizer C` (the
centralizer in `GG(ℝ)` of Kottwitz's `h₀(ℂ)`), its Lie algebra `𝔨` and `𝔨_ℂ`, and the
exponential map `D.pointsExp C : 𝔤 → GG(ℝ)`. This module packages these data as pair data
`D.archimedeanPair C : HarishChandraPair K_∞ 𝔤_ℂ` in the sense of the module
`Langlands.Representation.Archimedean.HarishChandraPair`:

* `archimedeanAdjoint`: the action `Ad(k) ⊗ 1` of `K_∞` on `𝔤_ℂ`, a representation of `K_∞`
  by Lie algebra automorphisms;
* `realAdjoint_mem_archimedeanCentralizerLie` and
  `complexAdjoint_mem_complexArchimedeanCentralizerLie`: `Ad(k)` preserves `𝔨` and `𝔨_ℂ`
  for `k ∈ K_∞`;
* `archimedeanTangent`: the tangent relation, the genuine one: a curve `γ` in `K_∞` with
  `γ(0) = 1` has tangent vector `1 ⊗ X` (`X ∈ 𝔤`) if, as a curve in `ℝ ⊗_ℚ A`, it has
  derivative `X` at `0`, tested against every real linear functional;
* `archimedeanTangent_archimedeanOneParameter`: for `X ∈ 𝔨`, the one-parameter subgroup
  `t ↦ exp(tX)` of `K_∞` has tangent vector `1 ⊗ X`, so the tangent vectors include
  `1 ⊗ 𝔨`, which spans `𝔨_ℂ`;
* `archimedeanPair`: the pair data, with real form `1 ⊗ 𝔤 ⊆ 𝔤_ℂ`.

The group `K_∞` carries the subspace topology of the Library's topology on
`σ.Points ℝ`, which is the topology `IsGKModule` uses. The module does not prove the
properties listed in `HarishChandraPair.IsCompatible`. See `SimilitudeHarishChandraPair.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Archimedean

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### The adjoint action of `K_∞` on `𝔤_ℂ` -/

omit [IsScalarTower E K A] in
/-- `Ad(1) ⊗ 1` is the identity of `𝔤_ℂ`. -/
theorem complexAdjoint_one (x : D.complexLieAlgebra) :
    D.complexAdjoint 1 x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul z X => rw [complexAdjoint_tmul, _root_.map_one, Module.End.one_apply]

omit [IsScalarTower E K A] in
/-- `Ad(k k') ⊗ 1 = (Ad(k) ⊗ 1) ∘ (Ad(k') ⊗ 1)` on `𝔤_ℂ`. -/
theorem complexAdjoint_mul (k k' : D.rationalInvolution.Points ℝ) (x : D.complexLieAlgebra) :
    D.complexAdjoint (k * k') x = D.complexAdjoint k (D.complexAdjoint k' x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul z X => rw [complexAdjoint_tmul, complexAdjoint_tmul, complexAdjoint_tmul,
      _root_.map_mul, Module.End.mul_apply]

/-- The adjoint action `Ad(k) ⊗ 1` of `K_∞` on `𝔤_ℂ`. -/
def archimedeanAdjoint :
    Representation ℂ (D.archimedeanCentralizer C) D.complexLieAlgebra where
  toFun k := (D.complexAdjoint (k : D.rationalInvolution.Points ℝ) :
    D.complexLieAlgebra →ₗ[ℂ] D.complexLieAlgebra)
  map_one' := LinearMap.ext fun x => D.complexAdjoint_one x
  map_mul' _ _ := LinearMap.ext fun x => D.complexAdjoint_mul _ _ x

@[simp] theorem archimedeanAdjoint_apply (k : D.archimedeanCentralizer C)
    (x : D.complexLieAlgebra) :
    D.archimedeanAdjoint C k x = D.complexAdjoint (k : D.rationalInvolution.Points ℝ) x :=
  rfl

/-- `Ad(k)` preserves `𝔨` for `k ∈ K_∞`. -/
theorem realAdjoint_mem_archimedeanCentralizerLie {k : D.rationalInvolution.Points ℝ}
    (hk : k ∈ D.archimedeanCentralizer C) {X : D.realLieAlgebra}
    (hX : X ∈ D.archimedeanCentralizerLie C) :
    D.realAdjoint k X ∈ D.archimedeanCentralizerLie C := by
  intro z
  have hk' := (D.mem_archimedeanCentralizer_iff C k).mp hk z
  have hkinv : (((k.1.1)⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) * D.kottwitzRealHom C z =
      D.kottwitzRealHom C z * (((k.1.1)⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) := by
    have hc : Commute ((k.1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) (D.kottwitzRealHom C z) := hk'
    exact (Commute.units_inv_left hc).eq
  change (k.1.1 : ℝ ⊗[ℚ] A) * X * (((k.1.1)⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) * _ =
    _ * ((k.1.1 : ℝ ⊗[ℚ] A) * X * (((k.1.1)⁻¹ : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A))
  rw [mul_assoc, hkinv, ← mul_assoc, mul_assoc (k.1.1 : ℝ ⊗[ℚ] A), hX z, ← mul_assoc, hk']
  simp only [mul_assoc]

/-- `Ad(k) ⊗ 1` preserves `𝔨_ℂ` for `k ∈ K_∞`. -/
theorem complexAdjoint_mem_complexArchimedeanCentralizerLie {k : D.rationalInvolution.Points ℝ}
    (hk : k ∈ D.archimedeanCentralizer C) {x : D.complexLieAlgebra}
    (hx : x ∈ D.complexArchimedeanCentralizerLie C) :
    D.complexAdjoint k x ∈ D.complexArchimedeanCentralizerLie C := by
  have hle : D.complexArchimedeanCentralizerLie C ≤
      (D.complexArchimedeanCentralizerLie C).comap (D.complexAdjoint k) := by
    rw [complexArchimedeanCentralizerLie, LieSubalgebra.lieSpan_le]
    rintro _ ⟨X, rfl⟩
    rw [SetLike.mem_coe, LieSubalgebra.mem_comap, complexAdjoint_tmul]
    exact LieSubalgebra.subset_lieSpan
      ⟨⟨D.realAdjoint k X, D.realAdjoint_mem_archimedeanCentralizerLie C hk X.2⟩, rfl⟩
  exact hle hx

/-! ### Tangent curves in `K_∞` -/

/-- **The tangent relation of `K_∞`**: the curve `γ : ℝ → K_∞` passes through `1` at `0` and,
as a curve in `ℝ ⊗_ℚ A`, has derivative `X ∈ 𝔤` at `0` (every real linear functional `ℓ`
gives `d/dt ℓ(γ(t))|_{t = 0} = ℓ(X)`), and `x = 1 ⊗ X ∈ 𝔤_ℂ`. Here `γ(t)` is read through
its algebra coordinate `Points.realElement`; the multiplier coordinate is determined by it.
When `A` is finite-dimensional over `ℚ`, as it is for `D` (`D.finite_rat`), testing against
every functional is the same as differentiability of `γ` at `0` with derivative `X` in the
finite-dimensional real vector space `ℝ ⊗_ℚ A`. -/
def archimedeanTangent (γ : ℝ → D.archimedeanCentralizer C) (x : D.complexLieAlgebra) : Prop :=
  γ 0 = 1 ∧ ∃ X : D.realLieAlgebra, x = (1 : ℂ) ⊗ₜ[ℝ] X ∧
    ∀ ℓ : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ,
      HasDerivAt (fun t => ℓ (γ t : D.rationalInvolution.Points ℝ).realElement) (ℓ X) 0

omit [NumberField E] [IsScalarTower E K A] [IsScalarTower ℚ E A] in
include D in
/-- `ℝ → ℝ ⊗_ℚ A` is injective: `A` is simple (`D.simple`), so `ℚ → A` is injective, and
tensoring with `ℝ` over the field `ℚ` preserves injectivity. -/
theorem injective_algebraMap_real : Function.Injective (algebraMap ℝ (ℝ ⊗[ℚ] A)) := by
  have : IsSimpleRing A := D.simple
  exact Algebra.TensorProduct.includeLeft_injective (S := ℝ) (algebraMap ℚ A).injective

/-- `exp(0) = 1` in `GG(ℝ)`. -/
theorem pointsExp_zero : D.pointsExp C 0 = 1 := by
  have h0 : AlgebraInvolution.lieScalar (0 : D.realLieAlgebra).2 = 0 := by
    refine similitudeLieAlgebra_scalar_unique D.injective_algebraMap_real
      (add_apply_eq_lieScalar (0 : D.realLieAlgebra).2) ?_
    change (0 : ℝ ⊗[ℚ] A) + D.rationalInvolution.baseChange ℝ 0 = _
    rw [AlgebraInvolution.apply_zero, add_zero, _root_.map_zero]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact D.realExp_zero C
  · apply Units.ext
    change Real.exp _ = 1
    rw [h0, Real.exp_zero]

/-- `t X ∈ 𝔨` for `X ∈ 𝔨`. -/
theorem smul_mem_archimedeanCentralizerLie (t : ℝ) {X : D.realLieAlgebra}
    (hX : X ∈ D.archimedeanCentralizerLie C) :
    t • X ∈ D.archimedeanCentralizerLie C := by
  intro z
  change (t • (X : ℝ ⊗[ℚ] A)) * _ = _ * (t • (X : ℝ ⊗[ℚ] A))
  rw [smul_mul_assoc, mul_smul_comm, hX z]

/-- The one-parameter subgroup `t ↦ exp(tX)` of `K_∞`, for `X ∈ 𝔨`. -/
def archimedeanOneParameter {X : D.realLieAlgebra} (hX : X ∈ D.archimedeanCentralizerLie C)
    (t : ℝ) : D.archimedeanCentralizer C :=
  ⟨D.pointsExp C (t • X), D.pointsExp_mem_archimedeanCentralizer C
    (D.smul_mem_archimedeanCentralizerLie C t hX)⟩

/-- For `X ∈ 𝔨`, the one-parameter subgroup `t ↦ exp(tX)` of `K_∞` is a tangent curve with
tangent vector `1 ⊗ X`. In particular every element of `1 ⊗ 𝔨` is a tangent vector, and these
generate `𝔨_ℂ` as a complex Lie algebra. -/
theorem archimedeanTangent_archimedeanOneParameter {X : D.realLieAlgebra}
    (hX : X ∈ D.archimedeanCentralizerLie C) :
    D.archimedeanTangent C (D.archimedeanOneParameter C hX) ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  refine ⟨?_, X, rfl, fun ℓ => ?_⟩
  · apply Subtype.ext
    change D.pointsExp C ((0 : ℝ) • X) = 1
    rw [zero_smul, pointsExp_zero]
  · exact D.hasDerivAt_realExp_smul C (X : ℝ ⊗[ℚ] A) ℓ

/-! ### The pair -/

/-- **The pair `(𝔤, K_∞)`** of the Harris similitude group: `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`, the group
`K_∞`, the subalgebra `𝔨_ℂ`, the real form `𝔤 = 1 ⊗ 𝔤 ⊆ 𝔤_ℂ`, the adjoint action
`Ad(k) ⊗ 1` and the tangent relation `archimedeanTangent`. -/
def archimedeanPair : HarishChandraPair (D.archimedeanCentralizer C) D.complexLieAlgebra where
  kAlgebra := D.complexArchimedeanCentralizerLie C
  realForm := Set.range fun X : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X
  ad := D.archimedeanAdjoint C
  ad_lie k X Y := (D.complexAdjoint (k : D.rationalInvolution.Points ℝ)).map_lie X Y
  ad_mem_kAlgebra k _ hX := D.complexAdjoint_mem_complexArchimedeanCentralizerLie C k.2 hX
  IsTangent := D.archimedeanTangent C

end CentralSimpleUnitaryData

end Langlands.Shimura
