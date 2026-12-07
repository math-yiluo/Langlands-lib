import Langlands.Shimura.Satake.ChartUnipotentCayleyStatement
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # Height decomposition for skew upper triangular matrices -/

noncomputable section

open NumberField IsDedekindDomain Langlands.Global.AdelicFunctoriality
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ
local notation "Matrices" => MatrixProduct K p n

variable (c : UnramifiedChart σ p n)

/-- The chart's transported involution, viewed as a rational local linear map. -/
def chartInvolutionLinear : Matrices →ₗ[F] Matrices where
  toFun := transportedInvolution σ c.charts
  map_add' X Y := by simp only [transportedInvolution, map_add]
  map_smul' r X := by
    have hr : chartEquiv c.charts (algebraMap F (F ⊗[ℚ] A) r) = algebraMap F Matrices r := by
      funext w
      exact chartEquiv_algebraMap c.charts r w
    simp only [RingHom.id_apply, Algebra.smul_def, ← hr, transportedInvolution,
      map_mul, RingEquiv.symm_apply_apply, AlgebraInvolution.apply_mul,
      AlgebraInvolution.apply_algebraMap]
    rw [hr]
    exact (Algebra.commutes r _).symm

variable {c}

/-- Project onto entries of height `d.val + 1`. -/
def chartHeightProject (d : Fin n) : Matrices →ₗ[F] Matrices where
  toFun X w i j := if j.val = i.val + d.val + 1 then X w i j else 0
  map_add' X Y := by
    funext w i j
    change (if j.val = i.val + d.val + 1 then X w i j + Y w i j else 0) =
      (if j.val = i.val + d.val + 1 then X w i j else 0) +
        (if j.val = i.val + d.val + 1 then Y w i j else 0)
    split <;> simp_all
  map_smul' r X := by
    funext w i j
    change (if j.val = i.val + d.val + 1 then r • X w i j else 0) =
      r • (if j.val = i.val + d.val + 1 then X w i j else 0)
    split <;> simp_all

@[simp]
theorem chartHeightProject_apply (d : Fin n) (X : Matrices) (w : FinitePlacesAbove K p)
    (i j : Fin n) :
    chartHeightProject d X w i j = if j.val = i.val + d.val + 1 then X w i j else 0 := rfl

/-- Matrices supported on the entries of a single positive height. -/
def chartHeightBlock (d : Fin n) : Submodule F Matrices where
  carrier := {X | ∀ w i j, j.val ≠ i.val + d.val + 1 → X w i j = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' {X Y} hX hY := fun w i j h => by simp [hX w i j h, hY w i j h]
  smul_mem' r X hX := fun w i j h => by simp [hX w i j h]

/-- The subspace of the height block on which the involution acts by `-1`. -/
def chartSkewHeight (c : UnramifiedChart σ p n) (d : Fin n) : Submodule F Matrices :=
  chartHeightBlock d ⊓ LinearMap.ker (chartInvolutionLinear c + LinearMap.id)

theorem mem_chartSkewHeight (d : Fin n) (X : Matrices) :
    X ∈ chartSkewHeight c d ↔
      (∀ w i j, j.val ≠ i.val + d.val + 1 → X w i j = 0) ∧
      transportedInvolution σ c.charts X = -X := by
  simp only [chartSkewHeight, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  rfl

/-- Projection to positive heights gives product coordinates for the skew matrices.
Equality in the heights below `d.val + 1` is equivalent to a difference of depth `d.val + 1`. -/
def ChartSkewHeightStatement [IsScalarTower E K A] (c : UnramifiedChart σ p n) : Prop :=
  ∃ e : ChartSkewUpper c ≃ₜ (∀ d : Fin n, chartSkewHeight c d),
    (∀ X d, (e X d : Matrices) = chartHeightProject d X.1) ∧
    ∀ (X Y : ChartSkewUpper c) (d : Fin n), (∀ k : Fin n, k < d → e X k = e Y k) ↔
      MatrixDepth (d.val + 1) (X.1 - Y.1)

end Langlands.Shimura.KottwitzUnramified.Satake
