import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.IwasawaHeightFlow

/-! # Contraction by the inverse regular trace form -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

local notation "𝔤" => R.lieAlgebra
local notation "B" => R.lieAlgebraTraceForm

theorem regularTrace_nondegenerate : (B).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  by_contra hn
  exact (R.lieAlgebraTraceForm_daggerLie_pos hn).ne' (hX (R.daggerLie X))

theorem lieAlgebraTraceForm_comm (X Y : 𝔤) : B X Y = B Y X := by
  rw [lieAlgebraTraceForm_apply, lieAlgebraTraceForm_apply]
  exact traceForm_comm (X : 𝔸) (Y : 𝔸)

theorem lieAlgebraTraceForm_adjoint_adjoint (g : G) (X Y : 𝔤) :
    B (R.adjoint g X) (R.adjoint g Y) = B X Y := by
  rw [lieAlgebraTraceForm_apply, lieAlgebraTraceForm_apply]
  exact R.traceForm_adjoint_adjoint g X Y

abbrev regularTraceBasis := Module.finBasis ℝ R.lieAlgebra

/-- Coordinate duals with respect to the regular trace pairing on the real Lie algebra. -/
def regularTraceDual (i : Fin (Module.finrank ℝ R.lieAlgebra)) : 𝔤 :=
  ((B).toDual R.regularTrace_nondegenerate).symm (R.regularTraceBasis.coord i)

local notation "X₀" => R.regularTraceBasis
local notation "Y₀" => R.regularTraceDual

theorem regularTraceDual_spec (i : Fin (Module.finrank ℝ R.lieAlgebra)) (Z : 𝔤) :
    B (Y₀ i) Z = R.regularTraceBasis.repr Z i := by
  let e := (B).toDual R.regularTrace_nondegenerate
  calc
    _ = e (e.symm (R.regularTraceBasis.coord i)) Z :=
      (LinearMap.BilinForm.toDual_def R.regularTrace_nondegenerate).symm
    _ = _ := LinearMap.congr_fun (e.apply_symm_apply _) Z

theorem sum_regularTraceBasis (Z : 𝔤) : ∑ i, B (Y₀ i) Z • X₀ i = Z := by
  simp only [regularTraceDual_spec]
  exact R.regularTraceBasis.sum_repr Z

theorem sum_regularTraceDual (Z : 𝔤) : ∑ i, B (X₀ i) Z • Y₀ i = Z := by
  apply ((B).toDual R.regularTrace_nondegenerate).injective
  apply LinearMap.ext
  intro W
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def]
  rw [map_sum, LinearMap.sum_apply]
  calc
    _ = B (∑ i, B (Y₀ i) W • X₀ i) Z := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    _ = _ := by rw [sum_regularTraceBasis, lieAlgebraTraceForm_comm]

section Bilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] V)

/-- Contraction of a bilinear map by the inverse trace pairing. -/
def traceContraction : V := ∑ i, F (X₀ i) (Y₀ i)

private theorem expand_sum {ι : Type*} [Fintype ι] (x y : ι → 𝔤) :
    ∑ k, F (x k) (y k) = ∑ i, F (X₀ i) (∑ k, B (x k) (Y₀ i) • y k) := by
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    F (x k) (y k) = F (∑ i, B (Y₀ i) (x k) • X₀ i) (y k) := by rw [sum_regularTraceBasis]
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, lieAlgebraTraceForm_comm]

/-- Any finite resolution of the identity for the trace pairing gives the same contraction. -/
theorem traceContraction_eq_sum {ι : Type*} [Fintype ι] (x y : ι → 𝔤)
    (h : ∀ Z : 𝔤, ∑ k, B (x k) Z • y k = Z) :
    R.traceContraction F = ∑ k, F (x k) (y k) := by
  rw [R.expand_sum F x y]
  simp only [h, traceContraction]

theorem traceContraction_flip : R.traceContraction F.flip = R.traceContraction F :=
  (R.traceContraction_eq_sum F Y₀ X₀ R.sum_regularTraceBasis).symm

theorem traceContraction_adjoint (g : G) :
    ∑ i, F (R.adjoint g (X₀ i)) (R.adjoint g (Y₀ i)) = R.traceContraction F := by
  symm
  apply R.traceContraction_eq_sum F (R.adjoint g ∘ X₀) (R.adjoint g ∘ Y₀)
  intro Z
  obtain ⟨W, rfl⟩ := (R.adjoint g).surjective Z
  simp only [Function.comp_apply, R.lieAlgebraTraceForm_adjoint_adjoint]
  simpa only [map_sum, map_smul] using congrArg (R.adjoint g) (R.sum_regularTraceDual W)

theorem traceContraction_lie (Z : 𝔤) :
    ∑ i, (F ⁅Z, X₀ i⁆ (Y₀ i) + F (X₀ i) ⁅Z, Y₀ i⁆) = 0 := by
  rw [Finset.sum_add_distrib, R.expand_sum F (fun i => ⁅Z, X₀ i⁆) Y₀]
  simp only [lieAlgebraTraceForm_lie_left, neg_smul, Finset.sum_neg_distrib,
    sum_regularTraceDual, map_neg, neg_add_cancel]

end Bilinear

section Operators

variable {A : Type*} [Ring A] [Algebra ℝ A] (D : R.lieAlgebra →ₗ[ℝ] A)

/-- The regular trace Casimir evaluated by a real linear map into an associative algebra. -/
def traceCasimirOperator : A :=
  R.traceContraction ((LinearMap.mul ℝ A).compl₁₂ D D)

theorem traceCasimirOperator_eq_sum :
    R.traceCasimirOperator D = ∑ i, D (X₀ i) * D (Y₀ i) := rfl

theorem traceCasimirOperator_adjoint (g : G) :
    ∑ i, D (R.adjoint g (X₀ i)) * D (R.adjoint g (Y₀ i)) = R.traceCasimirOperator D :=
  R.traceContraction_adjoint ((LinearMap.mul ℝ A).compl₁₂ D D) g

theorem traceCasimirOperator_commute (hD : ∀ X Y, D ⁅X, Y⁆ = D X * D Y - D Y * D X)
    (Z : 𝔤) : Commute (D Z) (R.traceCasimirOperator D) := by
  apply sub_eq_zero.mp
  rw [traceCasimirOperator_eq_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (R.traceContraction_lie ((LinearMap.mul ℝ A).compl₁₂ D D) Z)
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = D ⁅Z, X₀ i⁆ * D (Y₀ i) + D (X₀ i) * D ⁅Z, Y₀ i⁆
  simp only [hD, sub_mul, mul_sub, mul_assoc]
  abel

end Operators

end Langlands.RealReductive.RealReductiveGroup
