import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup

/-! # Closed linear realizations of the Harris real centralizers -/

noncomputable section

open NumberField Algebra Topology
open Langlands.LinearLieGroup
open scoped TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

/-- The placewise matrix coordinates and multiplier give a homomorphism
from the real points into the units of the matrix product algebra. -/
def realPointMatrixUnit : G →* (M × ℝ)ˣ :=
  MulEquiv.prodUnits.symm.toMonoidHom.comp
    (((Units.map (D.realMatrixEquiv C).toMonoidHom).prodMap (MonoidHom.id ℝˣ)).comp
      ((AlgebraInvolution.baseChange σ ℝ).similitudes.subtype))

@[simp] theorem realPointMatrixUnit_val (g : G) :
    ((realPointMatrixUnit D C g : (M × ℝ)ˣ) : M × ℝ) =
      (pointMatrices D C g, (multiplier σ g : ℝ)) :=
  rfl

/-- The matrix unit homomorphism carries precisely the inherited topology of
the rational real scalar extension, with closed image. -/
theorem isClosedEmbedding_realPointMatrixUnit :
    IsClosedEmbedding (realPointMatrixUnit D C) := by
  letI : Module.Finite ℚ A := D.finite_rat
  letI : TopologicalSpace B := moduleTopology ℝ B
  letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℝ B
  let e := D.realMatrixEquiv C
  let h : Bˣ ≃ₜ Mˣ :=
    { toEquiv := (Units.mapEquiv e.toMulEquiv).toEquiv
      continuous_toFun := (IsModuleTopology.continuous_of_linearMap e.toLinearMap).units_map _
      continuous_invFun := (e.symm.toLinearMap.continuous_of_finiteDimensional).units_map _ }
  let h' := (h.prodCongr (Homeomorph.refl ℝˣ)).trans Homeomorph.prodUnits.symm
  have hg : IsClosedEmbedding (Subtype.val : G → Bˣ × ℝˣ) :=
    (AlgebraInvolution.isClosed_baseChange_similitudes σ ℝ).isClosedEmbedding_subtypeVal
  exact h'.isClosedEmbedding.comp hg

variable (H : Subgroup ↥(normOne D.rationalInvolution))

/-- The matrix unit homomorphism restricted to a subgroup on the norm-one
section. -/
def normOneSubgroupMatrixUnit : H →* (M × ℝ)ˣ :=
  (realPointMatrixUnit D C).comp ((normOne σ).subtype.comp H.subtype)

theorem isClosedEmbedding_normOneSubgroupMatrixUnit (hH : IsClosed (H : Set G₁)) :
    IsClosedEmbedding (normOneSubgroupMatrixUnit D C H) := by
  change IsClosedEmbedding ((realPointMatrixUnit D C) ∘
    ((↑) : G₁ → G) ∘ ((↑) : H → G₁))
  exact (isClosedEmbedding_realPointMatrixUnit D C).comp
    ((isClosed_normOne σ).isClosedEmbedding_subtypeVal.comp hH.isClosedEmbedding_subtypeVal)

/-- Closed subgroups on the norm-one section have their actual topological
group realized as a closed matrix unit subgroup. -/
def normOneSubgroupMatrixEquiv (hH : IsClosed (H : Set G₁)) :
    H ≃ₜ* (normOneSubgroupMatrixUnit D C H).range := by
  let f := normOneSubgroupMatrixUnit D C H
  have hf := (isClosedEmbedding_normOneSubgroupMatrixUnit D C H hH).isEmbedding
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  refine ⟨e, hf.continuous.subtype_mk _, ?_⟩
  rw [hf.continuous_iff]
  exact continuous_subtype_val.congr fun y =>
    (congrArg Subtype.val (e.apply_symm_apply y)).symm

/-- The closed matrix image carries the exponential model of its actual
Lie algebra. -/
theorem normOneSubgroupMatrix_isExpLieAlgebra (hH : IsClosed (H : Set G₁)) :
    let f := normOneSubgroupMatrixUnit D C H
    let hclosed : IsClosed (f.range : Set (M × ℝ)ˣ) :=
      (isClosedEmbedding_normOneSubgroupMatrixUnit D C H hH).isClosed_range
    IsExpLieAlgebra f.range (lieSubmodule f.range hclosed) :=
  isExpLieAlgebra_of_isClosed _
    (isClosedEmbedding_normOneSubgroupMatrixUnit D C H hH).isClosed_range

end Langlands.Shimura.KottwitzReal
