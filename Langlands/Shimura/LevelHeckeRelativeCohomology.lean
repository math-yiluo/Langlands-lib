import Langlands.Representation.Archimedean.RelativeCohomologyOccurrence
import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients
import Langlands.Shimura.LevelHeckeAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Relative cohomology and fixed-level Hecke actions -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G K L V W Z E : Type*} [Group G] [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G W} (U : Subgroup G)

/-- An endomorphism commuting with the group action is an intertwiner. -/
private def commutingIntertwiner (f : Module.End ℂ W) (hf : ∀ g, σG g * f = f * σG g) :
    σG.IntertwiningMap σG :=
  ⟨f, fun g => (hf g).symm⟩

variable (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g)
  (hL : ∀ g x, σG g * σL x = σL x * σG g)

/-- The archimedean group acts on the fixed vectors of a commuting finite action. -/
def fixedLevelGroupAction : Representation ℂ K (fixedVectors σG U) where
  toFun k := fixedVectorsMap (commutingIntertwiner (σK k) (fun g => hK g k)) U
  map_one' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change σK 1 w.1 = w.1
    rw [map_one]
    rfl
  map_mul' k k' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change σK (k * k') w.1 = σK k (σK k' w.1)
    rw [map_mul]
    rfl

/-- The Lie algebra acts on the fixed vectors of a commuting finite action. -/
def fixedLevelLieAction : L →ₗ⁅ℂ⁆ Module.End ℂ (fixedVectors σG U) where
  toFun x := fixedVectorsMap (commutingIntertwiner (σL x) (fun g => hL g x)) U
  map_add' x y := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change σL (x + y) w.1 = σL x w.1 + σL y w.1
    rw [map_add, LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change σL (c • x) w.1 = c • σL x w.1
    rw [map_smul, LinearMap.smul_apply]
  map_lie' {x y} := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change σL ⁅x, y⁆ w.1 = σL x (σL y w.1) - σL y (σL x w.1)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply]
    rfl

/-- The level Hecke algebra acts by coefficient intertwiners on the fixed vectors. -/
theorem hecke_mem_coefficientIntertwiners (t : LevelHeckeAlgebra ℂ U) :
    Algebra.lsmul ℂ ℂ (fixedVectors σG U) t ∈
      coefficientIntertwiners (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
        (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) := by
  apply mem_coefficientIntertwiners.mpr
  constructor
  · intro k w
    exact (fixedVectorsMap_heckeAct (commutingIntertwiner (σK k) (fun g => hK g k)) U U t w).symm
  · intro x w
    exact (fixedVectorsMap_heckeAct (commutingIntertwiner (σL x) (fun g => hL g x)) U U t w).symm

variable {ρG : Representation ℂ G Z}
  {ρK : Representation ℂ K V} {ρL : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  (Ψ : V ⊗[ℂ] Z →ₗ[ℂ] W)
  (hΨG : ∀ g v z, Ψ (v ⊗ₜ (ρG g z)) = σG g (Ψ (v ⊗ₜ z)))
  (hΨK : ∀ k v z, Ψ ((ρK k v) ⊗ₜ z) = σK k (Ψ (v ⊗ₜ z)))
  (hΨL : ∀ x v z, Ψ ((ρL x v) ⊗ₜ z) = σL x (Ψ (v ⊗ₜ z)))

private def tensorEvaluation (z : fixedVectors ρG U) :
    coefficientIntertwiners ρK ρL (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) :=
  ⟨(Ψ.comp ((TensorProduct.mk ℂ V Z).flip z.1)).codRestrict (fixedVectors σG U) (by
    intro v g
    change σG (g : G) (Ψ (v ⊗ₜ z.1)) = Ψ (v ⊗ₜ z.1)
    rw [← hΨG, show ρG (g : G) z.1 = z.1 from z.2 g]),
    mem_coefficientIntertwiners.mpr
      ⟨fun k v => Subtype.ext (hΨK k v z.1), fun x v => Subtype.ext (hΨL x v z.1)⟩⟩

/-- Evaluation of an equivariant tensor embedding on fixed finite vectors. -/
def fixedLevelTensorEvaluation : fixedVectors ρG U →ₗ[ℂ]
    coefficientIntertwiners ρK ρL (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) where
  toFun := tensorEvaluation U σK σL hK hL
    (Ψ := Ψ) (hΨG := hΨG) (hΨK := hΨK) (hΨL := hΨL)
  map_add' z z' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Ψ (v ⊗ₜ (z.1 + z'.1)) = Ψ (v ⊗ₜ z.1) + Ψ (v ⊗ₜ z'.1)
    rw [TensorProduct.tmul_add, map_add]
  map_smul' c z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Ψ (v ⊗ₜ (c • z.1)) = c • Ψ (v ⊗ₜ z.1)
    rw [TensorProduct.tmul_smul, map_smul]

@[simp] theorem fixedLevelTensorEvaluation_coe (z : fixedVectors ρG U) (v : V) :
    ((fixedLevelTensorEvaluation U σK σL hK hL Ψ hΨG hΨK hΨL z).1 v : W) = Ψ (v ⊗ₜ z.1) :=
  rfl

/-- Evaluation at a nonzero fixed vector preserves injectivity of the tensor embedding. -/
theorem fixedLevelTensorEvaluation_injective (hΨ : Function.Injective Ψ)
    {z : fixedVectors ρG U} (hz : z ≠ 0) :
    Function.Injective (fixedLevelTensorEvaluation U σK σL hK hL Ψ hΨG hΨK hΨL z).1 := by
  have hz' : z.1 ≠ 0 := fun h => hz (Subtype.ext h)
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one ℂ hz'
  intro v v' hv
  have h : v ⊗ₜ[ℂ] z.1 = v' ⊗ₜ[ℂ] z.1 := hΨ (congrArg Subtype.val hv)
  simpa only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hd, one_smul] using
    congrArg (fun t => TensorProduct.rid ℂ V (d.lTensor V t)) h

/-- Evaluation intertwines the Hecke actions on the finite arguments and the fixed target. -/
theorem fixedLevelTensorEvaluation_hecke (t : LevelHeckeAlgebra ℂ U)
    (z : fixedVectors ρG U) (v : V) :
    (fixedLevelTensorEvaluation U σK σL hK hL Ψ hΨG hΨK hΨL (t • z)).1 v =
      t • (fixedLevelTensorEvaluation U σK σL hK hL Ψ hΨG hΨK hΨL z).1 v := by
  let e : ρG.IntertwiningMap σG :=
    ⟨Ψ.comp (TensorProduct.mk ℂ V Z v), fun g => LinearMap.ext (hΨG g v)⟩
  exact fixedVectorsMap_heckeAct e U U t z

variable (P : HarishChandraPair K L)
  (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- The Hecke action induced on relative cohomology by the fixed-level coefficient action. -/
@[instance_reducible]
def fixedLevelTensorCohomologyModule (q : ℕ) :
    Module (LevelHeckeAlgebra ℂ U)
      (P.tensorCohomology (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) ξK ξL q) :=
  P.cohomologyModule (tensorRight_lsmul_mem_coefficientIntertwiners ξK ξL
    (hecke_mem_coefficientIntertwiners U σK σL hK hL)) q

/-- A split evaluation contributes a nonzero Hecke map to the relative cohomology
of fixed-level coefficients after tensoring by a coefficient representation. -/
theorem nontrivial_fixedLevelTensorCohomologyHom_of_split_eval (q : ℕ)
    [Nontrivial (P.tensorCohomology ρK ρL ξK ξL q)]
    (z : fixedVectors ρG U)
    (b : coefficientIntertwiners (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) ρK ρL)
    (hb : b.1.comp (fixedLevelTensorEvaluation U σK σL hK hL Ψ hΨG hΨK hΨL z).1 = LinearMap.id) :
    letI := fixedLevelTensorCohomologyModule U σK σL hK hL P ξK ξL q
    Nontrivial (fixedVectors ρG U →ₗ[LevelHeckeAlgebra ℂ U]
      P.tensorCohomology (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) ξK ξL q) := by
  let a := fixedLevelTensorEvaluation U σK σL hK hL Ψ hΨG hΨK hΨL
  let aTensor := (tensorRightCoefficientIntertwiners ξK ξL).comp a
  refine P.nontrivial_cohomologyHom_of_split_eval _ aTensor ?_ q z
    (tensorRightCoefficientIntertwiners ξK ξL b) (tensorRightCoefficientIntertwiners_retraction
      ξK ξL (a z) b hb)
  intro t u
  let f := (aTensor (t • u)).1
  let g := (Algebra.lsmul ℂ ℂ (fixedVectors σG U ⊗[ℂ] E) t).comp (aTensor u).1
  change ∀ y, f y = g y
  apply LinearMap.congr_fun
  apply TensorProduct.ext'
  intro v e
  change (tensorRightCoefficientIntertwiners ξK ξL (a (t • u))).1 (v ⊗ₜ e) =
    t • (tensorRightCoefficientIntertwiners ξK ξL (a u)).1 (v ⊗ₜ e)
  rw [tensorRightCoefficientIntertwiners_apply_tmul, tensorRightCoefficientIntertwiners_apply_tmul,
    TensorProduct.smul_tmul', fixedLevelTensorEvaluation_hecke]

end Langlands.Shimura.LevelHecke
