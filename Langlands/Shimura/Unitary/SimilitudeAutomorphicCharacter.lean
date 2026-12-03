import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.LevelHeckeRelativeCohomology
import Langlands.Representation.Archimedean.CharacterVectors

/-! # Central character spaces of Harris similitude automorphic forms -/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Archimedean
open HarishChandraPair LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128

private abbrev levelTensorCohomology {G K L M W : Type*} [Group G] [Group K] [LieRing L]
    [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {σG : Representation ℂ G M} (U : Subgroup G)
    (σK : Representation ℂ K M) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hK : ∀ g k, σG g * σK k = σK k * σG g)
    (hL : ∀ g x, σG g * σL x = σL x * σG g) (P : HarishChandraPair K L)
    (ξK : Representation ℂ K W) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ W) (i : ℕ) :=
  P.tensorCohomology (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) ξK ξL i

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {Z : Type*} [Group Z] (z : Z →* D.archimedeanCentralizer C) (χ : Z →* ℂˣ)
  (hz : ∀ a k, Commute (z a) k) (had : ∀ a x, (D.archimedeanPair C).ad (z a) x = x)

/-- The subspace of the actual automorphic forms on which `z` acts by `χ`. -/
abbrev automorphicCharacterForms : Submodule ℂ (D.automorphicForms C) :=
  characterVectors ((D.automorphicKAction C).comp z) χ

private theorem action_mul_comm {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {g k : G} (h : Commute g k) : ρ g * ρ k = ρ k * ρ g := by
  rw [← map_mul, ← map_mul, h.eq]

/-- The archimedean group action on the central character space of forms. -/
abbrev automorphicCharacterKAction :
    Representation ℂ (D.archimedeanCentralizer C) (D.automorphicCharacterForms C z χ) :=
  characterVectorsGroupAction _ χ (D.automorphicKAction C)
    (fun a k => action_mul_comm (D.automorphicKAction C) (hz a k))

include had in
private theorem automorphicCentralKAction_commute_lie (a : Z) (x : D.complexLieAlgebra) :
    D.automorphicKAction C (z a) * D.automorphicLie C x =
      D.automorphicLie C x * D.automorphicKAction C (z a) := by
  have h := D.automorphicKAction_automorphicLie C (z a) x
  change D.automorphicKAction C (z a) * D.automorphicLie C x =
    D.automorphicLie C ((D.archimedeanPair C).ad (z a) x) * D.automorphicKAction C (z a) at h
  rw [had] at h
  exact h

/-- The Lie algebra action on the central character space of forms. -/
abbrev automorphicCharacterLieAction :=
  characterVectorsLieAction ((D.automorphicKAction C).comp z) χ (D.automorphicLie C)
    (automorphicCentralKAction_commute_lie D C z had)

/-- The finite-adelic right action on the central character space of forms. -/
abbrev automorphicCharacterFiniteAction :
    Representation ℂ D.rationalInvolution.FiniteAdelicPoints (D.automorphicCharacterForms C z χ) :=
  characterVectorsGroupAction _ χ (D.automorphicFiniteAction C)
    (fun a h => (D.automorphicFiniteAction_automorphicKAction C h (z a)).symm)

local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "ρA" => D.automorphicCharacterKAction C z χ hz
local notation "πA" => D.automorphicCharacterLieAction C z χ had
local notation "σA" => D.automorphicCharacterFiniteAction C z χ

theorem automorphicCharacterFiniteAction_commute_k
    (h : D.rationalInvolution.FiniteAdelicPoints) (k : D.archimedeanCentralizer C) :
    σA h * ρA k = ρA k * σA h := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (LinearMap.congr_fun (D.automorphicFiniteAction_automorphicKAction C h k) v.1)

theorem automorphicCharacterFiniteAction_commute_lie
    (h : D.rationalInvolution.FiniteAdelicPoints) (x : D.complexLieAlgebra) :
    σA h * πA x = πA x * σA h := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (LinearMap.congr_fun (D.automorphicFiniteAction_automorphicLie C h x) v.1)

section Coefficients

variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type*} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- The space of coefficient vectors with the specified central character. -/
abbrev coefficientCharacterVectors : Submodule ℂ (ℂ ⊗[K] W) :=
  characterVectors ((D.coefficientKRepresentation C ρ).comp z) χ

/-- The restriction of the coefficient group action to its character space. -/
abbrev coefficientCharacterKAction : Representation ℂ (D.archimedeanCentralizer C)
    (D.coefficientCharacterVectors C z χ ρ) :=
  characterVectorsGroupAction _ χ (D.coefficientKRepresentation C ρ)
    (fun a k => action_mul_comm (D.coefficientKRepresentation C ρ) (hz a k))

include had in
theorem coefficientCentralKAction_commute_lie (a : Z) (x : D.complexLieAlgebra) :
    D.coefficientKRepresentation C ρ (z a) * D.coefficientLie ρ x =
      D.coefficientLie ρ x * D.coefficientKRepresentation C ρ (z a) := by
  apply LinearMap.ext
  intro y
  have h := D.coefficientKRepresentation_coefficientLie C ρ (z a) x y
  rw [had] at h
  exact h

/-- The restriction of the coefficient Lie algebra action to its character space. -/
abbrev coefficientCharacterLieAction :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (D.coefficientCharacterVectors C z χ ρ) :=
  characterVectorsLieAction _ χ (D.coefficientLie ρ)
    (coefficientCentralKAction_commute_lie D C z had ρ)

end Coefficients

variable (U : Subgroup D.rationalInvolution.FiniteAdelicPoints)

set_option maxHeartbeats 1200000 in
/-- The archimedean group action on level-fixed automorphic forms of character `χ`. -/
abbrev automorphicCharacterLevelKAction :=
  fixedLevelGroupAction (W := Aχ) (σG := σA) U ρA
    (automorphicCharacterFiniteAction_commute_k D C z χ hz)

/-- The Lie algebra action on level-fixed automorphic forms of character `χ`. -/
abbrev automorphicCharacterLevelLieAction :=
  fixedLevelLieAction (W := Aχ) (L := D.complexLieAlgebra) (σG := σA) U πA
    (automorphicCharacterFiniteAction_commute_lie D C z χ had)

section LevelCohomology

variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type*} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "ρW" => D.coefficientCharacterKAction C z (χ⁻¹) hz ρ
local notation "πW" => D.coefficientCharacterLieAction C z (χ⁻¹) had ρ

set_option maxHeartbeats 1200000 in
/-- The relative cohomology of the central character automorphic forms fixed at `U`, with the
coefficient module of inverse central character. -/
abbrev automorphicCharacterLevelCohomology (i : ℕ) :=
  levelTensorCohomology (M := Aχ) (L := D.complexLieAlgebra) (σG := σA) U ρA πA
    (automorphicCharacterFiniteAction_commute_k D C z χ hz)
    (automorphicCharacterFiniteAction_commute_lie D C z χ had) (D.archimedeanPair C) ρW πW i

set_option maxHeartbeats 1200000 in
/-- The Hecke action on the relative cohomology of a fixed-character level. -/
@[instance_reducible]
def automorphicCharacterLevelCohomologyModule (i : ℕ) :=
  fixedLevelTensorCohomologyModule (W := Aχ) (L := D.complexLieAlgebra) (σG := σA) U ρA πA
    (automorphicCharacterFiniteAction_commute_k D C z χ hz)
    (automorphicCharacterFiniteAction_commute_lie D C z χ had) (D.archimedeanPair C) ρW πW i

end LevelCohomology

end Langlands.Shimura.CentralSimpleUnitaryData
