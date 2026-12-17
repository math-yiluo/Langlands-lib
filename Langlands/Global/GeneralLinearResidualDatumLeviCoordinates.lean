import Langlands.Global.GeneralLinearResidualDatumLeviKernel
import Langlands.Global.GeneralLinearResidualCoefficientTensor
import Langlands.Global.GeneralLinearResidualDatumPermutedSection
import Langlands.Global.GeneralLinearResidualBlockSwapScheme
import Langlands.Global.AdelicBlockLeviNormOneProduct

/-! # Coordinates of the Weyl map on one varying Levi block -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicBlockParabolic AdelicBlockScalarSections PrimitiveAdelicHeight
open Langlands.GeneralLinear (BlockShape)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

section Blocks
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
local notation "M₀" => StandardParabolicFamily.M (fam) (blockIndex F n B)

/-- The standard Levi point with a single matrix block varying. -/
def datumLeviFamily (i : Fin B.length) (m : FullLevi F B) (z : AdelicGL F (B.size i)) :
    AdelicGroupPoints F M₀ :=
  (blockLeviAdelicEquiv F B).symm (Function.update m i z)

theorem continuous_datumLeviFamily (i : Fin B.length) (m : FullLevi F B) :
    Continuous (datumLeviFamily F B i m) :=
  (blockLeviAdelicEquiv F B).symm.continuous.comp (continuous_const.update i continuous_id)

theorem leviPointsHom_datumLeviFamily (i : Fin B.length) (m : FullLevi F B)
    (z : AdelicGL F (B.size i)) :
    leviPointsHom B (datumLeviFamily F B i m z) = Function.update m i z :=
  (blockLeviAdelicEquiv F B).apply_symm_apply _

variable (w : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm
local notation "M₁" => StandardParabolicFamily.M (fam) (blockIndex F n T)
local notation "c₀" => AdelicGroupPoints.map F M₁ M₀ (datumBlockConjugation F B w)

/-- On adelic Levi points the inverse Weyl conjugation takes target block `i`
to source block `w.symm i`, preserving the entries. -/
theorem leviPointsHom_datumBlockConjugation (m : AdelicGroupPoints F M₁) (i : Fin B.length) :
    leviPointsHom B (c₀ m) (w.symm i) = leviPointsHom T m i := by
  let p := B.blockPermutation w.symm
  have he : B.leviEmbedding (Adeles F) (leviPointsHom B (c₀ m)) =
      permGL (Adeles F) p.symm * (T).leviEmbedding (Adeles F) (leviPointsHom T m) *
        (permGL (Adeles F) p.symm)⁻¹ := by
    rw [leviEmbedding_leviPointsHom, leviEmbedding_leviPointsHom,
      map_comp_apply_of_hom, map_comp_apply_of_hom,
      (datumBlockConjugation_spec F B w).adelic_comp_eq, map_mul, map_mul, map_inv]
    have hp : adelicHomeomorph F n (innerAdelicPoint F G (datumBlockNormalizer B F w.symm).val) =
        permGL (Adeles F) p := adelicHomeomorph_innerAdelicPoint_permPoint n p
    rw [hp]
    rfl
  apply Units.ext
  ext a b
  rw [← B.leviEmbedding_apply_same (Adeles F), he, permGL_symm_conj_apply]
  unfold p
  rw [B.blockPermutation_index, B.blockPermutation_index, (T).leviEmbedding_apply_same]

/-- The target family is a one-block family in source coordinates, with
all the complementary blocks fixed independently of the variable. -/
theorem exists_leviPointsHom_conjugatedFamily (i : Fin B.length) (m : FullLevi F T) :
    ∃ p : FullLevi F B, ∀ z, leviPointsHom B (c₀ (datumLeviFamily F T i m z)) =
      Function.update p (w.symm i) z := by
  refine ⟨leviPointsHom B (c₀ ((blockLeviAdelicEquiv F T).symm m)), fun z => ?_⟩
  funext j
  obtain ⟨k, rfl⟩ := w.symm.surjective j
  rw [leviPointsHom_datumBlockConjugation, leviPointsHom_datumLeviFamily]
  by_cases hk : k = i
  · subst k
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne (w.symm.injective.ne hk),
      leviPointsHom_datumBlockConjugation]
    exact congrFun ((blockLeviAdelicEquiv F T).apply_symm_apply m).symm k

end Blocks

namespace DatumGramContour
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup
  cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup cuspLeviTensorFormsGroup
  cuspLeviTensorRealizationGroup
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
local notation "N" => (a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "ψ" => φ ∘ adelicHomeomorph F N

/-- All compact tests on each block of the normalized output follow from the
cuspidal section condition on the input and compact-uniform domination. -/
theorem datumPermutationOperator_hasBlockCoefficientTests
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (w : Equiv.Perm (Fin b)) {s : Fin b → ℂ} (hdom : datumPermutationDominated F B w ψ s)
    (k : standardCompact F N) :
    HasBlockCoefficientTests (fun i => d (w.symm i)) (permutedSum d hd w) (fun i => S (w.symm i))
      (normalizedSlice F ((B).permute w.symm)
        (datumPermutationOperator F B w ψ s ∘ (adelicHomeomorph F N).symm) k) := by
  intro i m
  let T := (B).permute w.symm
  let g := (adelicHomeomorph F N).symm k.val
  let v := datumPermutationOperator F B w ψ s
  obtain ⟨p, hp⟩ := exists_leviPointsHom_conjugatedFamily F B w i m
  have ht := datumPermutationOperator_hasCoefficientTests F B w (hS (w.symm i))
    (mem_datumAutomorphicSpace hS hφ) hdom g (datumLeviFamily F T i m)
    (continuous_datumLeviFamily F T i m)
    (fun y => datumLeviSlice_mem_translatedCoefficientSpan hφ y (w.symm i) p _ hp)
  have he : (fun z => datumLeviSlice F T v g (datumLeviFamily F T i m z)) =
      (fun z => normalizedSlice F T (v ∘ (adelicHomeomorph F N).symm) k (Function.update m i z)) := by
    funext z
    rw [datumLeviSlice_eq, leviPointsHom_datumLeviFamily]
    have hg : adelicEquiv F N g = k.val := (adelicHomeomorph F N).apply_symm_apply k.val
    rw [hg]
    rfl
  exact he ▸ ht

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
