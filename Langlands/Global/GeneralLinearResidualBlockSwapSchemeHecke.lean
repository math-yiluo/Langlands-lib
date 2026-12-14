import Langlands.Global.GeneralLinearResidualBlockSwapMatrixSection
import Langlands.Global.GeneralLinearResidualBlockSwapLocalSections
import Langlands.Global.GeneralLinearLocalInclusionComparison
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # Good-place local sections for the standard parabolic family -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)
variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CompletionPadic (padicField)
open Correspondence (sphericalSubgroup)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable (v : Langlands.Global.FinitePlace F)
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B
local notation "ins" => MonoidHom.comp (ofPlace F G (Sum.inr v))
    (MulEquiv.toMonoidHom (MulEquiv.symm (GroupScheme.GeneralLinear.affinePointsEquiv (Fin N) 𝕜
      (placeCompletion F (Sum.inr v)))))
local notation:max "tw" ψ:max z:max => IsIwasawaCompact.parameterTwist hI₀ ψ (z • blockSwapLineFamilyParameter F r t)

open CuspidalPairEisenstein.Oneplace GeneralLinearGroupPoints
open GeneralLinearStandardFamily (parabolicIso parabolicIso_hom_comp)

private local instance : IsAffine (blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight B)).X.left :=
  blockParabolic_isAffine F B
private local instance : IsClosedImmersion (blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)

theorem blockSwapSchemeSection_parameterTwist (φ : AdelicGL F N → ℂ) (z : ℂ) (g : A) :
    tw (blockSwapSchemeSection F r t φ) z g = Oneplace.twisted φ z (adelicHomeomorph F N g) := by
  rw [blockSwapLineFamilyParameter, ← map_smul,
    ← (isIwasawaCompact_blockParabolic F B).parameterTwist_restrict_of_comp_eq
      hI₀ (parabolicIso F B).hom (parabolicIso_hom_comp F B)]
  simp only [IsIwasawaCompact.parameterTwist, blockSwapSchemeSection, Oneplace.twisted,
    heightPower_eq_schemeHeightPower]

private theorem matrix_component (g : A) (hg : atPlace F G (Sum.inr v) g = 1) :
    comp F N v (adelicHomeomorph F N g) = 1 := by
  have he : Matrix.GeneralLinearGroup.map (adeleProjection F (Sum.inr v)).toRingHom
      (adelicHomeomorph F N g) = TraceFormula.localGLHomeomorph F N (.inr v) (atPlace F G (.inr v) g) :=
    (GroupScheme.GeneralLinear.affinePointsEquiv_naturality
      (n := Fin N) (R := 𝕜) (CommAlgCat.ofHom (adeleProjection F (Sum.inr v))) g).symm
  rw [hg, map_one] at he
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact congrArg (fun y : FiniteLocalGL F N v => y.val i j) he

private theorem matrix_insertion (x : FiniteLocalGL F N v) :
    adelicHomeomorph F N ((ins) x) = adelicAt F N v x := by
  let e := GroupScheme.GeneralLinear.affinePointsEquiv (Fin N) 𝕜 (placeCompletion F (Sum.inr v))
  refine (adelicHomeomorph_ofPlace F N v (e.symm x)).trans ?_
  exact congrArg (adelicAt F N v) (e.apply_symm_apply x)

/-- One ordering of each base spectrum in the two-block line coordinates. -/
def blockSwapLocalSpectrumTuple (α : Eigenvalues (r + 1)) (β : Eigenvalues (t + 1))
    (i : Fin 2) : Fin (1 * twoBlockRanks r t i) → ℂˣ := by
  let c : ∀ j, Fin (twoBlockDegrees r t j + 1) → ℂˣ := by
    exact Fin.cases (motive := fun j => Fin (twoBlockDegrees r t j + 1) → ℂˣ)
      (Eigenvalues.ofTuple_surjective _ α).choose (Fin.cases
        (motive := fun j : Fin 1 => Fin (twoBlockDegrees r t j.succ + 1) → ℂˣ)
        (Eigenvalues.ofTuple_surjective _ β).choose (fun j => Fin.elim0 j))
  exact c i ∘ (finCongr (twoBlockDegrees_rank r t i)).symm

theorem blockSwapLocalSpectrumTuple_spec (α : Eigenvalues (r + 1)) (β : Eigenvalues (t + 1)) :
    Eigenvalues.ofTuple (twoBlockBaseTuple r t (blockSwapLocalSpectrumTuple r t α β) 0) = α ∧
    Eigenvalues.ofTuple (twoBlockBaseTuple r t (blockSwapLocalSpectrumTuple r t α β) 1) = β := by
  simp only [twoBlockBaseTuple, blockSwapLocalSpectrumTuple, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  exact ⟨(Eigenvalues.ofTuple_surjective _ α).choose_spec, (Eigenvalues.ofTuple_surjective _ β).choose_spec⟩

universe w w'
variable [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
  {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F (r + t + 2) → ℂ}
  {S : Finset (Langlands.Global.FinitePlace F)}

/-- The good-place equations for the scheme section use the two base spectra
and the actual residue cardinality of the completion. -/
theorem hasBlockSwapLocalSections_of_spherical (hφ : IsSection T T' φ)
    (hS : IsSphericalSectionOutside T T' S φ) (hv : v ∉ S)
    (P : CuspidalSpectralPresentation.{0,w} T) (Q : CuspidalSpectralPresentation.{0,w'} (dualRealization T'))
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hP : v ∉ P.exceptional)
    (hI' : (Q.localComponent v).IsIrreducible) (hA' : (Q.localComponent v).IsAdmissible)
    (hQ : v ∉ Q.exceptional) :
    HasBlockSwapLocalSections F r t v (blockSwapSchemeSection F r t φ)
      (blockSwapLocalSpectrumTuple r t (P.spectralSystem.eigenvalues v hP)
        (Q.spectralSystem.eigenvalues v hQ)) (blockSwapLocalCardinality v) := by
  refine ⟨0, fun z _ g hg => ?_⟩
  have he := blockSwapLocalSpectrumTuple_spec r t (P.spectralSystem.eigenvalues v hP)
    (Q.spectralSystem.eigenvalues v hQ)
  have h := isTwoBlockLineSection_twisted v z hφ hS hv P Q hI hA hP hI' hA' hQ _ he.1 he.2
    (adelicHomeomorph F N g) (matrix_component F r t v g hg)
  have hx (x : FiniteLocalGL F N v) : tw (blockSwapSchemeSection F r t φ) z (g * (ins) x) =
      Oneplace.twisted φ z (adelicHomeomorph F N g * adelicAt F N v x) := by
    rw [blockSwapSchemeSection_parameterTwist, map_mul, matrix_insertion]
  simp_rw [hx]
  exact h

end Langlands.Global.GeneralLinearResidual
