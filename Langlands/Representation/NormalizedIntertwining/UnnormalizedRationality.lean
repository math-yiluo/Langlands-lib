import Langlands.Representation.NormalizedIntertwining.UnnormalizedIwahori
import Langlands.Representation.Plancherel.CompactIntertwiningWeakRegularity
import Langlands.Representation.Plancherel.RationalUnramifiedLocalDivisibilityProof
import Langlands.Representation.Plancherel.StandardIntertwiningScalarDomain
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing

/-!
# Rationality of the unnormalized compact intertwining operators on the decay region

For an admissible representation of finite length of the block Levi subgroup, the standard
compact intertwining operators of its twists by the characters of the decay region form a
rational family. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General Jacquet
open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining Langlands.GroupScheme
open Langlands.Plancherel.UnramifiedOperatorFamily
open Langlands.AlgebraicGeometry.PointTopology

universe uF uV

section Rationality

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance ratFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance ratFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance ratFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance ratFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance ratFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance ratGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance ratGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

local instance ratLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom

local instance ratLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom

local instance ratLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

local instance ratLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

local instance ratTargetMeasurable : MeasurableSpace (targetRadical F B σ) := borel _
local instance ratTargetBorel : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
local instance ratIntersectionMeasurable :
    MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
local instance ratIntersectionBorel :
    BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
local instance ratQuotientMeasurable : MeasurableSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
local instance ratQuotientBorel : BorelSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μF : MeasureTheory.Measure F.Carrier)
  [MeasureTheory.Measure.IsAddHaarMeasure μF]
  (μU' : MeasureTheory.Measure (targetRadical F B σ))
  (μI : MeasureTheory.Measure ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)))
  [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible _ μU' μI
    (inversionMeasure F.canonicalTopologicalData B μF σ))

include hqν in
/-- **Full convergence.** For coefficients bounded by `C ‖m‖^D`, every twist by a character
of the decay region for `E = (m + 1) D` has full domain for the inversion measure. -/
theorem domain_twist_eq_top (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (hadm : A.IsAdmissible) (D : ℕ)
    (hcoeff : ∀ (v : A) (ℓ : SmoothDual A.representation), ∃ C : ℝ, 0 < C ∧
      ∀ x : B.leviSubgroup F.Carrier, ‖ℓ.val (A.representation x v)‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)
    {χ : unramifiedCharacters (leviNorms F B)} (hχ : χ ∈ decayRegion F B σ ((m + 1) * D)) :
    domain B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
      (targetRadical F B σ)
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤ := by
  have hadm' : (A.twist χ.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNorms F B) χ)).IsAdmissible :=
    (isAdmissible_twist_iff _ _ (unramifiedCharacter_isOpen_ker (leviNorms F B) χ)).mpr hadm
  rw [← scalarDomain_eq_domain (h := B.generalSemidirectDecomposition)
    (hU := B.isClosed_unipotentSubgroup F.Carrier) (U' := targetRadical F B σ)
    (ν := inversionMeasure F.canonicalTopologicalData B μF σ)
    (h' := targetDecomposition F B σ) (hU' := isClosed_targetRadical F B σ)
    (μU' := μU') (μI := μI) (hν := hqν) (hM := B.isClosed_leviSubgroup F.Carrier)
    (hA := hadm') (hsq := squaredModulusCompatibility F B σ)]
  exact scalarDomain_twist_eq_top F B σ μF A D hcoeff hχ

/-- The standard compact operator attached to a character `χ` of full convergence. -/
abbrev unnormalizedCompactOperator (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (χ : unramifiedCharacters (leviNorms F B))
    (hχ : domain B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
      (targetRadical F B σ)
      (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤) :=
  standardCompactOperator B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (sourceRadical_isUnimodular F B) (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
    (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B) (leviNorms F B)
    (continuous_leviNorms F B) (continuous_sourceProjection F B) (targetDecomposition F B σ)
    (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
    (isClosed_targetParabolic F B σ) (exists_targetParabolic_mul_compactOpen F B σ)
    (continuous_targetProjection F B σ) (inversionMeasure F.canonicalTopologicalData B μF σ)
    μU' μI hqν (B.isClosed_leviSubgroup F.Carrier) (squaredModulusCompatibility F B σ) χ A hχ

/-- **Rationality on the decay region.** For an admissible representation of finite length of
the block Levi with coefficients bounded by `C ‖m‖^D`, the standard compact operators of its
twists by the characters of the decay region for `E = (m + 1) D` form a rational family. -/
theorem isRationalOperatorOn_decayRegion
    (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) (D : ℕ)
    (hcoeff : ∀ (v : A) (ℓ : SmoothDual A.representation), ∃ C : ℝ, 0 < C ∧
      ∀ x : B.leviSubgroup F.Carrier, ‖ℓ.val (A.representation x v)‖ ≤
        C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D) :
    IsRationalOperatorOn (decayRegion F B σ ((m + 1) * D))
      (fun χ : decayRegion F B σ ((m + 1) * D) =>
        unnormalizedCompactOperator F B σ μF μU' μI hqν A χ.val
          (domain_twist_eq_top F B σ μF μU' μI hqν A hadm D hcoeff χ.2)) := by
  have hfull : ∀ χ : decayRegion F B σ ((m + 1) * D),
      domain B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
        (targetRadical F B σ)
        (A.twist χ.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ.val))
        (inversionMeasure F.canonicalTopologicalData B μF σ) = ⊤ :=
    fun χ => domain_twist_eq_top F B σ μF μU' μI hqν A hadm D hcoeff χ.2
  have : LocallyCompactSpace (targetRadical F B σ) :=
    (isClosed_targetRadical F B σ).locallyCompactSpace
  obtain ⟨b, hb, hpoly⟩ := exists_uniform_standardCompactOperator_numerator
    (h := B.generalSemidirectDecomposition) (hU := B.isClosed_unipotentSubgroup F.Carrier)
    (hδ := sourceRadical_isUnimodular F B) (K := compactOpen F (m + 1))
    (hP := B.isClosed_parabolic F.Carrier) (hK := isCompact_compactOpen F (m + 1))
    (hPK := exists_parabolic_mul_compactOpen F B) (ν := leviNorms F B)
    (hν := continuous_leviNorms F B) (hr := continuous_sourceProjection F B) (A := A)
    (h' := targetDecomposition F B σ) (hU' := isClosed_targetRadical F B σ)
    (hδ' := targetRadical_isUnimodular F B σ) (hP' := isClosed_targetParabolic F B σ)
    (hP'K := exists_targetParabolic_mul_compactOpen F B σ)
    (hr' := continuous_targetProjection F B σ)
    (qν := inversionMeasure F.canonicalTopologicalData B μF σ) (μU' := μU') (μI := μI)
    (hqν := hqν) (hM := B.isClosed_leviSubgroup F.Carrier)
    (hsq := squaredModulusCompatibility F B σ)
    (hMUbar := B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F.Carrier)
    (hPUbar := fun x hxP hxU => B.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic _ hxU hxP)
    (g := B.blockScalar F.Carrier (contractingScalar F B))
    (hbasis := sourceRadical_hasOppositeIwahoriContractionBasis F B)
    (htarget := targetRadical_hasOppositeIwahoriContractionBasis F B σ)
    (hadm := hadm) (hfin := hfin) (Ω := decayRegion F B σ ((m + 1) * D)) (hfull := hfull)
  have : FirstCountableTopology (unramifiedCharacters (leviNorms F B)) :=
    firstCountableTopology_transportedRationalUnramifiedCharacters (leviScheme F B)
    (continuous_leviValuationImageProjection F B) (leviScheme_isConnectedReductive F B)
    (leviPointEquiv F B)
  exact transported_isRationalOperatorOn_of_weak_continuity (leviScheme F B)
    (continuous_leviValuationImageProjection F B) (leviScheme_isConnectedReductive F B)
    rationalUnramifiedLocalHypersurfaceDivisibility (leviPointEquiv F B)
    (compactPictureScalarTests (targetDecomposition F B σ) (compactOpen F (m + 1)) A)
    (compactPictureScalarTests_separates (targetDecomposition F B σ) (compactOpen F (m + 1)) A
      (B.isClosed_leviSubgroup F.Carrier))
    (isOpen_decayRegion F B σ _) b hb _
    (standardCompactOperator_isWeaklyContinuousOn_of_dominated B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
      (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
      (exists_parabolic_mul_compactOpen F B) (leviNorms F B) (continuous_leviNorms F B)
      (continuous_sourceProjection F B) A (targetRadical F B σ)
      (inversionMeasure F.canonicalTopologicalData B μF σ) (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
      (isClosed_targetParabolic F B σ) (exists_targetParabolic_mul_compactOpen F B σ)
      (continuous_targetProjection F B σ) μU' μI hqν (B.isClosed_leviSubgroup F.Carrier)
      (squaredModulusCompatibility F B σ) (decayRegion F B σ ((m + 1) * D)) hfull
      (compactIntegralLocallyDominatedOn_decayRegion F B σ μF A D hcoeff))
    hpoly

end Rationality

end Langlands.NormalizedIntertwining.Unnormalized
