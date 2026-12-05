import Langlands.Representation.NormalizedIntertwining.UnnormalizedRationality
import Langlands.Representation.Plancherel.CompactIntertwiningContinuation
import Langlands.Representation.Plancherel.RationalUnramifiedIntertwiningContinuation

/-!
# Continuation of the unnormalized compact intertwining operators

The rational family of standard compact operators on the decay region has a global polynomial
numerator which is an intertwining map at every unramified character. See the paired Markdown.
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

section Continuation

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance contFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance contFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance contFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance contFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance contFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance contGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance contGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

local instance contLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom

local instance contLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom

local instance contLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

local instance contLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

/-- The norms of the rational characters of the block Levi scheme on its rational points. -/
abbrev schemeNorms (ψ : rationalCharacters (leviScheme F B)) :
    rationalPoints (leviScheme F B) →* ℝ≥0ˣ :=
  (rationalNormCharacters (leviScheme F B) ψ).toMul

theorem continuous_schemeNorms (ψ : rationalCharacters (leviScheme F B)) :
    Continuous (schemeNorms F B ψ) := by
  have h : (schemeNorms F B ψ : rationalPoints (leviScheme F B) → ℝ≥0ˣ) =
      fun x => leviNorms F B ψ (leviPointEquiv F B x) := by
    funext x
    change _ = (rationalNormCharacters (leviScheme F B) ψ).toMul
      ((leviPointEquiv F B).symm (leviPointEquiv F B x))
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [h]
  exact (continuous_leviNorms F B ψ).comp (leviPointEquiv F B).continuous

/-- The identification of the scheme characters with the characters of the block Levi. -/
abbrev schemeCharacterEquiv :=
  unramifiedCharactersHomeomorph (leviPointEquiv F B) (schemeNorms F B)

/-- The decay region read on the scheme characters. -/
def schemeDecayRegion (E : ℕ) : Set (unramifiedCharacters (schemeNorms F B)) :=
  schemeCharacterEquiv F B ⁻¹' decayRegion F B σ E

theorem isOpen_schemeDecayRegion (E : ℕ) : IsOpen (schemeDecayRegion F B σ E) :=
  (isOpen_decayRegion F B σ E).preimage (schemeCharacterEquiv F B).continuous

/-- The decay region contains a block parameter with rapidly decreasing real parts. -/
theorem exists_parameterMap_mem_decayRegion (E : ℕ) :
    ∃ s, parameterMap F B (parameterPoint F.canonicalTopologicalData s) ∈
      decayRegion F B σ E := by
  obtain ⟨c, hc⟩ := exists_forall_mem_decayRegion F B σ E
  refine ⟨fun k => (((B.length - k.val : ℕ) : ℝ) * (|c| + 1) : ℝ), hc _ fun kl hkl => ?_⟩
  simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hkl
  have hlt : kl.1.val < kl.2.val := hkl.1
  have h1 : kl.2.val < B.length := kl.2.isLt
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hcast : ((B.length - kl.1.val : ℕ) : ℝ) - ((B.length - kl.2.val : ℕ) : ℝ) =
      ((kl.2.val - kl.1.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hlt.le]
    ring
  have hge : (1 : ℝ) ≤ ((kl.2.val - kl.1.val : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ kl.2.val - kl.1.val)
  have habs : c < |c| + 1 := lt_of_le_of_lt (le_abs_self c) (lt_add_one _)
  calc c < |c| + 1 := habs
    _ ≤ ((kl.2.val - kl.1.val : ℕ) : ℝ) * (|c| + 1) := by
        nlinarith [abs_nonneg c]
    _ = ((B.length - kl.1.val : ℕ) : ℝ) * (|c| + 1) -
        ((B.length - kl.2.val : ℕ) : ℝ) * (|c| + 1) := by
        rw [← sub_mul, hcast]

theorem nonempty_decayRegion (E : ℕ) : (decayRegion F B σ E).Nonempty := by
  obtain ⟨s, hs⟩ := exists_parameterMap_mem_decayRegion F B σ E
  exact ⟨_, hs⟩

theorem nonempty_schemeDecayRegion (E : ℕ) : (schemeDecayRegion F B σ E).Nonempty :=
  (nonempty_decayRegion F B σ E).preimage (schemeCharacterEquiv F B).surjective

local instance contTargetMeasurable : MeasurableSpace (targetRadical F B σ) := borel _
local instance contTargetBorel : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
local instance contIntersectionMeasurable :
    MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
local instance contIntersectionBorel :
    BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
local instance contQuotientMeasurable : MeasurableSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
local instance contQuotientBorel : BorelSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μF : MeasureTheory.Measure F.Carrier)
  [MeasureTheory.Measure.IsAddHaarMeasure μF]
  (μU' : MeasureTheory.Measure (targetRadical F B σ))
  (μI : MeasureTheory.Measure ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)))
  [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible _ μU' μI
    (inversionMeasure F.canonicalTopologicalData B μF σ))
  (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier)) (hadm : A.IsAdmissible)
  (hfin : A.HasFiniteLength) (D : ℕ)
  (hcoeff : ∀ (v : A) (ℓ : SmoothDual A.representation), ∃ C : ℝ, 0 < C ∧
    ∀ x : B.leviSubgroup F.Carrier, ‖ℓ.val (A.representation x v)‖ ≤
      C * residueGLNorm F (x : GeneralLinear (m + 1) F.Carrier) ^ D)

/-- The standard intertwining integrals at the scheme characters of the decay region, as
intertwining maps between the source and target inductions. -/
def schemeIntertwiner (χ : schemeDecayRegion F B σ ((m + 1) * D)) :
    (UnramifiedLeviInduction B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ.val) A).representation.IntertwiningMap
    (UnramifiedLeviInduction (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ.val) A).representation :=
  fullSourceIntertwiner B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ) _
    (inversionMeasure F.canonicalTopologicalData B μF σ) μU' μI hqν
    (B.isClosed_leviSubgroup F.Carrier) (squaredModulusCompatibility F B σ)
    (domain_twist_eq_top F B σ μF μU' μI hqν A hadm D hcoeff
      (χ := schemeCharacterEquiv F B χ.val) χ.2)

include hfin in
/-- The standard intertwiners are rational on the scheme decay region. -/
theorem schemeIntertwiner_rational :
    IsRationalOperatorOn (schemeDecayRegion F B σ ((m + 1) * D)) (fun χ =>
      compactIntertwiningOperator B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
        (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
        (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
        (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
        (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous)
        (continuous_sourceProjection F B) (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
        (isClosed_targetParabolic F B σ) (exists_targetParabolic_mul_compactOpen F B σ)
        (continuous_targetProjection F B σ) (schemeCharacterEquiv F B χ.val) A
        (schemeIntertwiner F B σ μF μU' μI hqν A hadm D hcoeff χ)) :=
  (isRationalOperatorOn_transport_iff (leviPointEquiv F B) (schemeNorms F B)
    (decayRegion F B σ ((m + 1) * D)) (fun χ =>
      unnormalizedCompactOperator F B σ μF μU' μI hqν A χ.val
        (domain_twist_eq_top F B σ μF μU' μI hqν A hadm D hcoeff χ.2))).mpr
    (isRationalOperatorOn_decayRegion F B σ μF μU' μI hqν A hadm hfin D hcoeff)

/-- The continuation data of the standard intertwiners from the scheme decay region. -/
def schemeContinuationData :=
  compactInductionContinuationData (leviScheme F B) (continuous_leviValuationImageProjection F B)
    (leviScheme_isConnectedReductive F B) B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
    (targetRadical_isUnimodular F B σ) (compactOpen F (m + 1)) (isCompact_compactOpen F (m + 1))
    (B.isClosed_parabolic F.Carrier) (isClosed_targetParabolic F B σ)
    (exists_parabolic_mul_compactOpen F B) (exists_targetParabolic_mul_compactOpen F B σ)
    (continuous_sourceProjection F B) (continuous_targetProjection F B σ) (leviPointEquiv F B)
    (continuous_schemeNorms F B) A (schemeIntertwiner F B σ μF μU' μI hqν A hadm D hcoeff)
    (isOpen_schemeDecayRegion F B σ _) (nonempty_schemeDecayRegion F B σ _) subset_rfl
    (schemeIntertwiner_rational F B σ μF μU' μI hqν A hadm hfin D hcoeff)

/-- The source compact-picture representation at a scheme character. -/
abbrev schemeSourceCompactRep (χ : unramifiedCharacters (schemeNorms F B)) :=
  unramifiedCompactRepresentation B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
    (exists_parabolic_mul_compactOpen F B)
    (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
    (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous)
    (continuous_sourceProjection F B) A (schemeCharacterEquiv F B χ)

/-- The target compact-picture representation at a scheme character. -/
abbrev schemeTargetCompactRep (χ : unramifiedCharacters (schemeNorms F B)) :=
  unramifiedCompactRepresentation (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
    (targetRadical_isUnimodular F B σ) (compactOpen F (m + 1)) (isClosed_targetParabolic F B σ)
    (isCompact_compactOpen F (m + 1)) (exists_targetParabolic_mul_compactOpen F B σ)
    (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
    (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous)
    (continuous_targetProjection F B σ) A (schemeCharacterEquiv F B χ)

/-- The global numerator at every scheme character, an intertwining map of the compact
pictures. -/
def schemeNumeratorCompact (χ : unramifiedCharacters (schemeNorms F B)) :
    (schemeSourceCompactRep F B A χ).IntertwiningMap (schemeTargetCompactRep F B σ A χ) where
  toLinearMap := (schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff).numerator χ
  isIntertwining' g :=
    rationalOperatorContinuation_numerator_commutes (leviScheme F B)
      (continuous_leviValuationImageProjection F B) (leviScheme_isConnectedReductive F B)
      (isOpen_schemeDecayRegion F B σ _) (nonempty_schemeDecayRegion F B σ _) subset_rfl _
      (schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff)
      (fun ψ => schemeSourceCompactRep F B A ψ g) (fun ψ => schemeTargetCompactRep F B σ A ψ g)
      (unramifiedCompactRepresentation_transport_polynomial B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
        (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
        (exists_parabolic_mul_compactOpen F B) (leviPointEquiv F B) (schemeNorms F B)
        (continuous_schemeNorms F B) (continuous_sourceProjection F B) A g)
      (unramifiedCompactRepresentation_transport_polynomial (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
        (compactOpen F (m + 1)) (isClosed_targetParabolic F B σ) (isCompact_compactOpen F (m + 1))
        (exists_targetParabolic_mul_compactOpen F B σ) (leviPointEquiv F B) (schemeNorms F B)
        (continuous_schemeNorms F B) (continuous_targetProjection F B σ) A g)
      (fun ψ => (compactInductionIntertwinerFamily (leviScheme F B)
        B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
        (sourceRadical_isUnimodular F B) (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
        (compactOpen F (m + 1)) (isCompact_compactOpen F (m + 1))
        (B.isClosed_parabolic F.Carrier) (isClosed_targetParabolic F B σ)
        (exists_parabolic_mul_compactOpen F B) (exists_targetParabolic_mul_compactOpen F B σ)
        (continuous_sourceProjection F B) (continuous_targetProjection F B σ) (leviPointEquiv F B)
        (continuous_schemeNorms F B) A
        (schemeIntertwiner F B σ μF μU' μI hqν A hadm D hcoeff) ψ).isIntertwining' g) χ

/-- The compact-picture transport of the actual intertwiner spaces at a scheme character. -/
abbrev schemeCompactEquiv (χ : unramifiedCharacters (schemeNorms F B)) :=
  compactInductionIntertwinerEquiv B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)
    (compactOpen F (m + 1)) (isCompact_compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
    (isClosed_targetParabolic F B σ) (exists_parabolic_mul_compactOpen F B)
    (exists_targetParabolic_mul_compactOpen F B σ) (continuous_sourceProjection F B)
    (continuous_targetProjection F B σ)
    (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
    (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous) A
    (schemeCharacterEquiv F B χ)

/-- Restriction to the fixed source compact picture. -/
abbrev schemeSourceRestriction (χ : unramifiedCharacters (schemeNorms F B)) :=
  unramifiedLeviInductionCompactEquiv B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier) (isCompact_compactOpen F (m + 1))
    (exists_parabolic_mul_compactOpen F B)
    (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
    (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous)
    (continuous_sourceProjection F B) (schemeCharacterEquiv F B χ) A

/-- Restriction to the fixed target compact picture. -/
abbrev schemeTargetRestriction (χ : unramifiedCharacters (schemeNorms F B)) :=
  unramifiedLeviInductionCompactEquiv (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
    (targetRadical_isUnimodular F B σ) (compactOpen F (m + 1)) (isClosed_targetParabolic F B σ)
    (isCompact_compactOpen F (m + 1)) (exists_targetParabolic_mul_compactOpen F B σ)
    (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
    (fun ψ => (continuous_schemeNorms F B ψ).comp (leviPointEquiv F B).symm.continuous)
    (continuous_targetProjection F B σ) (schemeCharacterEquiv F B χ) A

/-- **The continued numerator.** At every scheme character, the global polynomial numerator is
an intertwining map between the actual source and target inductions. -/
def schemeNumerator (χ : unramifiedCharacters (schemeNorms F B)) :
    (UnramifiedLeviInduction B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ) A).representation.IntertwiningMap
    (UnramifiedLeviInduction (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ) A).representation :=
  (schemeCompactEquiv F B σ A χ).symm
    (schemeNumeratorCompact F B σ μF μU' μI hqν A hadm hfin D hcoeff χ)

/-- The compact picture of the continued numerator is the global polynomial numerator. -/
theorem schemeNumerator_compact (χ : unramifiedCharacters (schemeNorms F B)) :
    (schemeCompactEquiv F B σ A χ
      (schemeNumerator F B σ μF μU' μI hqν A hadm hfin D hcoeff χ)).toLinearMap =
      (schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff).numerator χ := by
  exact congrArg Representation.IntertwiningMap.toLinearMap
    (LinearEquiv.apply_symm_apply (schemeCompactEquiv F B σ A χ)
      (schemeNumeratorCompact F B σ μF μU' μI hqν A hadm hfin D hcoeff χ))

/-- Applying the global polynomial numerator to a restricted source section gives the
restriction of the actual numerator applied to that section. -/
theorem schemeNumerator_restriction (χ : unramifiedCharacters (schemeNorms F B))
    (f : UnramifiedLeviInduction B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier)
      (fun ψ => (schemeNorms F B ψ).comp (leviPointEquiv F B).symm.toMulEquiv.toMonoidHom)
      (schemeCharacterEquiv F B χ) A) :
    (schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff).numerator χ
      (schemeSourceRestriction F B A χ f) =
    schemeTargetRestriction F B σ A χ
      (schemeNumerator F B σ μF μU' μI hqν A hadm hfin D hcoeff χ f) := by
  refine (congrArg (fun (L : CompactInductionPicture B.generalSemidirectDecomposition
    (compactOpen F (m + 1)) A →ₗ[ℂ] CompactInductionPicture (targetDecomposition F B σ)
      (compactOpen F (m + 1)) A) => L (schemeSourceRestriction F B A χ f))
    (schemeNumerator_compact F B σ μF μU' μI hqν A hadm hfin D hcoeff χ)).symm.trans ?_
  exact congrArg
    (fun g => schemeTargetRestriction F B σ A χ
      (schemeNumerator F B σ μF μU' μI hqν A hadm hfin D hcoeff χ g))
    (LinearEquiv.symm_apply_apply (schemeSourceRestriction F B A χ) f)

/-- On the decay region the continued numerator is the denominator times the standard
intertwining integral. -/
theorem schemeNumerator_eq_smul (χ : schemeDecayRegion F B σ ((m + 1) * D)) :
    schemeNumerator F B σ μF μU' μI hqν A hadm hfin D hcoeff χ.val =
      (schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff).denominator.val χ.val •
        schemeIntertwiner F B σ μF μU' μI hqν A hadm D hcoeff χ := by
  apply (schemeCompactEquiv F B σ A χ.val).injective
  have hs := LinearEquiv.map_smul (schemeCompactEquiv F B σ A χ.val)
    ((schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff).denominator.val χ.val)
    (schemeIntertwiner F B σ μF μU' μI hqν A hadm D hcoeff χ)
  refine Eq.trans ?_ hs.symm
  apply Representation.IntertwiningMap.ext
  exact (schemeNumerator_compact F B σ μF μU' μI hqν A hadm hfin D hcoeff χ.val).trans
    ((schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff).clears χ)

end Continuation

end Langlands.NormalizedIntertwining.Unnormalized
