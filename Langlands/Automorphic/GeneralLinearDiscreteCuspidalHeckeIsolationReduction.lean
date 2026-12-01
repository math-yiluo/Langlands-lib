import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationReductionStatement
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalFormClassProof
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationProof
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof
import Langlands.Representation.Smooth.FixedVectors.LawsProof
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation

/-! # Discrete Hecke isolation from residual isobaric data and constituent recovery -/

noncomputable section

universe uV uW

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre TraceFormula.HeckeIsolation
open Langlands.Unramified

section Local

variable {F : Type} [Field F] [NumberField F] {r : ℕ} {p : Global.FinitePlace F}

local notation "Kp" => CompletionPadic.padicField p
local notation "GLp" => FiniteLocalGL F (r + 1) p
local notation "K" => sphericalOpenSubgroup Kp r
local notation "Kc" => sphericalOpenSubgroup_isCompact Kp r
local notation "μ" => sphericalHaar Kp r

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (FiniteLocalGL F (r + 1) p) W} {X : Submodule ℂ W}

/-- The character is uniquely determined by the action on any nonzero spherical vector. -/
private theorem sphericalCharacter_unique
    {χ ψ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ}
    (hχ : @HasSphericalHeckeCharacterOn F _ _ p r W _ _ σ X χ)
    (hψ : @HasSphericalHeckeCharacterOn F _ _ p r W _ _ σ X ψ) : χ = ψ := by
  obtain ⟨x, hx, hx0⟩ := hχ.1
  ext a
  exact smul_left_injective ℂ hx0 ((hχ.2 a x hx).symm.trans (hψ.2 a x hx))

variable [CompactSpace (AdeleQuotient F)]
  {S : CuspidalOperatorRealization F r} (A : CuspidalSpectralPresentation.{0, uV} S)

local instance : AddCommGroup (RationalInvariantFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup S.Space := Submodule.addCommGroup _
local instance (L : LocalRealization F (r + 1) p) : AddCommGroup L.Space := Submodule.addCommGroup _

set_option maxHeartbeats 1000000 in
/-- An injective map into a space with a spherical character carries the standard Hecke
scalars of the cusp-form presentation to the values of the character. -/
private theorem standardHeckeScalar_of_intertwiner (hp : p ∉ A.exceptional)
    (j : (S.realization.localRepresentation p).IntertwiningMap σ) (hj : Function.Injective j)
    (hX : ∀ f : S.Space, j f ∈ X)
    {χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ}
    (hχ : @HasSphericalHeckeCharacterOn F _ _ p r W _ _ σ X χ)
    (i : Fin (r + 2)) :
    standardHeckeScalar Kp (r := r) (A.spectralSystem.eigenvalues p hp) i =
      χ (standardHeckeElement Kp r i) := by
  let : TopologicalSpace GLp := (Kp).canonicalGeneralLinearTopology (r + 1)
  let : IsTopologicalGroup GLp := (Kp).canonicalGeneralLinearTopologicalGroup (r + 1)
  let : MeasurableSpace GLp := borel _
  let : BorelSpace GLp := ⟨rfl⟩
  let : (μ).IsHaarMeasure := sphericalHaar_isHaar Kp r
  let L := A.localComponent p
  let e := S.realization.localSubspaceInclusion p L (A.localComponent_le_full p)
  have he := S.realization.localSubspaceInclusion_injective p L (A.localComponent_le_full p)
  let b := Langlands.smoothLift L.isSmooth_canonical (j.comp e)
  have hb : Function.Injective b := by
    intro v w hvw
    apply he
    apply hj
    exact congrArg Subtype.val hvw
  let J := Langlands.fixedVectorsMap b (K).toSubgroup
  have hJ := Langlands.fixedVectorsMap_injective b hb (K).toSubgroup
  have hA := A.hasSpectrum p hp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  let v : L.SphericalVectors := ⟨x, hx⟩
  have hv : v ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hv' : J v ≠ 0 := fun h => hv (hJ (h.trans J.map_zero.symm))
  let a := standardHeckeElement Kp r i
  have hnat := Hecke.cornerAction_intertwiner μ L.representation L.isSmooth_canonical K Kc
    (Langlands.isSmooth_smoothPart σ) b a v
  change J (L.standardHeckeOperator i v) =
    @smoothSphericalHeckeAction F _ _ p r W _ _ σ a (J v) at hnat
  have hχ' := hχ.2 a (J v) (hX (e x))
  apply smul_left_injective ℂ hv'
  calc
    _ = J (standardHeckeScalar Kp (A.spectralSystem.eigenvalues p hp) i • v) :=
      (J.map_smul _ v).symm
    _ = J (L.standardHeckeOperator i v) := congrArg J (hA.2 i v).symm
    _ = _ := hnat.trans hχ'

end Local

section Global

local instance (F : Type) [Field F] (d : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin d) (CommRingCat.of F)
local instance (F : Type) [Field F] (d : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin d) (CommRingCat.of F)

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

local notation "n" => r + 1
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)

local notation "J" => canonicalL2Equiv F G
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG

/-- The canonical `L²` space of `[GL_{r+1}]` over `F`. -/
abbrev CanonicalL2 := Lp ℂ 2 (canonicalMeasure F G)

/-- The right regular action of the adelic points of `GL_{r+1}` on `CanonicalL2 F r`. -/
abbrev canonicalAction := canonicalL2RightAction F G centralSplitTorusCharacter hG

local instance : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance (R : OperatorRealization F n) : AddCommGroup R.Space := Submodule.addCommGroup _

variable (S : CuspidalOperatorRealization F r)
  (P : Submodule ℂ (CanonicalL2 F r))
  (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation (canonicalAction F r) P)
  (E : Finset (Global.FinitePlace F))
  (hHecke : ∀ p ∉ E, ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
    @HasSphericalHeckeCharacterOn F _ _ p r (CanonicalL2 F r) _ _
      (canonicalL2LocalAction F r p) P χ ∧
      @HasSphericalHeckeCharacterOn F _ _ p r S.Space _ _
        (S.realization.localRepresentation p) ⊤ χ)

/-- Every cuspidal operator realization has a cuspidal spectral presentation in the factor
universe `uV`. -/
theorem exists_cuspidalSpectralPresentation (R : CuspidalOperatorRealization F r) :
    Nonempty (CuspidalSpectralPresentation.{0, uV} R) := by
  obtain ⟨s, hs⟩ := Automorphic.Unramified.cuspidalSpectralAttachmentExistence.{0, uV} F r R
  obtain ⟨A, _⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff R s).mp hs
  exact ⟨A⟩

/-- The spectral system of a presentation of `S` is attached to the full cuspidal class
of `S`. -/
theorem hasSpectralSystem_ofFixedRank (A : CuspidalSpectralPresentation.{0, uV} S) :
    PositiveRankCuspidalClass.HasSpectralSystem.{0, uV}
      (PositiveRankCuspidalClass.ofFixedRank S.isoClass) A.spectralSystem :=
  ⟨S, A, rfl, rfl⟩

/-- At a place outside the exceptional set of a presentation `A` of `S`, a spherical Hecke
character on all of `S` takes the standard Hecke scalars of `A` on the standard
double cosets. -/
theorem standardHeckeScalar_of_realization_character
    (A : CuspidalSpectralPresentation.{0, uV} S) (p : Global.FinitePlace F) (hp : p ∉ A.exceptional)
    {χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ}
    (hχ : @HasSphericalHeckeCharacterOn F _ _ p r S.Space _ _
      (S.realization.localRepresentation p) ⊤ χ)
    (i : Fin (r + 2)) :
    standardHeckeScalar (CompletionPadic.padicField p) (r := r)
      (A.spectralSystem.eigenvalues p hp) i =
      χ (standardHeckeElement (CompletionPadic.padicField p) r i) :=
  standardHeckeScalar_of_intertwiner (F := F) (p := p) (r := r) A hp
    (Representation.IntertwiningMap.id (S.realization.localRepresentation p))
    Function.injective_id (fun _ => Submodule.mem_top) hχ i

include hirr hHecke in
private theorem le_cusp_of_residual_isobaric_data
    (hResidual : GeneralLinearResidualIsobaricHeckeDataStatement.{uV})
    (hRecovery : Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0, uV} F)
    (A : CuspidalSpectralPresentation.{0, uV} S) : P ≤ Cusp := by
  by_contra hP
  obtain ⟨m, c, t, s, hm, _, ht, hts, hP⟩ := hResidual F r P hirr hP
  have hEq : A.spectralSystem.SameEulerPolynomials s := by
    filter_upwards [E.finite_toSet.eventually_cofinite_notMem] with p hp ha hs
    obtain ⟨χ, hχP, hχS⟩ := hHecke p hp
    obtain ⟨ψ, hψP, hψ⟩ := hP p hs
    have heq := sphericalCharacter_unique (F := F) (p := p) (r := r) hχP hψP
    change (A.spectralSystem.eigenvalues p ha).eulerPolynomial = (s.eigenvalues p hs).eulerPolynomial
    apply congrArg Eigenvalues.eulerPolynomial
    apply eq_of_standardHeckeScalar_eq (CompletionPadic.padicField p)
    intro i
    rw [standardHeckeScalar_of_realization_character F r S A p ha hχS, heq, hψ]
  apply not_sameEulerPolynomials_of_card_ne_one hRecovery (hasSpectralSystem_ofFixedRank F r S A) c t ht _ s hts hEq
  simpa using (Nat.ne_of_gt hm)

include hirr hHecke in
set_option maxHeartbeats 1400000 in
/-- Given constituent recovery over `F`, an irreducible summand of the canonical cuspidal
subspace sharing spherical Hecke characters with `S` outside a finite set is the canonical
closure of the classes of the forms of `S`. -/
theorem eq_cuspidalRealizationClosure_of_le_cusp
    (hRecovery : Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0, uV} F)
    (A : CuspidalSpectralPresentation.{0, uV} S) (hP : P ≤ Cusp) :
    P = cuspidalRealizationClosure F r S := by
  obtain ⟨R, j, hj, hclass, hclosure, hintertwine⟩ :=
    generalLinearCanonicalCuspidalSummandRealization F r P hirr hP
  obtain ⟨B⟩ := exists_cuspidalSpectralPresentation.{uV} F r R
  have hEq : A.spectralSystem.SameEulerPolynomials B.spectralSystem := by
    filter_upwards [E.finite_toSet.eventually_cofinite_notMem] with p hp ha hb
    obtain ⟨χ, hχP, hχS⟩ := hHecke p hp
    let j₀ := j.intertwiningMap_of_isIntertwiningMap
      (R.realization.localRepresentation p) (canonicalL2LocalAction F r p) (hintertwine p)
    have hj₀ (f : R.Space) : j₀ f ∈ P := by
      rw [← hclosure]
      exact (LinearMap.range j).le_topologicalClosure ⟨f, rfl⟩
    change (A.spectralSystem.eigenvalues p ha).eulerPolynomial =
      (B.spectralSystem.eigenvalues p hb).eulerPolynomial
    apply congrArg Eigenvalues.eulerPolynomial
    apply eq_of_standardHeckeScalar_eq (CompletionPadic.padicField p)
    intro i
    exact (standardHeckeScalar_of_realization_character F r S A p ha hχS i).trans
      (standardHeckeScalar_of_intertwiner (F := F) (p := p) (r := r) B hb j₀ hj hj₀ hχP i).symm
  have hiso := eq_of_sameEulerPolynomials hRecovery (hasSpectralSystem_ofFixedRank F r S A) (hasSpectralSystem_ofFixedRank F r R B) hEq
  have hreal := cuspidalOperatorMultiplicityOne F r S R
    ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff S R).mp hiso)
  have hSR : S = R := by
    cases S
    cases R
    cases hreal
    rfl
  subst R
  have hclasses : {φ | ∃ f : S.Space,
      IsCanonicalGeneralLinearFormClass F r φ (S.realization.toContinuous f)} =
        (LinearMap.range j : Set (CanonicalL2 F r)) := by
    ext φ
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, (J).symm.injective (GroupSchemeFunctions.IsGeneralLinearFormClass.unique (hclass f) hf)⟩
    · rintro ⟨f, rfl⟩
      exact ⟨f, hclass f⟩
  rw [cuspidalRealizationClosure, hclasses, Submodule.span_eq, hclosure]

end Global

/-- Jacquet–Shalika constituent recovery excludes the residual families. Its singleton
case identifies the two cusp-form classes, and operator multiplicity one identifies their
canonical class closures. -/
theorem generalLinearDiscreteCuspidalHeckeIsolation_of_residual_isobaric_data :
    GeneralLinearDiscreteCuspidalHeckeIsolationReductionStatement.{uV} := by
  intro hResidual hRecovery F _ _ _ r S hS P hirr E hHecke
  refine ⟨generalLinearCanonicalCuspidalFormClass F r S hS, ?_⟩
  obtain ⟨A⟩ := exists_cuspidalSpectralPresentation.{uV} F r S
  have hP := le_cusp_of_residual_isobaric_data F r S P hirr E hHecke hResidual (hRecovery F) A
  exact eq_cuspidalRealizationClosure_of_le_cusp F r S P hirr E hHecke (hRecovery F) A hP

end Langlands.Automorphic.DiscreteHeckeIsolation
