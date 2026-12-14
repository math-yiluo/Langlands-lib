import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction
import Langlands.Automorphic.GeneralLinearResidualHeckeCharacterProof

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

namespace RankTwoMoments

open OperatorDeterminantSlice Filter Langlands.BaseChange
set_option backward.isDefEq.respectTransparency false
section Local

variable {F : Type} [Field F] [NumberField F] {r : ℕ} {p : Langlands.Global.FinitePlace F}

local notation "Kp" => CompletionPadic.padicField p
local notation "GLp" => FiniteLocalGL F (r + 1) p
local notation "K" => sphericalOpenSubgroup Kp r
local notation "Kc" => sphericalOpenSubgroup_isCompact Kp r
local notation "μ" => sphericalHaar Kp r

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (FiniteLocalGL F (r + 1) p) W} {X : Submodule ℂ W}

variable [CompactSpace (AdeleQuotient F)]
  {S : CuspidalOperatorRealization F r} (A : CuspidalSpectralPresentation.{0, 0} S)

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

set_option maxHeartbeats 1000000 in
/-- An injective map into a space with a spherical character carries the standard Hecke
scalars of the cusp-form presentation to the values of the character. -/
private theorem presentation_scalar (hp : p ∉ A.exceptional)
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

variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "H" => CanonicalL2 K 1

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable [CompactSpace (AdeleQuotient K)] {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "σ" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL

private theorem presentation_eigen (P : Submodule ℂ H) (R : CuspidalOperatorRealization K 1)
    (j : R.Space →ₗ[ℂ] H) (hj : Function.Injective j) (hc : (LinearMap.range j).topologicalClosure = P)
    (hi : ∀ (v : FinitePlace K) (g : FiniteLocalGL K (1 + 1) v) (f : R.Space),
      j (R.realization.localRepresentation v g f) = canonicalL2LocalAction K 1 v g (j f))
    (A : CuspidalSpectralPresentation.{0, 0} R)
    (z : W → Pair) (hz : OutsideEigen (K := K) P z) (w : W) (hw : w.val ∉ A.exceptional) :
    Eigenvalues.ofTuple (z w) = A.spectralSystem.eigenvalues w.val hw := by
  let j₀ := j.intertwiningMap_of_isIntertwiningMap
    (R.realization.localRepresentation w.val) (canonicalL2LocalAction K 1 w.val) (hi w.val)
  have hj₀ (f : R.Space) : j₀ f ∈ P := by
    rw [← hc]
    exact (LinearMap.range j).le_topologicalClosure ⟨f, rfl⟩
  apply eq_of_standardHeckeScalar_eq (padicField w.val)
  intro i
  exact (kpSatakeEvaluation_spec (padicField w.val) (Eigenvalues.ofTuple (z w)) i).symm.trans
    (presentation_scalar (F := K) (p := w.val) (r := 1) A hw j₀ hj hj₀ (hz w) i).symm

theorem distinguished_eigen (S : CuspidalOperatorRealization K 1)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (t : SpectralSystem (FinitePlace K) 2)
    (ht : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass t)
    (hV : t.exceptional ⊆ V) (y : W → Pair)
    (hy : ∀ w : W, ∀ h : w.val ∉ t.exceptional, Eigenvalues.ofTuple (y w) = t.eigenvalues w.val h)
    (hs : OutsideSpherical (K := K) V (cuspidalRealizationClosure K 1 S)) :
    OutsideEigen (K := K) (cuspidalRealizationClosure K 1 S) y := by
  obtain ⟨A, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S t).mp ht
  have hirr := DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure K 1 S hS
  obtain ⟨z, hz, _⟩ := exists_outsideEigen (K := K) hirr hs
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K 1 S hS
  let b := OperatorDeterminantSlice.unitaryForm K (1 + 1) S.realization (Nat.succ_ne_zero 1)
    S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  have hb : ComputesBandInnerProduct S.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (1 + 1) S.realization (Nat.succ_ne_zero 1)
      S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  obtain ⟨j, hj, hc, hi, _⟩ := exists_canonicalRealizationCompletion K 1 S χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K 1 S hS)
  intro w
  have hw : w.val ∉ A.spectralSystem.exceptional := fun h => w.property (hV h)
  have he := presentation_eigen (K := K) _ S j hj hc hi A z hz w hw
  unfold eval
  rw [hy w hw, ← he]
  exact hz w

/-- The auxiliary terms use a multiset of cuspidal blocks different from the chosen singleton. -/
def OtherBlocks (S : CuspidalOperatorRealization K 1) (z : W → Pair) : Prop :=
  ∃ (m : ℕ) (a : Fin m → PositiveRankCuspidalClass K),
    Finset.univ.val.map a ≠ IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
    KPIsobaricBlockProduct (V := V) a (fun w => Eigenvalues.ofTuple (z w))

theorem other_blocks (S : CuspidalOperatorRealization K 1) (P : Submodule ℂ H)
    (hirr : IsIrreducibleSubrepresentation σ P) (hne : P ≠ cuspidalRealizationClosure K 1 S)
    (z : W → Pair) (hz : OutsideEigen (K := K) P z) : OtherBlocks S z := by
  classical
  by_cases hp : P ≤ Cusp
  · obtain ⟨R,j,hj,hclass,hc,hi⟩ := generalLinearCanonicalCuspidalSummandRealization K 1 P hirr hp
    obtain ⟨A⟩ := exists_cuspidalSpectralPresentation.{0} K 1 R
    refine ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank R.isoClass, ?_,
      fun _ => A.spectralSystem, fun _ => hasSpectralSystem_ofFixedRank K 1 R A, ?_⟩
    · intro he
      have heq : PositiveRankCuspidalClass.ofFixedRank R.isoClass =
          PositiveRankCuspidalClass.ofFixedRank S.isoClass := by
        simpa [IsobaricData.ofCuspidal, show (Finset.univ : Finset (Fin 1)) = {0} by decide] using he
      have hr := cuspidalOperatorMultiplicityOne K 1 R S
        ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff R S).mp heq)
      have hrs : R = S := by cases R; cases S; cases hr; rfl
      exact hne (hc.symm.trans ((cuspidalRealizationClosure_eq_closure_range K 1 R j hclass).symm.trans
        (congrArg (cuspidalRealizationClosure K 1) hrs)))
    · filter_upwards [A.spectralSystem.exceptional.eventually_cofinite_notMem] with v hv hV _
      rw [Fin.prod_univ_one, presentation_eigen (K := K) P R j hj hc hi A z hz ⟨v,hV⟩ hv]
      rfl
  · obtain ⟨m,c,t,s,hm,_,ht,he,hχ⟩ := generalLinearResidualHeckeCharacter K 1 P hirr hp
    refine ⟨m, c, ?_, t, ht, ?_⟩
    · intro h
      have : m = 1 := by simpa [IsobaricData.ofCuspidal] using congrArg Multiset.card h
      exact hm.ne this.symm
    · filter_upwards [he, s.exceptional.eventually_cofinite_notMem] with v he' hv hV ht'
      have heq : Eigenvalues.ofTuple (z ⟨v,hV⟩) = s.eigenvalues v hv := by
        apply eq_of_standardHeckeScalar_eq (padicField v)
        intro i
        exact (kpSatakeEvaluation_spec (padicField v) _ i).symm.trans (hχ v hv _ (hz ⟨v,hV⟩) i)
      rw [heq]
      exact (he' ht' hv).symm.trans (SpectralSystem.finiteSum_eulerPolynomial t v ht')

end RankTwoMoments
end Langlands.KazhdanPatterson
