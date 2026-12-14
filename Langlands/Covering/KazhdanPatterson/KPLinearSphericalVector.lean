import Langlands.Covering.KazhdanPatterson.KPLinearTestProduct
import Langlands.Global.FiniteAdelicGL.OpenSubgroupInduction
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxHeartbeats 6000000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)

/-- Archimedean translations in the canonical cuspidal closure. -/
def kpLinearArchAction : InfiniteAdelicGL K (r + 1) →* (P →L[ℂ] P) :=
  (kpLinearClosureAction S hS).comp ((eGL).symm.toMonoidHom.comp (AdelicGL.ofInfinite K (r + 1)))

omit [CompactSpace (AdeleQuotient K)] in
theorem kpLinearPlaceMap_adelic (v : Global.FinitePlace K) (g : FiniteLocalGL K (r+1) v) :
    kpLinearPlaceMap K r v g =
      (eGL).symm (AdelicGL.ofFinite K (r+1) (FiniteAdelicGL.localInclusion K (r+1) v g)) := by
  apply (eGL).injective
  change (eGL) (ofPlace K GLG (.inr v) ((localGLEquiv K (r+1) (.inr v)).symm g)) = _
  rw [ContinuousMulEquiv.apply_symm_apply, GeneralLinearGroupPoints.adelicHomeomorph_ofPlace]
  exact congrArg (fun y => AdelicGL.ofFinite K (r+1) (FiniteAdelicGL.localInclusion K (r+1) v y))
    ((localGLEquiv K (r+1) (.inr v)).apply_symm_apply g)

private theorem localFix_of_finiteFix (x : P) (v : Global.FinitePlace K)
    (g : FiniteLocalGL K (r+1) v)
    (h : kpLinearClosureAction S hS ((eGL).symm (AdelicGL.ofFinite K (r+1)
      (FiniteAdelicGL.localInclusion K (r+1) v g))) x = x) :
    kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x = x :=
  (congrArg (fun a => kpLinearClosureAction S hS a x) (kpLinearPlaceMap_adelic v g)).trans h

private theorem almost_integral_fix (f : S.Space) :
    ∃ V₀ : Finset (Global.FinitePlace K), ∀ v ∉ V₀, ∀ g ∈ sphericalSubgroup (padicField v) r,
      S.realization.finiteRepresentation (FiniteAdelicGL.localInclusion K (r+1) v g) f = f := by
  classical
  have hu := FiniteAdelicGL.eventually_fixed_localIntegral S.realization.finiteRepresentation_isSmooth f
  rw [Filter.eventually_cofinite] at hu
  refine ⟨hu.toFinset, ?_⟩
  intro v hv g hg
  have hgv : g ∈ FiniteAdelicGL.localIntegral K (r+1) v := by
    change g ∈ (FiniteAdelicGL.localIntegral K (r+1) v).toSubgroup
    rwa [FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r]
  rw [Set.Finite.mem_toFinset] at hv
  exact (not_not.mp hv) g hgv

/-- A single nonzero vector in the Hilbert closure is spherical at infinity
and fixed by the standard integral subgroups outside a finite set. -/
theorem exists_kpLinearSphericalVector (hs : IsCuspidalRealizationSphericalAtInfinity S) :
    ∃ (V₀ : Finset (Global.FinitePlace K)) (x : P), x ≠ 0 ∧
      (∀ k : standardInfiniteCompact K (r+1), kpLinearArchAction S hS k.val x = x) ∧
      ∀ v ∉ V₀, ∀ g ∈ sphericalSubgroup (padicField v) r,
        kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x = x := by
  classical
  obtain ⟨f, hf, hfix⟩ := hs
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S hS
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.realization (Nat.succ_ne_zero r)
    S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  have hb : ComputesBandInnerProduct S.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.realization (Nat.succ_ne_zero r)
      S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  obtain ⟨_, _, _, _, J, hj, he⟩ := exists_canonicalRealizationCompletion K r S χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S hS)
  have hy : J (b.toHilbert f) ∈ P := (Set.ext_iff.mp hj _).mp ⟨b.toHilbert f, rfl⟩
  obtain ⟨V₀, hu⟩ := almost_integral_fix S f
  refine ⟨V₀, ⟨_, hy⟩, ?_, ?_, ?_⟩
  · intro hn
    have hz : J (b.toHilbert f) = 0 := congrArg Subtype.val hn
    exact hf (b.toHilbert_injective (J.injective (by simpa using hz)))
  · intro k
    refine Subtype.ext ((he (AdelicGL.ofInfinite K (r+1) k.val) _).symm.trans ?_)
    apply congrArg J
    exact ((adelicCompletion S χ hχ hSχ b hb).boundedCompatibility.2 k _).trans
      ((b.completedCompactOperator_toHilbert k f).trans (congrArg b.toHilbert (hfix k)))
  · intro v hv g hg
    refine localFix_of_finiteFix S hS _ v g ?_
    let d := FiniteAdelicGL.localInclusion K (r+1) v g
    have hd := hu v hv g hg
    refine Subtype.ext ((he (AdelicGL.ofFinite K (r+1) d) _).symm.trans ?_)
    apply congrArg J
    exact ((adelicCompletion S χ hχ hSχ b hb).boundedCompatibility.1 d _).trans
      ((b.completedFiniteOperator_toHilbert d f).trans (congrArg b.toHilbert hd))

end Langlands.KazhdanPatterson
