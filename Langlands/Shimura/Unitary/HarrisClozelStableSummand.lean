import Langlands.Shimura.Unitary.HarrisClozelSpectrumOccurrence
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalMultiplicityOneProof
import Langlands.Shimura.Unitary.CanonicalL2Automorphism
import Langlands.Shimura.Unitary.HarrisClozelTwistedIsotypicTrace

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global.RestrictionSplitCentre
section Occurrence
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

variable {hG U hU μp μinf S} (R : TraceSpectrum hG U hU μp μinf S)
  {hCST : CentralSplitTorusCharacterStatement.{0}}
  (T : Subrepresentation (canonicalL2RightAction F G hCST hG))

/-- The subrepresentation is the unique closed irreducible copy of its unitary class. -/
def IsUniqueClosedCopy : Prop :=
  IsClosedIrreducible T ∧ ∀ T' : Subrepresentation (canonicalL2RightAction F G hCST hG),
    IsClosedIrreducible T' →
    (∃ e : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry e) → T = T'

/-- Multiplicity one selects the actual subspace in every trace decomposition. -/
theorem TraceSpectrum.exists_subrep_eq (h : IsUniqueClosedCopy T) :
    ∃ i : R.parts, R.subrep hCST i = T := by
  have (i : R.parts) : CompleteSpace i.val := (R.irr i).2.1.completeSpace_coe
  have hT : IsIrreducibleInvariantSubspace (Rb F G hG) T.toSubmodule :=
    ⟨h.1.1, h.1.2.1, fun g _ hx => T.apply_mem_toSubmodule g hx,
      fun Q hQ hc hi => h.1.2.2 ⟨Q, hi⟩ hQ hc⟩
  obtain ⟨P, hP, e, he⟩ := unitarySchurHilbertSum.2 _ _ (Rb F G hG) (norm_Rb F G hG) R.parts
    (fun P hP => (R.irr ⟨P, hP⟩).2.2) R.sum T.toSubmodule hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  let i : R.parts := ⟨P, hP⟩
  refine ⟨i, (h.2 _ (R.closedIrreducible hCST i) ?_).symm⟩
  exact ⟨Representation.Equiv.mk e.toLinearEquiv fun g => LinearMap.ext fun x =>
    Subtype.ext (he g x), e.isometry⟩

end Occurrence

section Division
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional F A]
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {hCST : CentralSplitTorusCharacterStatement.{0}}
  {T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)}

omit [NumberField E] [IsScalarTower E F A] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
theorem isUniqueClosedCopy_of_supercuspidal (hd : D.IsDivision) (v w : Global.FinitePlace F)
    (hv : IsTwoPlaceDivisionDatum A r v w) (hT : IsClosedIrreducible T)
    (hsc : IsSupercuspidalDivisionSummand A r v T) : IsUniqueClosedCopy T :=
  ⟨hT, fun T' => divisionAlgebraSupercuspidalMultiplicityOne F A r D.central hd D.dimension
    v w hv hCST hG T T' hT hsc⟩

/-- The canonical involution preserves the actual summand when its class is stable
and occurs with multiplicity one. -/
theorem twistImage_eq_of_uniqueClosedCopy (hd : D.IsDivision) (h : IsUniqueClosedCopy T)
    (hs : IsInvolutionStable D T.toRepresentation) :
    twistImage (divisionCanonicalTwistIsometry D hd hG) T.toSubmodule = T.toSubmodule := by
  let Gd := divisionGroup (E := F) (A := A)
  let U := divisionCanonicalTwistIsometry D hd hG
  let θ := divisionAdelicInvolution D
  have hU : ∀ g f, U (canonicalL2RightAction F Gd hCST hG (θ g) f) =
      canonicalL2RightAction F Gd hCST hG g (U f) := by
    intro g f
    have ht := divisionCanonicalTwistIsometry_rightAction D hd hG (θ g) f
    change U (Rb F Gd hG (θ g) f) = Rb F Gd hG (θ (θ g)) (U f) at ht
    rw [show θ (θ g) = g from divisionAdelicInvolution_involutive D g] at ht
    exact ht
  obtain ⟨e, he⟩ := hs
  have he' : Isometry e.symm := by
    intro x y
    rw [← he.edist_eq (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
  have heq := h.2 _ (isClosedIrreducible_mapIsometry θ U hU h.1)
    ⟨e.symm.trans (mapIsometryEquiv θ U hU T), (isometry_mapIsometryEquiv θ U hU T).comp he'⟩
  exact congrArg Subrepresentation.toSubmodule heq.symm

end Division
end Langlands.Shimura.HarrisClozel
