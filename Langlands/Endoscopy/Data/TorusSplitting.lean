import Langlands.Endoscopy.TransferFactor.SplittingInvariant
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # The rational splitting of a torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.Data

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (H : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.toGrp.X.hom]
  (hH : IsTorus H.toGrp)

include hH in
theorem isMaximalTorus_identity : IsMaximalTorus (𝟙 H.toGrp) := by
  have : Smooth H.toGrp.X.hom := hH.smooth
  obtain ⟨T, i, hi⟩ := maximalTorusExistence F H.toGrp
  have : IsIso i := hi.isIso_of_torus hH
  simpa using hi.iso_comp (T' := H) (asIso i).symm

local notation "HK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) H

/-- Pin a torus using the identity as maximal-torus inclusion. The root datum
and its base are chosen on this very torus over the separable closure. -/
def torusSplitting : GaloisPinningData F K H.toGrp := by
  let r := hH.isConnectedReductive_of_fieldSplitting.baseChange_fieldPoint (algebraBaseMap F K)
  let : Smooth H.toGrp.X.hom := hH.smooth
  let hi := isMaximalTorus_identity F H hH
  let hiK := (maximalTorusBaseChange F K H.toGrp H (𝟙 H.toGrp) hH hi.2.1).1 hi
  let ht := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) H hH
  let rd := rootDatumExistence K _ r (HK) ht _ hiK
  let J := rd.choose
  let : Finite J := rd.choose_spec.choose
  let P := rd.choose_spec.choose_spec.choose
  let hP := rd.choose_spec.choose_spec.choose_spec
  let : P.IsReduced := hP.2
  let b := Langlands.LinearAlgebra.RootDatumBase.base P
  exact
    { torus := H
      inclusion := 𝟙 _
      isConnectedReductive := r
      isSplitTorus := ht
      isMaximalTorus := hiK
      rootIndex := J
      rootDatum := P
      isRootDatum := hP.1
      isReduced := hP.2
      base := b
      pinning := RootPinning.ofSplitMaximalTorus r ht _ hiK P hP.1 b }

local notation "dH" => torusSplitting F K H hH

theorem torusSplitting_torus : (dH).torus = H := rfl

theorem torusSplitting_isEmpty : IsEmpty (dH).rootIndex := by
  let : Smooth (HK).toGrp.X.hom := (dH).isSplitTorus.smooth
  let : IsAffineHom (HK).toGrp.X.hom := (dH).isSplitTorus.isAffineHom
  let : IsCommMonObj (HK).toGrp.X := (HK).comm
  refine ⟨fun j => ?_⟩
  have hj : (dH).rootDatum.root j ∈ Set.range (dH).rootDatum.root := Set.mem_range_self j
  rw [(dH).isRootDatum.2.1] at hj
  have hz := roots_eq_empty_of_isCommMonObj (G := (HK).toGrp) (dH).isSplitTorus
    (dH).toSplitPinning.inclusion
  exact (Set.eq_empty_iff_forall_notMem.mp hz _ hj)

theorem torusSplitting_isRational [LocallyOfFiniteType H.toGrp.X.hom] :
    IsRationalSplitting (dH) := by
  have he := torusSplitting_isEmpty F K H hH
  exact ⟨fun _ j => (he.false j).elim, fun _ j => (he.false j.val).elim⟩

end Langlands.Endoscopy.Data
