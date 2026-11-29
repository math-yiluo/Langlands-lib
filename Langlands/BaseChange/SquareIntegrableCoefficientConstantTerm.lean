import Langlands.BaseChange.CuspForm
import Langlands.BaseChange.PadicSquareIntegrableNotInduced
import Langlands.GroupScheme.Derived.GeneralLinearCenter
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteCoefficientRadicalIntegrability
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSchwartzConstantTermConvergenceProof
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Constant terms of square-integrable coefficients of the general linear group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange

open Aubert.General Aubert.General.RationalPointFamily
open Langlands.AlgebraicGeometry.PointTopology
open GroupScheme HarishChandraSchwartz JacquetLanglands Plancherel

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

/-- The coefficients of a square-integrable representation of `GL_n(F)` have
absolutely convergent and vanishing constant terms on every proper standard
block parabolic subgroup. -/
def SquareIntegrableCoefficientConstantTermStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n →
    let G := Langlands.GeneralLinear n F
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
      IsSquareIntegrable π → ∀ (v : V) (ℓ : SmoothDual π),
        HasVanishingConstantTerms (fun g => ℓ.val (π g v))

set_option maxHeartbeats 2200000 in
theorem squareIntegrableCoefficientConstantTerm.{u, uV} :
    SquareIntegrableCoefficientConstantTermStatement.{u, uV} := by
  classical
  intro F _ _ _ _ n hn G V _ _ π hπ v ℓ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let Z := Subgroup.center G
  let : MeasurableSpace (G ⧸ Z) := centralQuotientMeasurableSpace F n
  have : BorelSpace (G ⧸ Z) := ⟨rfl⟩
  let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  have hX : IsConnectedReductive X := isConnectedReductive_generalLinear F (Fin n)
  have : IsAffineHom X.X.hom := hX.isAffineHom
  have : Smooth X.X.hom := hX.smooth
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
  let i : S.toGrp ⟶ X := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
  have hi : IsMaximalSplitTorus i :=
    GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  let ν : cocharacterLattice S := GL.upperCocharacter F n
  have hanti := GL.upperCocharacter_strictAnti F n
  have hν : IsGenericCocharacter i ν := GL.upperCocharacter_generic F n
  obtain ⟨K, hK, hKc, -, -, hBasis, hCartan, -⟩ := generalLinearPacketCompact F n ν hanti
  have hIwasawa : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup :=
    hK.symm ▸ (generalLinearIntegralCompact F n ν hanti).2.1
  let ρ : MatrixRepresentation X (Fin n) := 𝟙 X
  have hρ : IsClosedSubgroup ρ := IsClosedSubgroup.of_iso (Iso.refl X)
  let H := rationalPoints X
  have : IsTopologicalGroup H := rationalPoint_isTopologicalGroup F X
  have : LocallyCompactSpace H := rationalPoint_locallyCompactSpace F X
  let e : H ≃ₜ* G := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
  let A : SmoothRep.{0, u, uV} ℂ H := SmoothRep.pullback e (SmoothRep.of π hπ.isAdmissible.1)
  let s := GroupScheme.GeneralLinear.scalarTorus (Fin n) (CommRingCat.of F)
  have hs : IsSplitComponent s := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent F
  let C := (rationalPoints.map s).range
  have hC : C ≤ Subgroup.center H := hs.isCentralSplitTorus.isCentral.range_le_center
  have hcenter : C = Subgroup.center H := by
    rw [← rationalCenterComparison F X hX]
    change C = (GroupScheme.center X).carrier (Over.mk (𝟙 _))
    rw [← GroupScheme.GeneralLinear.range_scalarTorus_eq_center (Fin n) (CommRingCat.of F)]
    rfl
  let : C.Normal := C.normal_of_le_center hC
  let : MeasurableSpace (H ⧸ C) := borel _
  have : BorelSpace (H ⧸ C) := ⟨rfl⟩
  have hmap : C.map e.toMonoidHom = Z := by
    rw [hcenter]
    exact Subgroup.map_center_eq e.toMulEquiv
  let eqZ := quotientContinuousMulEquiv e Z C hmap
  let μC : Measure (H ⧸ C) := Measure.haar
  have : μC.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let μZ := μC.map eqZ
  have : μZ.IsHaarMeasure := eqZ.isHaarMeasure_map μC
  have hA : IsSquareIntegrableModCentralSubgroup C hC A.representation μC :=
    (isSquareIntegrableModCentralSubgroup_comp_iff e Z le_rfl C hC hmap μZ μC rfl π).mpr
      ((isSquareIntegrableModCentralSubgroup_center_iff π μZ).mpr (hπ μZ))
  intro B hB μU hμU
  let I := GL.blockRootSubsetEquiv F ν hanti B
  have hI : rootSet i ν I ≠ simpleRelativeRoots i ν := by
    let eRoots := GL.edgeSimpleRootEquiv F ν hanti
    let : Fintype (SimpleRoot i ν) := Fintype.ofEquiv (Fin (n - 1)) eRoots
    intro heq
    have hfull : I = Finset.univ :=
      rootSet_injective i ν (heq.trans (rootSet_univ i ν).symm)
    have hc := GL.blockRootSubsetEquiv_card F ν hanti B
    have ht : Fintype.card (SimpleRoot i ν) = n - 1 := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr eRoots).symm
    change I.card = n - B.length at hc
    rw [hfull, Finset.card_univ, ht] at hc
    have hlen := B.length_le
    omega
  let U := standardUnipotentPoints i ν (rootSet i ν I)
  have hU (x : H) : x ∈ U ↔ e x ∈ B.unipotentSubgroup F :=
    SetLike.ext_iff.mp (GL.unipotent_blockRootSubsetEquiv F ν hanti B) x
  let eU : U ≃ₜ* B.unipotentSubgroup F := GroupTransport.subgroupEquiv e hU
  let μR := μU.map eU.symm
  have : μR.IsHaarMeasure := eU.symm.isHaarMeasure_map μU
  have hspace :=
    DiscreteCoefficientCutoff.coefficientFunctionSpace_le_integrableUnipotentCuspidalSubmodule_of_convergence
      rationalSchwartzConstantTermConvergence hX hi hν hKc hBasis hCartan K hKc hIwasawa ρ hρ
      hs μC A hA I hI μR
  let ℓR : SmoothDual A.representation :=
    ⟨ℓ.val, (isSmoothVector_dual_comp_continuousMulEquiv_iff π e ℓ.val).mpr ℓ.property⟩
  let c := matrixCoefficient A.representation ℓR.val v
  have hc : IsIntegrableUnipotentCuspidal μR c :=
    hspace (matrixCoefficient_mem_coefficientFunctionSpace A ℓR v)
  have hf (x y : G) (z : B.unipotentSubgroup F) :
      c (e.symm x * (eU.symm z).val * e.symm y) = ℓ.val (π (x * z.val * y) v) := by
    change ℓ.val (π (e (e.symm x * (eU.symm z).val * e.symm y)) v) = _
    have hz : e (eU.symm z).val = z.val := congrArg Subtype.val (eU.apply_symm_apply z)
    apply congrArg (fun g => ℓ.val (π g v))
    calc
      e (e.symm x * (eU.symm z).val * e.symm y) =
          e (e.symm x) * e (eU.symm z).val * e (e.symm y) :=
        (e.map_mul _ _).trans (congrArg (· * e (e.symm y)) (e.map_mul _ _))
      _ = x * z.val * y :=
        congrArg₂ (· * ·) (congrArg₂ (· * ·) (e.apply_symm_apply x) hz) (e.apply_symm_apply y)
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have h := (integrable_map_equiv eU.symm.toHomeomorph.toMeasurableEquiv _).mp
      (hc (e.symm x) (e.symm y)).1
    exact h.congr (Filter.Eventually.of_forall (hf x y))
  · have h := (integral_map_equiv eU.symm.toHomeomorph.toMeasurableEquiv
      (fun z : U => c (e.symm x * z.val * e.symm y))).symm.trans
      (hc (e.symm x) (e.symm y)).2
    change (∫ z : B.unipotentSubgroup F, c (e.symm x * (eU.symm z).val * e.symm y) ∂μU) = 0 at h
    simpa only [hf x y] using h

end Langlands.BaseChange
