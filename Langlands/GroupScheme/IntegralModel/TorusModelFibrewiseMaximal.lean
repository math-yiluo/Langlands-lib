import Langlands.GroupScheme.IntegralModel.SplitTorusClosure
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelTorus
import Langlands.GroupScheme.IntegralModel.HyperspecialSplitTorusFibres
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.IntegralModel.BaseChangeCoefficientHom
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Torus.LocalMaximalPropagation
import Langlands.GroupScheme.Torus.RelativeDescent
import Langlands.GroupScheme.Torus.StrictHenselianRelativeSplit
import Langlands.GroupScheme.Torus.CommutativeReductive
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Descent.ValuationIntegerCover
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # Torus models in reductive models over a local field

A model morphism from a reductive model of a maximal torus into a reductive model of the
ambient group is a closed subgroup that is a maximal torus on every fibre.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open Langlands.LocalGalois.Separable GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance torusModelHomIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance torusModelHomIsScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- **A torus model maps onto a fibrewise maximal torus.** Let `𝒟` be a reductive model over
`𝒪 = 𝒪[F]` of a group `D` over a nonarchimedean local field `F`, `t : T ⟶ D` a maximal torus
and `𝒯` a reductive model of `T` (commutative, hence a relative torus). Every model morphism
`φ : 𝒯 ⟶ 𝒟` extending `t` is a closed subgroup of `𝒟` that is a maximal torus on every fibre
of `Spec 𝒪`. -/
theorem Hom.isClosedSubgroup_isFibrewiseMaximalTorus
    {D : GroupScheme (Spec (CommRingCat.of F))} {𝒟 : LocalFieldIntegralModel F D}
    (h𝒟 : IsReductive 𝒟.group)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ D} (ht : IsMaximalTorus t)
    {𝒯 : LocalFieldIntegralModel F T.toGrp} [IsCommMonObj 𝒯.group.X]
    (h𝒯 : IsReductive 𝒯.group) (φ : 𝒯.Hom 𝒟 t) :
    IsClosedSubgroup φ.hom ∧ IsFibrewiseMaximalTorus (T := { toGrp := 𝒯.group }) φ.hom := by
  classical
  let R' := fixedFieldIntegers F
  let K' := inertiaFixedField F
  let p : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of ↥𝒪[F]) :=
    Spec.algebraMap ↥𝒪[F] R'
  have hfpqc := valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)
  have : Surjective p := hfpqc.1
  have : Flat p := hfpqc.2.1
  let : HenselianLocalRing R' := fixedFieldIntegersIsHenselian F
  let : IsDiscreteValuationRing R' :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).1
  let 𝒯c : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])) := { toGrp := 𝒯.group }
  have h𝒯T : RelativeTorus.IsTorus 𝒯.group := relativeTorus_of_commutative_reductive 𝒯c h𝒯
  -- Base change to the maximal unramified integers, where the torus splits.
  let 𝒯c' := (CommGroupScheme.baseChange p).obj 𝒯c
  have hsplit : IsSplitTorus 𝒯c'.toGrp :=
    RelativeTorus.IsTorus.isSplitTorus_of_isSepClosed R' (h𝒯T.baseChange p)
  let M' := 𝒟.baseChange R' K'
  let φ' := φ.baseChangeCoefficients R' K'
  have h𝒟' : IsReductive M'.group := h𝒟.baseChange p
  let : Smooth M'.group.X.hom := h𝒟'.smooth
  -- The generic groups are connected reductive.
  have hD : IsConnectedReductive D :=
    (h𝒟.isConnectedReductive_baseChange (Spec.algebraMap ↥𝒪[F] F)).of_iso 𝒟.genericIso.symm
  have hD' : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap F K')).obj D) :=
    (h𝒟'.isConnectedReductive_baseChange (Spec.algebraMap R' K')).of_iso M'.genericIso.symm
  -- The generic fibre of the base-changed morphism is a maximal torus.
  have htK : IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap F K')).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap F K')).map t) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K' ht.1 ht.2.1
      (maximalTorusCentralizer F D hD T t ht)
  have hgen : IsMaximalTorus (M'.genericTorusMap 𝒯c' φ'.hom) := by
    have h := IsMaximalTorus.iso_comp
      (T := (CommGroupScheme.baseChange (Spec.algebraMap F K')).obj T)
      (T' := (CommGroupScheme.baseChange (Spec.algebraMap R' K')).obj 𝒯c')
      (𝒯.baseChange R' K').genericIso htK
    rw [genericTorusMap, φ'.generic_comm]
    exact h
  -- Closedness over the maximal unramified integers, through a splitting.
  obtain ⟨I, hI, ⟨e⟩⟩ := id hsplit
  let : Fintype I := Fintype.ofFinite I
  let s : (SplitTorusClosure.torus R' I).toGrp ≅ 𝒯c'.toGrp :=
    Diagonalizable.splitIso (CommRingCat.of R') (AddEquiv.refl (I → ℤ)) ≪≫ e.symm
  let j : (SplitTorusClosure.torus R' I).toGrp ⟶ M'.group := s.hom ≫ φ'.hom
  have hjgen : IsClosedSubgroup (M'.genericTorusMap (SplitTorusClosure.torus R' I) j) := by
    have hc : M'.genericTorusMap (SplitTorusClosure.torus R' I) j =
        (GroupScheme.baseChange (Spec.algebraMap R' K')).map s.hom ≫
          M'.genericTorusMap 𝒯c' φ'.hom := by
      simp only [genericTorusMap, j, Functor.map_comp, Category.assoc]
    rw [hc]
    exact hgen.2.1.iso_comp ((GroupScheme.baseChange (Spec.algebraMap R' K')).mapIso s)
  have hj : IsClosedSubgroup j := SplitTorusClosure.isClosedSubgroup_of_genericTorusMap M' j hjgen
  have hclosed' : IsClosedSubgroup φ'.hom := by
    have h := hj.iso_comp s.symm
    simpa only [j, Iso.symm_hom, Iso.inv_hom_id_assoc] using h
  have : IsAffine 𝒯.group.X.left := isAffine_of_isAffineHom 𝒯.group.X.hom
  have : IsAffine 𝒟.group.X.left := isAffine_of_isAffineHom 𝒟.group.X.hom
  have hclosed : IsClosedSubgroup φ.hom := IsClosedSubgroup.of_baseChange_of_isAffine p hclosed'
  -- Fibrewise maximality over the maximal unramified integers.
  have hmaxsplit : IsMaximalSplitTorus (M'.genericTorusMap 𝒯c' φ'.hom) :=
    hgen.isMaximalSplitTorus (hsplit.baseChange (Spec.algebraMap R' K'))
  have hspecial := isMaximalTorus_specialFibre_of_generic hD' M' hsplit hclosed' hmaxsplit
  have hcp := isMaximalTorus_closedPointFibre_of_residue (T := 𝒯c') φ'.hom hclosed' hspecial
  have hfib' : IsFibrewiseMaximalTorus (T := 𝒯c') φ'.hom :=
    h𝒟'.isMaximalTorus_residueFibre_of_closedFibre hsplit φ'.hom hclosed' hcp
  exact ⟨hclosed, IsFibrewiseMaximalTorus.of_baseChange (T := 𝒯c) p hclosed hfib'⟩

end Langlands.GroupScheme.IntegralModel
