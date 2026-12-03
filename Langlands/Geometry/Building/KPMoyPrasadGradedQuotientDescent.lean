import Langlands.Geometry.Building.KPMoyPrasadDepthZeroKernel
import Langlands.Geometry.Building.KPMoyPrasadSpecialFibreCommutator
import Langlands.BruhatTits.IntegralModels.UnramifiedSpecialFibreKernel
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.GroupScheme.Torus.NoTorusBaseChangeReduction
import Langlands.GroupScheme.UnitSubgroup

/-! # Descent of the Moy–Prasad Lie quotient action to the reductive quotient -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.ParahoricBuildingData

private theorem eq_zero_of_geometric_points
    {k E : Type u} [Field k] [Field E] [Algebra k E] [IsAlgClosed E]
    {U V : GroupScheme (Spec (CommRingCat.of k))} [Smooth U.X.hom] [IsSeparated V.X.hom]
    (ρ : U ⟶ V)
    (hρ : ∀ a : U.affinePoints (CommAlgCat.of (CommRingCat.of k) E),
      U.affinePointsTarget ρ _ a = 1) :
    ρ = 0 := by
  let b := Spec.algebraMap k E
  let B := GroupScheme.baseChange b
  let f : B.obj U ⟶ B.obj V := B.map ρ
  obtain ⟨hb₁, hb₂, hb₃⟩ := fieldExtension_fpqc k E
  let : Surjective b := hb₁
  let : Flat b := hb₂
  let : QuasiCompact b := hb₃
  let : Smooth (B.obj U).X.hom := MorphismProperty.pullback_snd _ _ inferInstance
  let : IsReduced (B.obj U).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      E _ (B.obj U).X.hom
  let : IsSeparated (B.obj V).X.hom := MorphismProperty.pullback_snd _ _ inferInstance
  have hr : SubgroupFunctor.range f ≤ SubgroupFunctor.range (kernelUnit (B.obj V)) := by
    apply SubgroupFunctor.range_le_of_algClosed_points (kernelUnit_isClosedSubgroup _)
    rw [range_kernelUnit, SubgroupFunctor.bot_carrier]
    rintro _ ⟨a, rfl⟩
    apply Subgroup.mem_bot.mpr
    change rationalPoints.map (B.map ρ) a = 1
    apply (baseChangeCoeffEquiv k E V).injective
    rw [baseChangeCoeffEquiv_map, map_one]
    exact hρ (baseChangeCoeffEquiv k E U a)
  rw [range_kernelUnit] at hr
  have hr' : SubgroupFunctor.range f = ⊥ := by
    apply SubgroupFunctor.ext
    intro T
    exact le_antisymm (hr T) bot_le
  have hf : f = 0 := SubgroupFunctor.eq_zero_of_range_eq_bot hr'
  apply Grp.hom_ext
  apply (Over.pullback b).map_injective
  have heq : B.map ρ = B.map (0 : U ⟶ V) := by
    rw [CentralRigidity.baseChange_map_zero]
    exact hf
  exact congrArg (fun q => q.hom.hom) heq

set_option synthInstance.maxHeartbeats 150000 in
private theorem eq_zero_of_geometric_matrices
    {k E : Type u} [Field k] [Field E] [Algebra k E] [IsAlgClosed E]
    {U : GroupScheme (Spec (CommRingCat.of k))} [Smooth U.X.hom]
    {n : ℕ} (ρ : MatrixRepresentation U (Fin n))
    (hρ : ∀ a : U.affinePoints (CommAlgCat.of (CommRingCat.of k) E),
      ρ.affineMatrix _ a = 1) :
    ρ = 0 := by
  apply eq_zero_of_geometric_points (E := E)
  intro a
  apply (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of k)
    (CommAlgCat.of (CommRingCat.of k) E)).injective
  rw [map_one]
  exact hρ a

private theorem descends_of_radical_comp_eq_zero
    {S : Scheme.{u}} {U H J V : GroupScheme S}
    (i : U ⟶ H) (p : H ⟶ J) (ρ : H ⟶ V)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hi : i ≫ ρ = 0) :
    ∃ σ : J ⟶ V, p ≫ σ = ρ := by
  have hk : kernelι p ≫ ρ = 0 := by
    apply Grp.hom_ext
    have hmem : (kernelι p).hom.hom ∈
        (SubgroupFunctor.range i).carrier (GroupScheme.kernel p).X :=
      hp.2.2.2 ▸ SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨j, hj⟩ := SubgroupFunctor.mem_range.mp hmem
    rw [Grp.comp_hom_hom, ← hj, Category.assoc, ← Grp.comp_hom_hom, hi]
    exact MonObj.comp_one _
  let : Flat p.hom.hom.left := hp.1
  let : Surjective p.hom.hom.left := hp.2.1
  let : LocallyOfFinitePresentation p.hom.hom.left := hp.2.2.1
  exact ⟨FppfHomDescent.hom p ρ hk, FppfHomDescent.fac p ρ hk⟩

private theorem affinePointsTarget_of_residueSquare
    {k E : Type u} [Field k] [Field E] [Algebra k E]
    {U X Y : GroupScheme (Spec (CommRingCat.of k))}
    {X' Y' : GroupScheme (Spec (CommRingCat.of E))}
    (i : U ⟶ Y) (f : X ⟶ Y) (f' : X' ⟶ Y')
    (ex : X' ≅ baseChanged k E X) (ey : Y' ≅ baseChanged k E Y)
    (comm : ex.hom ≫ (GroupScheme.baseChange (baseMap k E)).map f = f' ≫ ey.hom)
    (a : rationalPoints (baseChanged k E U)) (y : rationalPoints X')
    (hy : rationalPoints.map f' y =
      rationalPoints.map ((GroupScheme.baseChange (baseMap k E)).map i ≫ ey.inv) a) :
    X.affinePointsTarget f _ (baseChangeCoeffEquiv k E X (rationalPoints.map ex.hom y)) =
      U.affinePointsTarget i _ (baseChangeCoeffEquiv k E U a) := by
  rw [← baseChangeCoeffEquiv_map, ← baseChangeCoeffEquiv_map]
  apply congrArg (baseChangeCoeffEquiv k E Y)
  rw [← rationalPoints.map_comp_apply, comm, rationalPoints.map_comp_apply, hy,
    ← rationalPoints.map_comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem specialFibreMap_reduction_of_integralPointMap_eq
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
    {M N : IntegralModel R K G} (φ : M.Hom N (𝟙 G))
    (w : M.integralSections) (z : N.integralSections)
    (hw : M.integralPointMap w = N.integralPointMap z) :
    rationalPoints.map φ.specialFibreMap (M.reduction w) = N.reduction z :=
  (φ.reduction_naturality w).symm.trans
    (congrArg N.reduction (N.integralPointMap_injective ((φ.integralPointMap_identity w).trans hw)))

private theorem exists_deeper_reduction
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [HenselianLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : ℝ≥0 → IntegralModel R K G) (N : IntegralModel R K G) (hN : N.IsSmooth)
    {U : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField R)))}
    (i : U ⟶ N.specialFibre) (φ : ∀ t, (M t).Hom N (𝟙 G))
    (hdepth : ∀ z : N.integralSections, N.reduction z ∈ (rationalPoints.map i).range →
      ∃ (t : ℝ≥0), 0 < t ∧ N.integralPointMap z ∈ (M t).integralPoints)
    (a : rationalPoints U) :
    ∃ (t : ℝ≥0), 0 < t ∧ ∃ y : rationalPoints (M t).specialFibre,
      rationalPoints.map (φ t).specialFibreMap y = rationalPoints.map i a := by
  obtain ⟨z, hz⟩ := N.reduction_surjective hN (rationalPoints.map i a)
  obtain ⟨t, ht, w, hw⟩ := hdepth z ⟨a, hz.symm⟩
  exact ⟨t, ht, (M t).reduction w,
    (specialFibreMap_reduction_of_integralPointMap_eq (φ t) w z hw).trans hz⟩

private theorem affinePoint_lift_from_section_reduction
    {k R K : Type u} [Field k] [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k (IsLocalRing.ResidueField R)]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : ℝ≥0 → IntegralModel R K G) (N : IntegralModel R K G) (hN : N.IsSmooth)
    {U Y : GroupScheme (Spec (CommRingCat.of k))}
    {X : ℝ≥0 → GroupScheme (Spec (CommRingCat.of k))}
    (i : U ⟶ Y) (f : ∀ t, X t ⟶ Y) (φ : ∀ t, (M t).Hom N (𝟙 G))
    (ex : ∀ t, (M t).specialFibre ≅ baseChanged k (IsLocalRing.ResidueField R) (X t))
    (ey : N.specialFibre ≅ baseChanged k (IsLocalRing.ResidueField R) Y)
    (comm : ∀ t,
      (ex t).hom ≫ (GroupScheme.baseChange (baseMap k (IsLocalRing.ResidueField R))).map (f t) =
        (φ t).specialFibreMap ≫ ey.hom)
    (hdepth : ∀ z : N.integralSections, N.reduction z ∈ (rationalPoints.map
        ((GroupScheme.baseChange (baseMap k (IsLocalRing.ResidueField R))).map i ≫ ey.inv)).range →
      ∃ (t : ℝ≥0), 0 < t ∧ N.integralPointMap z ∈ (M t).integralPoints)
    (a : rationalPoints (baseChanged k (IsLocalRing.ResidueField R) U)) :
    ∃ (t : ℝ≥0), 0 < t ∧
      ∃ g : (X t).affinePoints (CommAlgCat.of (CommRingCat.of k) (IsLocalRing.ResidueField R)),
        (X t).affinePointsTarget (f t) _ g =
          U.affinePointsTarget i _ (baseChangeCoeffEquiv k (IsLocalRing.ResidueField R) U a) := by
  let E := IsLocalRing.ResidueField R
  obtain ⟨t, ht, y, hred⟩ := exists_deeper_reduction M N hN
    ((GroupScheme.baseChange (baseMap k E)).map i ≫ ey.inv) φ hdepth a
  exact ⟨t, ht, baseChangeCoeffEquiv k E (X t) (rationalPoints.map (ex t).hom y),
    affinePointsTarget_of_residueSquare i (f t) (φ t).specialFibreMap
      (ex t) ey (comm t) a y hred⟩

private theorem affineMatrix_eq_one_transport
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
    {M N J : IntegralModel R K G} (h : N = M) (φ : J.Hom M (𝟙 G))
    {n : ℕ} (ρ : MatrixRepresentation M.specialFibre (Fin n))
    (A : CommAlgCat.{u} (CommRingCat.of (IsLocalRing.ResidueField R)))
    (g : J.specialFibre.affinePoints A)
    (hρ : ρ.affineMatrix A (J.specialFibre.affinePointsTarget φ.specialFibreMap A g) = 1) :
    (ρ.restrict (eqToHom (congrArg (fun M => IntegralModel.specialFibre M) h))).affineMatrix A
      (J.specialFibre.affinePointsTarget (h.symm ▸ φ : J.Hom N (𝟙 G)).specialFibreMap A g) =
      1 := by
  subst N
  simpa only [eqToHom_refl, MatrixRepresentation.restrict_id] using hρ

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)
  {D : RelativeComponentModelData ↥𝒪[F] F G}
  (hD : D.neutral = P.moyPrasadModel hG hP h x 0)
  (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)

local notation "𝒢" => P.moyPrasadModel hG hP h x
local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "κ" => IsLocalRing.ResidueField (fixedFieldIntegers F)
local notation "q" => P.moyPrasadSpecialFibreGradedQuotient hG hP h x

local instance : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
local instance : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).isAlgClosed
local instance : HenselianLocalRing O := (fixedFieldIntegers_strictHenselian F).2.1

private def neutralModelHom (t : ℝ≥0) : (𝒢 t).Hom D.neutral (𝟙 G) :=
  hD.symm ▸ P.moyPrasadModelHom hG hP h x (zero_le (a := t))

omit [IsAffineHom G.X.hom] in
set_option maxHeartbeats 1600000 in
private theorem residueSquare_naturality
    {M N : IntegralModel ↥𝒪[F] F G} (φ : M.Hom N (𝟙 G)) :
    (unramifiedResidueSquare M.group).hom ≫
        (GroupScheme.baseChange (Spec.algebraMap 𝓀[F] κ)).map φ.specialFibreMap =
      φ.baseChangeUnramifiedId.specialFibreMap ≫ (unramifiedResidueSquare N.group).hom :=
  (Descent.squareComparison_naturality
    (Spec.algebraMap ↥𝒪[F] O) (IntegralModel.residueBaseMap O)
    (IntegralModel.residueBaseMap ↥𝒪[F]) (Spec.algebraMap 𝓀[F] κ)
    IntegralModel.unramifiedResidue_specMap_comp φ.hom).symm

omit [IsAffineHom G.X.hom] in
set_option maxHeartbeats 500000 in
private theorem affinePoint_lift_of_deeper_reduction
    (M : ℝ≥0 → IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F G)
    {U : GroupScheme (Spec (CommRingCat.of 𝓀[F]))} (i : U ⟶ N.specialFibre)
    (φ : ∀ t, (M t).Hom N (𝟙 G)) (hN : N.IsSmooth)
    (hdepth : ∀ z : N.baseChangeUnramified.integralSections,
      N.baseChangeUnramified.reduction z ∈ (rationalPoints.map
        ((GroupScheme.baseChange (baseMap 𝓀[F] κ)).map i ≫
          (unramifiedResidueSquare N.group).inv)).range →
      ∃ (t : ℝ≥0), 0 < t ∧
        N.baseChangeUnramified.integralPointMap z ∈ (M t).baseChangeUnramified.integralPoints)
    (a : rationalPoints (baseChanged 𝓀[F] κ U)) :
    ∃ (t : ℝ≥0), 0 < t ∧
      ∃ g : (M t).specialFibre.affinePoints (CommAlgCat.of (CommRingCat.of 𝓀[F]) κ),
        (M t).specialFibre.affinePointsTarget (φ t).specialFibreMap _ g =
          U.affinePointsTarget i _ (baseChangeCoeffEquiv 𝓀[F] κ U a) :=
  affinePoint_lift_from_section_reduction (fun t => (M t).baseChangeUnramified)
    N.baseChangeUnramified (N.isSmooth_baseChange O K hN) (X := fun t => (M t).specialFibre)
    i (fun t => (φ t).specialFibreMap) (fun t => (φ t).baseChangeUnramifiedId)
    (fun t => unramifiedResidueSquare (M t).group) (unramifiedResidueSquare N.group)
    (fun t => residueSquare_naturality (φ t)) hdepth a

set_option maxHeartbeats 400000 in
include hD hQ in
private theorem exists_pos_depth_of_radical_reduction
    (z : D.neutral.baseChangeUnramified.integralSections)
    (hz : D.neutral.baseChangeUnramified.reduction z ∈ (rationalPoints.map
      ((GroupScheme.baseChange (baseMap 𝓀[F] κ)).map Q.radicalInclusion ≫
        (unramifiedResidueSquare D.neutral.group).inv)).range) :
    ∃ (t : ℝ≥0), 0 < t ∧
      D.neutral.baseChangeUnramified.integralPointMap z ∈
        (𝒢 t).baseChangeUnramified.integralPoints :=
  P.exists_pos_depth_of_unramifiedPositivePoint hG hP h x D hD Q hQ
    ((Q.unramifiedBaseChange.mem_positivePoints _).mpr ⟨z, hz, rfl⟩)

include hQ in
private theorem exists_pos_depth_lift_of_geometric_radical_point
    (a : rationalPoints (baseChanged 𝓀[F] κ Q.radical)) :
    ∃ (t : ℝ≥0), 0 < t ∧
      ∃ g : (𝒢 t).specialFibre.affinePoints (CommAlgCat.of (CommRingCat.of 𝓀[F]) κ),
        (𝒢 t).specialFibre.affinePointsTarget
            (neutralModelHom P hG hP h x hD t).specialFibreMap _ g =
          Q.radical.affinePointsTarget Q.radicalInclusion _
            (baseChangeCoeffEquiv 𝓀[F] κ Q.radical a) :=
  affinePoint_lift_of_deeper_reduction 𝒢 D.neutral Q.radicalInclusion
    (neutralModelHom P hG hP h x hD) D.neutral_smooth
    (exists_pos_depth_of_radical_reduction P hG hP h x hD Q hQ) a

private theorem affineMatrix_comp_eq_one_of_point_lifts
    {k E : Type u} [Field k] [Field E] [Algebra k E] [IsAlgClosed E]
    {U H : GroupScheme (Spec (CommRingCat.of k))} [Smooth U.X.hom]
    {J : ℝ≥0 → GroupScheme (Spec (CommRingCat.of k))} (f : ∀ t, J t ⟶ H)
    (i : U ⟶ H) {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (hlift : ∀ a : rationalPoints (baseChanged k E U), ∃ (t : ℝ≥0), 0 < t ∧
      ∃ g : (J t).affinePoints (CommAlgCat.of (CommRingCat.of k) E),
        (J t).affinePointsTarget (f t) _ g =
          U.affinePointsTarget i _ (baseChangeCoeffEquiv k E U a))
    (hdepth : ∀ (t : ℝ≥0), 0 < t →
      ∀ g : (J t).affinePoints (CommAlgCat.of (CommRingCat.of k) E),
        ρ.affineMatrix _ ((J t).affinePointsTarget (f t) _ g) = 1) :
    i ≫ ρ = 0 := by
  apply eq_zero_of_geometric_matrices (E := E)
  intro a
  obtain ⟨t, ht, g, hg⟩ := hlift ((baseChangeCoeffEquiv k E U).symm a)
  have hg' := hg.trans (congrArg (U.affinePointsTarget i _)
    ((baseChangeCoeffEquiv k E U).apply_symm_apply a))
  change (ρ.restrict i).affineMatrix _ a = 1
  rw [MatrixRepresentation.affineMatrix_restrict]
  change ρ.affineMatrix _ (U.affinePointsTarget i _ a) = 1
  exact (congrArg (ρ.affineMatrix _) hg'.symm).trans (hdepth t ht g)

set_option maxHeartbeats 350000 in
include hQ in
/-- The special-fibre Lie quotient representation factors through the actual reductive
quotient of the chosen depth-zero model. -/
theorem moyPrasadSpecialFibreGradedQuotient_descends (r : ℝ≥0) :
    ∃ ρ : MatrixRepresentation Q.quotient (Fin (q r).dimension),
      Q.projection ≫ ρ =
        eqToHom (congrArg (fun M => IntegralModel.specialFibre M) hD) ≫ (q r).representation := by
  let ρ := (q r).representation.restrict (eqToHom (congrArg (fun M =>
    IntegralModel.specialFibre M) hD))
  let : Smooth Q.radical.X.hom := hQ.1.smooth
  exact descends_of_radical_comp_eq_zero Q.radicalInclusion Q.projection ρ hQ.2.1
    (affineMatrix_comp_eq_one_of_point_lifts (E := κ)
      (fun t => (neutralModelHom P hG hP h x hD t).specialFibreMap)
      Q.radicalInclusion ρ
      (exists_pos_depth_lift_of_geometric_radical_point P hG hP h x hD Q hQ)
      (fun t ht g => affineMatrix_eq_one_transport hD
        (P.moyPrasadModelHom hG hP h x (zero_le (a := t))) (q r).representation _ g
        (P.moyPrasadSpecialFibreGradedQuotient_affineMatrix_eq_one hG hP h x ht r _ g)))

end Langlands.Geometry.Building.ParahoricBuildingData
