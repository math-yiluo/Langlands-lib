import Langlands.Covering.KazhdanPatterson.KPCoverBorelRadicalHaar
import Langlands.Covering.BorelBruhatCosets
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingCells

/-! # The standard Borel Weyl quotient in matrix coordinates -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "G" => kpLinearScheme K r
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "W" => SubgroupFunctor.range (uStd ≫ pStd)
local notation "N" => AdelicSubgroupPoints.adelicPoints K G W
local notation "X" => FullUpper (Adeles K) r

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

variable (w : Equiv.Perm (Fin r))

local notation "wPoint" => permPoint (CommRingCat.of K) w
local notation "wA" => innerAdelicPoint K G wPoint
local notation "Γ" => intertwiningRationalSubgroup K pStd uStd (uStd ≫ pStd) wA
local notation "Λ" => MonoidHom.range (weylPlusRational w⁻¹ K)

/-- The principal adelic image of the permutation point is the adelic permutation matrix. -/
theorem adelicEquiv_innerAdelicPoint_permPoint :
    GeneralLinearGroupPoints.adelicEquiv K r wA = permGL (Adeles K) w := by
  let S : CommAlgCat (CommRingCat.of K) := CommAlgCat.of K (Adeles K)
  let e := CommAlgCat.algEquivOfIso
    (Corepresented.affineSectionsIso (R := CommRingCat.of K) S).symm
  have h := (pointsEquiv_eq_affinePointsEquiv (n := Fin r) (R := CommRingCat.of K) S wA).symm.trans
    (pointsEquiv_constantPoint_permPoint (CommRingCat.of K) w _)
  have h' := h.trans (map_permGL e.toRingHom w).symm
  apply Units.ext
  ext i j
  apply e.injective
  exact congrArg (fun g : Matrix.GeneralLinearGroup (Fin r) _ => g.val i j) h'

theorem rationalSubgroupEquiv_rationalInnerPoint_permPoint :
    RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r
      (Langlands.Covering.CentralCover.rationalInnerPoint K G wPoint) = permGL K w := by
  apply AdelicGL.rational_injective K r
  rw [RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv]
  change GeneralLinearGroupPoints.adelicEquiv K r wA = _
  rw [adelicEquiv_innerAdelicPoint_permPoint K r w]
  exact (map_permGL (algebraMap K (Adeles K)) w).symm

private theorem mem_parabolicUnipotentImage_kpBorel_iff (x : AdelicGroupPoints K G) :
    x ∈ parabolicUnipotentImage K pStd uStd ↔
      GeneralLinearGroupPoints.adelicEquiv K r x ∈ upperUnipotent r (Adeles K) := by
  have h := mem_adelicPoints_unipotent_blockIndex_iff (F := K) (BlockShape.singletons r) x
  rw [BlockShape.singletons_unipotentSubgroup] at h
  exact h

private theorem kpBorel_conj_mem_iff (x : N) :
    wA⁻¹ * x.val * wA ∈ parabolicUnipotentImage K pStd uStd ↔
      permutation r (Adeles K) w⁻¹ * (kpStandardBorelRadicalMatrixHomeomorph K r x).val.val *
          (permutation r (Adeles K) w⁻¹)⁻¹ ∈ upperUnipotent r (Adeles K) := by
  rw [mem_parabolicUnipotentImage_kpBorel_iff K r]
  change GeneralLinearGroupPoints.adelicEquiv K r _ ∈ upperUnipotent r (Adeles K) ↔
    permutation r (Adeles K) w⁻¹ * GeneralLinearGroupPoints.adelicEquiv K r x.val *
      (permutation r (Adeles K) w⁻¹)⁻¹ ∈ upperUnipotent r (Adeles K)
  rw [map_mul, map_mul, map_inv, adelicEquiv_innerAdelicPoint_permPoint K r w,
    permGL_eq_permutation, ← permutation_inv r (Adeles K) w, inv_inv]

/-- The rational subgroup in the standard Borel intertwining quotient is the rational plus
pattern for `w⁻¹`, since the test for the intersection conjugates by `w⁻¹`. -/
theorem mem_intertwiningRationalSubgroup_kpBorel_iff (x : N) :
    x ∈ Γ ↔ kpStandardBorelRadicalMatrixHomeomorph K r x ∈ Λ := by
  rw [mem_intertwiningRationalSubgroup_iff]
  let e := kpStandardBorelRadicalMatrixHomeomorph K r
  constructor
  · rintro ⟨⟨a, rfl⟩, hconj⟩
    let b := kpStandardBorelRadicalMatrixEquiv K r (CommAlgCat.of K K) a
    have hA := (kpBorel_conj_mem_iff K r w _).mp hconj
    rw [kpStandardBorelRadicalMatrixHomeomorph_rational] at hA
    change permutation r (Adeles K) w⁻¹ * AdelicGL.rational K r b.val.val *
      (permutation r (Adeles K) w⁻¹)⁻¹ ∈ upperUnipotent r (Adeles K) at hA
    have hK : permutation r K w⁻¹ * b.val.val * (permutation r K w⁻¹)⁻¹ ∈
        upperUnipotent r K := by
      apply (RankinSelbergGlobal.Unfolding.isUnitriangular_map_iff K _).mp
      change AdelicGL.rational K r
        (permutation r K w⁻¹ * b.val.val * (permutation r K w⁻¹)⁻¹) ∈
          upperUnipotent r (Adeles K)
      simpa only [map_mul, map_inv, CuspidalPairEisenstein.rational_permutation] using hA
    let y : permutationUnipotentPlus r K w⁻¹ :=
      ⟨b.val.val, (mem_permutationUnipotentPlus_iff r K w⁻¹ _).mpr ⟨b.val.property, hK⟩⟩
    refine ⟨(weylPlusEquiv w⁻¹).symm y, ?_⟩
    change rationalPatternHom K fullUpperPattern fullUpperTransitive b =
      e (AdelicSubgroupPoints.rational K G W a)
    exact (kpStandardBorelRadicalMatrixHomeomorph_rational K r a).symm
  · rintro ⟨a, ha⟩
    refine ⟨(kpStandardBorelRadicalMatrixHomeomorph_mem_rational_iff K r x).mp
      (weylPlusRational_range_le w⁻¹ K ⟨a, ha⟩), ?_⟩
    apply (kpBorel_conj_mem_iff K r w x).mpr
    rw [← ha]
    exact ((mem_permutationUnipotentPlus_iff r (Adeles K) w⁻¹ _).mp
      (weylPlusEquiv w⁻¹
        (rationalPatternHom K (weylPlusPattern w⁻¹) (weylPlusTransitive w⁻¹) a)).property).2

/-- Transport the standard Borel intertwining quotient to the full upper pattern modulo the
rational plus pattern. -/
def kpBorelIntertwiningQuotientEquiv : LeftCosetSpace Γ ≃ LeftCosetSpace Λ :=
  Quotient.congr (kpStandardBorelRadicalMatrixHomeomorph K r).toEquiv fun a b => by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ Γ ↔
      kpStandardBorelRadicalMatrixHomeomorph K r b *
        (kpStandardBorelRadicalMatrixHomeomorph K r a)⁻¹ ∈ Λ
    rw [← map_inv, ← map_mul, mem_intertwiningRationalSubgroup_kpBorel_iff]

@[simp]
theorem kpBorelIntertwiningQuotientEquiv_mk (x : N) :
    kpBorelIntertwiningQuotientEquiv K r w (LeftCosetSpace.mk Γ x) =
      LeftCosetSpace.mk Λ (kpStandardBorelRadicalMatrixHomeomorph K r x) := rfl

theorem isDiscrete_weylPlusRational_range : IsDiscrete (Λ : Set X) := by
  let e := kpStandardBorelRadicalMatrixHomeomorph K r
  have hΓ := isDiscrete_intertwiningRationalSubgroup K pStd uStd (uStd ≫ pStd) wA
  refine (hΓ.preimage e.symm.continuous.continuousOn e.symm.injective).mono ?_
  intro x hx
  change e.symm x ∈ Γ
  apply (mem_intertwiningRationalSubgroup_kpBorel_iff K r w (e.symm x)).mpr
  rwa [show kpStandardBorelRadicalMatrixHomeomorph K r (e.symm x) = x from e.apply_symm_apply x]

private local instance kpStandardBorelRadical_affine :
    IsAffine ((family K r).U (kpBorelIndex K r)).X.left :=
  isAffine_left_of_isClosedSubgroup K (uStd ≫ pStd) (by
    unfold IsClosedSubgroup
    infer_instance)

private local instance kpStandardBorelRadical_isClosed :
    IsClosed (N : Set (AdelicGroupPoints K G)) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range K G (uStd ≫ pStd)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : MeasurableSpace (X) := borel _
private local instance : BorelSpace (X) := ⟨rfl⟩
private local instance : SecondCountableTopology (X) :=
  (unitriangularPatternHomeomorph (R := Adeles K) fullUpperPattern
    fullUpperTransitive).secondCountableTopology

set_option synthInstance.maxHeartbeats 150000 in
/-- In the matrix quotient the standard Borel intertwining measure is the discrete quotient
measure of the full entry measure. -/
theorem measurePreserving_kpBorelIntertwiningQuotientEquiv (haar : Measure (Adeles K))
    (hhaar : IsCovolumeOneAdeleHaar haar) :
    MeasurePreserving (kpBorelIntertwiningQuotientEquiv K r w)
      (intertwiningMeasure K pStd uStd (uStd ≫ pStd) wA)
      (LeftCosetSpace.discreteQuotientMeasure Λ (isDiscrete_weylPlusRational_range K r w)
        (patternAdeleMeasure K fullUpperPattern fullUpperTransitive haar)) := by
  let e := kpStandardBorelRadicalMatrixHomeomorph K r
  let q := kpBorelIntertwiningQuotientEquiv K r w
  let Γ₀ : Subgroup N := Γ
  let hΓ : IsDiscrete (Γ₀ : Set N) :=
    isDiscrete_intertwiningRationalSubgroup K pStd uStd (uStd ≫ pStd) wA
  let hΛ := isDiscrete_weylPlusRational_range K r w
  let sourceHaar := AdelicSubgroupPoints.normalizedHaarMeasure K G W
  let matrixHaar := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive haar
  let T := LeftCosetSpace.fundamentalDomain Λ hΛ
  have he : Measurable (e : N → X) := e.continuous.measurable
  have hq : Measurable q := measurable_from_quotient.mpr
    ((LeftCosetSpace.measurable_mk Λ).comp he)
  have hm : MeasurePreserving (e : N → X) sourceHaar matrixHaar :=
    measurePreserving_kpStandardBorelRadicalMatrixHomeomorph K r haar hhaar
  have hT := LeftCosetSpace.measurableSet_fundamentalDomain Λ hΛ
  have hgiven (x : N) : e x ∈ Λ ↔ x ∈ Γ₀ :=
    (mem_intertwiningRationalSubgroup_kpBorel_iff K r w x).symm
  have hsource : IsFundamentalDomain Γ₀ (e ⁻¹' T) sourceHaar :=
    IsFundamentalDomain.mk' (he hT).nullMeasurableSet
      (LeftCosetSpace.transversal_preimage Γ₀ e.toMulEquiv Λ hgiven
        (LeftCosetSpace.fundamentalDomain_unique Λ hΛ))
  have hmass := (hm.restrict_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding T).map_eq
  have : sourceHaar.IsMulLeftInvariant :=
    EisensteinConstantTerm.normalizedHaarMeasure_isMulLeftInvariant W
  refine ⟨hq, ?_⟩
  change Measure.map q (LeftCosetSpace.discreteQuotientMeasure Γ₀ hΓ sourceHaar) =
    LeftCosetSpace.discreteQuotientMeasure Λ hΛ matrixHaar
  rw [LeftCosetSpace.discreteQuotientMeasure_eq Γ₀ hΓ sourceHaar hsource,
    LeftCosetSpace.discreteQuotientMeasure, LeftCosetSpace.quotientMeasure,
    LeftCosetSpace.quotientMeasure, Measure.map_map hq (LeftCosetSpace.measurable_mk Γ₀)]
  change Measure.map (LeftCosetSpace.mk Λ ∘ e) (sourceHaar.restrict (e ⁻¹' T)) =
    Measure.map (LeftCosetSpace.mk Λ) (matrixHaar.restrict T)
  rw [← Measure.map_map (LeftCosetSpace.measurable_mk Λ) he, hmass]

end Langlands.KazhdanPatterson
