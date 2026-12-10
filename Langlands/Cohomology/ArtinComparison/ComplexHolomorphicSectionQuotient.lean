import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicClosedRelations
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteness
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.UniformConvergence

/-! # Quotient presentations of spaces of holomorphic module sections -/

open AlgebraicGeometry CategoryTheory Filter Opposite Set Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold
open scoped BigOperators UniformConvergence

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

section ContinuousLinearMaps

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
  [TopologicalSpace A] [TopologicalSpace B] [ContinuousAdd B]
  {ι κ : Type*} [Fintype ι]

/-- Apply a linear map to each coefficient and extend the tuple by zero. -/
private def restrictCoefficientTuple [DecidableEq κ] (r : A →L[ℂ] B) (e : ι ↪ κ) :
    (ι → A) →L[ℂ] (κ → B) :=
  ∑ i, (ContinuousLinearMap.single ℂ (fun _ : κ => B) (e i)).comp
    (r.comp (ContinuousLinearMap.proj (φ := fun _ : ι => A) i))

private theorem restrictCoefficientTuple_apply [DecidableEq κ]
    (r : A →L[ℂ] B) (e : ι ↪ κ) (a : ι → A) :
    restrictCoefficientTuple r e a = ∑ i, Pi.single (e i) (r (a i)) := by
  simp only [restrictCoefficientTuple, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]

private theorem isCompactOperator_restrictCoefficientTuple [DecidableEq κ]
    (r : A →L[ℂ] B) (e : ι ↪ κ) (hr : IsCompactOperator r) :
    IsCompactOperator (restrictCoefficientTuple r e) := by
  classical
  unfold restrictCoefficientTuple
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, FunLike.coe_add]
    exact ((hr.comp_clm (ContinuousLinearMap.proj (φ := fun _ : ι => A) i)).clm_comp
      (ContinuousLinearMap.single ℂ (fun _ : κ => B) (e i))).add ih

private def inducedQuotientMap (p : Submodule ℂ A) (q : Submodule ℂ B) (r : A →L[ℂ] B)
    (hr : ∀ a ∈ p, r a ∈ q) : (A ⧸ p) →L[ℂ] (B ⧸ q) :=
  p.liftQL (q.mkQL.comp r) fun a ha =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero q).2 (hr a ha))

omit [ContinuousAdd B] in
private theorem isCompactOperator_inducedQuotientMap [ContinuousAdd A]
    (p : Submodule ℂ A) (q : Submodule ℂ B) (r : A →L[ℂ] B)
    (hr : ∀ a ∈ p, r a ∈ q) (hc : IsCompactOperator r) :
    IsCompactOperator (inducedQuotientMap p q r hr) := by
  obtain ⟨K, hK, hmem⟩ := hc
  refine ⟨q.mkQL '' K, hK.image q.mkQL.continuous, ?_⟩
  have hmap := p.isOpenQuotientMap_mkQL.map_nhds_eq (0 : A)
  rw [map_zero] at hmap
  rw [← hmap]
  refine Filter.mem_map.2 (mem_of_superset hmem fun a ha => ?_)
  change q.mkQL (r a) ∈ q.mkQL '' K
  exact mem_image_of_mem _ ha

end ContinuousLinearMaps

private instance {X : Type*} [TopologicalSpace X] : IsUniformAddGroup C(X, ℂ) := by
  let f : C(X, ℂ) →+ (X →ᵤ[{K | IsCompact K}] ℂ) :=
    ⟨⟨ContinuousMap.toUniformOnFunIsCompact, rfl⟩, fun _ _ => rfl⟩
  exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformAddGroup f

private theorem locallyConvexSpace_complexSubmoduleQuotient {A : Type*}
    [AddCommGroup A] [Module ℂ A] [Module ℝ A] [IsScalarTower ℝ ℂ A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyConvexSpace ℝ A]
    (p : Submodule ℂ A) : LocallyConvexSpace ℝ (A ⧸ p) := by
  rw [locallyConvexSpace_iff_exists_convex_subset_zero]
  intro S hS
  have ho := p.isOpenQuotientMap_mkQ.map_nhds_eq (0 : A)
  rw [map_zero] at ho
  have hpre : p.mkQ ⁻¹' S ∈ 𝓝 (0 : A) :=
    Filter.mem_map.mp (ho ▸ hS)
  obtain ⟨N, hN, hc, hNS⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ A).mp inferInstance _ hpre
  refine ⟨p.mkQ '' N, ?_, hc.linear_image (p.mkQ.restrictScalars ℝ),
    image_subset_iff.mpr hNS⟩
  rw [← ho]
  exact image_mem_map hN

private theorem complexSubmoduleQuotient_complete {A : Type*}
    [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
    [FirstCountableTopology A] [CompleteSpace A]
    (p : Submodule ℂ A) (hp : IsClosed (p : Set A)) :
    T2Space (A ⧸ p) ∧ FirstCountableTopology (A ⧸ p) ∧
      @CompleteSpace (A ⧸ p) (IsTopologicalAddGroup.rightUniformSpace _) := by
  let : IsClosed (p : Set A) := hp
  let : T3Space (A ⧸ p) := p.t3_quotient_of_isClosed
  exact ⟨inferInstance, inferInstanceAs (FirstCountableTopology (A ⧸ p.toAddSubgroup)),
    QuotientAddGroup.completeSpace_right A p.toAddSubgroup⟩

variable {Y : Over (Spec (.of ℂ))} {U V : Opens (complexPoints Y)}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (F : SheafOfModules.{0} (complexHolomorphicRings Y))

/-- Linear combinations as a complex linear map to the sections of the
associated sheaf of complex vector spaces. -/
def complexHolomorphicSectionLinearCombination (s : ι → F.val.obj (op U)) :
    (ι → complexHolomorphicContinuousSections Y U) →ₗ[ℂ]
      (((complexAnalyticModuleToComplexSheaf Y).obj F).obj.obj (op U)) where
  toFun := complexHolomorphicSectionCombination F s
  map_add' a b := by
    let : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
      (F.val.obj (op U)).isModule
    change complexHolomorphicSectionCombination F s (a + b) =
      complexHolomorphicSectionCombination F s a + complexHolomorphicSectionCombination F s b
    simp only [complexHolomorphicSectionCombination, Pi.add_apply, map_add]
    erw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
  map_smul' t a := by
    let : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
      (F.val.obj (op U)).isModule
    change complexHolomorphicSectionCombination F s (t • a) =
      (algebraMap ℂ (complexHolomorphicSections Y U) t) • complexHolomorphicSectionCombination F s a
    simp only [complexHolomorphicSectionCombination, Pi.smul_apply]
    erw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, mul_smul]

/-- Scalar coefficient tuples modulo the relations of a finite family of sections. -/
abbrev ComplexHolomorphicSectionQuotient (s : ι → F.val.obj (op U)) :=
  @HasQuotient.Quotient _ _
    (Submodule.hasQuotient (R := ℂ) (M := ι → complexHolomorphicContinuousSections Y U))
    (complexHolomorphicSectionLinearCombination F s).ker

/-- When the coefficient map is surjective, its quotient by the relations
represents the entire space of sections. -/
def complexHolomorphicSectionQuotientEquiv (s : ι → F.val.obj (op U))
    (hs : Function.Surjective (complexHolomorphicSectionLinearCombination F s)) :
    ComplexHolomorphicSectionQuotient F s ≃ₗ[ℂ]
      (((complexAnalyticModuleToComplexSheaf Y).obj F).obj.obj (op U)) :=
  @LinearMap.quotKerEquivOfSurjective ℂ (ι → complexHolomorphicContinuousSections Y U)
    (((complexAnalyticModuleToComplexSheaf Y).obj F).obj.obj (op U))
    inferInstance inferInstance
    (((complexAnalyticModuleToComplexSheaf Y).obj F).obj.obj (op U)).isAddCommGroup
    inferInstance
    (((complexAnalyticModuleToComplexSheaf Y).obj F).obj.obj (op U)).isModule
    (complexHolomorphicSectionLinearCombination F s) hs

theorem isClosed_ker_complexHolomorphicSectionLinearCombination
    [F.IsFiniteType] {d : ℕ} (c : PointChart Y d)
    (hU : (U : Set _) ⊆ (complexPointChart c).source) (s : ι → F.val.obj (op U)) :
    IsClosed ((complexHolomorphicSectionLinearCombination F s).ker :
      Set (ι → complexHolomorphicContinuousSections Y U)) :=
  isClosed_complexHolomorphicRelations c F hU s

private instance : IsUniformAddGroup (complexHolomorphicContinuousSections Y U) :=
  IsUniformAddGroup.comap (complexHolomorphicContinuousSections Y U).toSubmodule.subtype

private instance : ContinuousSMul ℂ (complexHolomorphicContinuousSections Y U) :=
  continuousSMul_induced (complexHolomorphicContinuousSections Y U).toSubmodule.subtype

private instance : LocallyConvexSpace ℝ (complexHolomorphicContinuousSections Y U) :=
  Topology.IsInducing.locallyConvexSpace
    (f := (complexHolomorphicContinuousSections Y U).toSubmodule.subtype.restrictScalars ℝ)
    .subtypeVal

instance (s : ι → F.val.obj (op U)) : UniformSpace (ComplexHolomorphicSectionQuotient F s) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance (s : ι → F.val.obj (op U)) :
    IsUniformAddGroup (ComplexHolomorphicSectionQuotient F s) :=
  isUniformAddGroup_of_addCommGroup

instance (s : ι → F.val.obj (op U)) : ContinuousSMul ℂ (ComplexHolomorphicSectionQuotient F s) where
  continuous_smul := continuous_fst.smul continuous_snd

instance (s : ι → F.val.obj (op U)) : ContinuousSMul ℝ (ComplexHolomorphicSectionQuotient F s) := by
  constructor
  have h : Continuous fun p : ℝ × ComplexHolomorphicSectionQuotient F s => (p.1 : ℂ) • p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  exact h.congr fun p => IsScalarTower.algebraMap_smul ℂ p.1 p.2

instance (s : ι → F.val.obj (op U)) :
    LocallyConvexSpace ℝ (ComplexHolomorphicSectionQuotient F s) := by
  let h := locallyConvexSpace_complexSubmoduleQuotient
    (A := ι → complexHolomorphicContinuousSections Y U)
    (complexHolomorphicSectionLinearCombination F s).ker
  exact h

/-- On a chart open, the quotient by the relations is Hausdorff, first countable and complete. -/
theorem complexHolomorphicSectionQuotient_complete [F.IsFiniteType] {d : ℕ} (c : PointChart Y d)
    (hU : (U : Set _) ⊆ (complexPointChart c).source) (s : ι → F.val.obj (op U)) :
    T2Space (ComplexHolomorphicSectionQuotient F s) ∧
      FirstCountableTopology (ComplexHolomorphicSectionQuotient F s) ∧
      CompleteSpace (ComplexHolomorphicSectionQuotient F s) := by
  let e := complexPointChartOn c hU
  let : LocallyCompactSpace U :=
    e.locallyCompactSpace_iff.mpr (isOpen_complexPointChart_image c hU).locallyCompactSpace
  let : SecondCountableTopology U := e.secondCountableTopology
  let : FirstCountableTopology C(U, ℂ) := inferInstance
  let : FirstCountableTopology (complexHolomorphicContinuousSections Y U) :=
    TopologicalSpace.Subtype.firstCountableTopology _
  let : FirstCountableTopology (ι → complexHolomorphicContinuousSections Y U) := inferInstance
  let : CompleteSpace (complexHolomorphicContinuousSections Y U) :=
    (isClosed_complexHolomorphicContinuousSections c hU).completeSpace_coe
  let h := complexSubmoduleQuotient_complete (A := ι → complexHolomorphicContinuousSections Y U)
    (complexHolomorphicSectionLinearCombination F s).ker
    (isClosed_ker_complexHolomorphicSectionLinearCombination F c hU s)
  exact h

/-- Apply scalar restriction to each coefficient and extend the tuple by zero. -/
private def restrictHolomorphicCoefficientTuple [DecidableEq κ] (h : V ≤ U) (e : ι ↪ κ) :
    (ι → complexHolomorphicContinuousSections Y U) →L[ℂ]
      (κ → complexHolomorphicContinuousSections Y V) :=
  restrictCoefficientTuple (A := complexHolomorphicContinuousSections Y U)
    (B := complexHolomorphicContinuousSections Y V) (complexHolomorphicContinuousRestriction h) e

private theorem complexHolomorphicSectionCombination_single [DecidableEq ι]
    (s : ι → F.val.obj (op U)) (i : ι) (b : complexHolomorphicContinuousSections Y U) :
    complexHolomorphicSectionCombination F s (Pi.single i b) =
      let _ : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
        (F.val.obj (op U)).isModule
      (complexHolomorphicContinuousSectionEquiv Y U).symm b • s i := by
  let : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
    (F.val.obj (op U)).isModule
  unfold complexHolomorphicSectionCombination
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]
  · simp

private theorem complexHolomorphicSectionCombination_restriction [DecidableEq κ]
    (h : V ≤ U) (e : ι ↪ κ) (s : ι → F.val.obj (op U)) (t : κ → F.val.obj (op V))
    (ht : ∀ i, t (e i) = F.val.map (homOfLE h).op (s i))
    (a : ι → complexHolomorphicContinuousSections Y U) :
    complexHolomorphicSectionCombination F t
        (restrictHolomorphicCoefficientTuple (Y := Y) (U := U) (V := V) h e a) =
      F.val.map (homOfLE h).op (complexHolomorphicSectionCombination F s a) := by
  let : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
    (F.val.obj (op U)).isModule
  let : Module (complexHolomorphicSections Y V) (F.val.obj (op V)) :=
    (F.val.obj (op V)).isModule
  change complexHolomorphicSectionLinearCombination F t
    (restrictHolomorphicCoefficientTuple (Y := Y) (U := U) (V := V) h e a) = _
  erw [restrictHolomorphicCoefficientTuple, restrictCoefficientTuple_apply, map_sum]
  change (∑ i, complexHolomorphicSectionCombination F t
    (Pi.single (e i) (complexHolomorphicContinuousRestriction (Y := Y) h (a i)))) =
    (F.val.map (homOfLE h).op).hom
      (∑ i, (complexHolomorphicContinuousSectionEquiv Y U).symm (a i) • s i)
  erw [map_sum (F.val.map (homOfLE h).op).hom]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [complexHolomorphicSectionCombination_single F t, ht]
  exact (F.val.map_smul (homOfLE h).op
    ((complexHolomorphicContinuousSectionEquiv Y U).symm (a i)) (s i)).symm

/-- Quotient restriction for families whose generators match under the given
embedding of index sets. -/
def complexHolomorphicSectionQuotientRestriction
    (h : V ≤ U) (e : ι ↪ κ) (s : ι → F.val.obj (op U)) (t : κ → F.val.obj (op V))
    (ht : ∀ i, t (e i) = F.val.map (homOfLE h).op (s i)) :
    ComplexHolomorphicSectionQuotient F s →L[ℂ] ComplexHolomorphicSectionQuotient F t := by
  classical
  let p := (complexHolomorphicSectionLinearCombination F s).ker
  let q := (complexHolomorphicSectionLinearCombination F t).ker
  let r := restrictHolomorphicCoefficientTuple (Y := Y) (U := U) (V := V) h e
  have hr (a : ι → complexHolomorphicContinuousSections Y U) (ha : a ∈ p) : r a ∈ q := by
    change complexHolomorphicSectionCombination F s a = 0 at ha
    change complexHolomorphicSectionCombination F t (r a) = 0
    erw [complexHolomorphicSectionCombination_restriction F h e s t ht a, ha]
    exact map_zero (F.val.map (homOfLE h).op).hom
  let g := inducedQuotientMap (A := ι → complexHolomorphicContinuousSections Y U)
    (B := κ → complexHolomorphicContinuousSections Y V) p q r hr
  exact g

/-- Under the linear identifications with sections, the quotient map is ordinary restriction. -/
theorem complexHolomorphicSectionQuotientEquiv_restriction
    (h : V ≤ U) (e : ι ↪ κ) (s : ι → F.val.obj (op U)) (t : κ → F.val.obj (op V))
    (ht : ∀ i, t (e i) = F.val.map (homOfLE h).op (s i))
    (hs : Function.Surjective (complexHolomorphicSectionLinearCombination F s))
    (ht' : Function.Surjective (complexHolomorphicSectionLinearCombination F t))
    (x : ComplexHolomorphicSectionQuotient F s) :
    complexHolomorphicSectionQuotientEquiv F t ht'
        (complexHolomorphicSectionQuotientRestriction F h e s t ht x) =
      (((complexAnalyticModuleToComplexSheaf Y).obj F).obj.map (homOfLE h).op).hom
        (complexHolomorphicSectionQuotientEquiv F s hs x) := by
  classical
  refine Quotient.inductionOn' x fun a => ?_
  change complexHolomorphicSectionCombination F t
      (restrictHolomorphicCoefficientTuple (Y := Y) (U := U) (V := V) h e a) =
    F.val.map (homOfLE h).op (complexHolomorphicSectionCombination F s a)
  exact complexHolomorphicSectionCombination_restriction F h e s t ht a

/-- Quotient restriction is compact when the inclusion of chart opens is relatively compact. -/
theorem isCompactOperator_complexHolomorphicSectionQuotientRestriction
    {d : ℕ} (c : PointChart Y d) (hU : (U : Set _) ⊆ (complexPointChart c).source)
    (h : V ≤ U) (hK : IsCompact (closure (V : Set (complexPoints Y))))
    (hKU : closure (V : Set (complexPoints Y)) ⊆ (U : Set (complexPoints Y)))
    (e : ι ↪ κ) (s : ι → F.val.obj (op U)) (t : κ → F.val.obj (op V))
    (ht : ∀ i, t (e i) = F.val.map (homOfLE h).op (s i)) :
    IsCompactOperator (complexHolomorphicSectionQuotientRestriction F h e s t ht) := by
  classical
  unfold complexHolomorphicSectionQuotientRestriction
  dsimp only
  apply isCompactOperator_inducedQuotientMap
  unfold restrictHolomorphicCoefficientTuple
  exact isCompactOperator_restrictCoefficientTuple _ _
    (isCompactOperator_complexHolomorphicContinuousRestriction c hU hK hKU)

end Langlands.Cohomology.ArtinComparison
