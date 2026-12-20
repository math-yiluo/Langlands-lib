import Langlands.Global.HermitianPlaneProjection
import Langlands.Global.HermitianRationalLevel
import Langlands.Global.PhaseThetaMeasure
import Langlands.Global.RankinSelberg.UnfoldingMeasure

/-! # Unfolding the punctured theta measure for a diagonal block with a hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module MeasureTheory MeasureTheory.Measure Set
open scoped TensorProduct Classical ENNReal Pointwise
namespace Langlands.Global.WeilSiegel
open LeftCosetSpace RankinSelbergGlobal.Unfolding

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "V" => ((ι → D) × D × D)
local notation "Q" => extendedFramePair θ c
local notation "U" => pairingIsometries ℚ (extendedFramePair θ c)

/-- Use minus half the level in the hyperbolic plane vector. -/
def planeParameter (i : rationalLevels θ) : D := (2:ℚ)⁻¹ • (-(i:D))

theorem planeParameter_level (i : rationalLevels θ) :
    -(planeParameter θ i + θ (planeParameter θ i)) = (i:D) := by
  have hi : θ (i:D) = (i:D) := sub_eq_zero.mp i.property
  rw [planeParameter,θ.apply_smul,map_neg,hi,← add_smul,show (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 by norm_num,
    one_smul,neg_neg]

theorem extendedFramePair_swap (hc : ∀ i, θ (c i) = c i) (x y : V) : θ (Q x y) = Q y x := by
  simp [extendedFramePair,diagonalPair_swap θ c hc,θ.apply_mul,add_comm]

/-- Rational vectors of given value with the origin removed even on the zero level. -/
def rationalPlaneFiber (i : rationalLevels θ) := {x : V // x ≠ 0 ∧ Q x x = (i:D)}

instance [Module.Finite ℚ D] (i : rationalLevels θ) : Countable (rationalPlaneFiber θ c i) := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  unfold rationalPlaneFiber
  infer_instance

private theorem rationalPlaneFiber_ext {u w : Σ i, rationalPlaneFiber θ c i}
    (h : u.2.val = w.2.val) : u = w := by
  rcases u with ⟨i,x,hx,he⟩
  rcases w with ⟨l,y,hy,hf⟩
  change x = y at h
  subst y
  have hil : i = l := Subtype.ext (he.symm.trans hf)
  subst l
  rfl

variable (hc : ∀ i, θ (c i) = c i)

/-- Partition the punctured lattice by the value of the pairing. -/
def rationalPlaneFiberEquiv : (Σ i, rationalPlaneFiber θ c i) ≃ {γ : planeVectorLattice ι D // γ ≠ 0} where
  toFun u := ⟨planeVectorLatticeEquiv u.2.val,
    (map_ne_zero_iff planeVectorLatticeEquiv planeVectorLatticeEquiv.injective).mpr u.2.property.1⟩
  invFun γ :=
    let x := planeVectorLatticeEquiv.symm γ.val
    let i : rationalLevels θ := ⟨Q x x,sub_eq_zero.mpr (extendedFramePair_swap θ c hc x x)⟩
    ⟨i,x,(map_ne_zero_iff planeVectorLatticeEquiv.symm planeVectorLatticeEquiv.symm.injective).mpr
      γ.property,rfl⟩
  left_inv u := rationalPlaneFiber_ext θ c (planeVectorLatticeEquiv.symm_apply_apply u.2.val)
  right_inv γ := Subtype.ext (planeVectorLatticeEquiv.apply_symm_apply γ.val)

variable [Nontrivial D] (hu : ∀ i, IsUnit (c i)) (hd : ∀ t : D, t ≠ 0 → IsUnit t)
    (i : rationalLevels θ)
local notation "b" => planeParameter θ i
local notation "v" => planeLevelVector (ι := ι) θ (b)
local notation "L" => planeVectorStabilizer θ c (b)

theorem planeRepresentative_mem : v ≠ 0 ∧ Q v v = (i:D) := by
  refine ⟨fun h => one_ne_zero (congrArg (fun z : V => z.2.1) h),?_⟩
  convert planeParameter_level θ i using 1
  simp [extendedFramePair,planeLevelVector,diagonalPair,map_neg,add_comm,neg_add_rev]

omit [Nontrivial D] in
include hc hu hd in
private theorem exists_planeTransport (x : rationalPlaneFiber θ c i) : ∃ g : U, g.val v = x.val :=
  exists_planeIsometry θ c hc hu hd (2:ℚ)⁻¹ (by norm_num) (b) x.val x.property.1
    (x.property.2.trans (planeParameter_level θ i).symm)

/-- A left coset representative whose inverse carries the plane vector to `x`. -/
def planeTransport (x : rationalPlaneFiber θ c i) : U :=
  (exists_planeTransport θ c hc hu hd i x).choose⁻¹

local notation "r" => planeTransport θ c hc hu hd i
omit [Nontrivial D] in
include hc hu hd in
theorem planeTransport_inv (x : rationalPlaneFiber θ c i) : (r x).val.symm v = x.val :=
  (exists_planeTransport θ c hc hu hd i x).choose_spec

local notation "G" => adelicPlaneIsometries θ c
local notation "j" => planeIsometryDiagonal θ c
include hc hu hd in
theorem existsUnique_planeTransport_map (g : G) (hg : g ∈ (j).range) :
    ∃! x : rationalPlaneFiber θ c i, g * (j (r x))⁻¹ ∈ (L).map (j) := by
  obtain ⟨y,rfl⟩ := hg
  simp only [← map_inv,← map_mul,Subgroup.mem_map,(planeIsometryDiagonal_injective θ c).eq_iff,
    exists_eq_right]
  have he (x : rationalPlaneFiber θ c i) : y * (r x)⁻¹ ∈ L ↔ x.val = y.val.symm v := by
    change y.val ((r x).val.symm v) = v ↔ _
    rw [planeTransport_inv,LinearEquiv.eq_symm_apply]
  have hv : y.val.symm v ≠ 0 :=
    (map_ne_zero_iff y.val.symm y.val.symm.injective).mpr (planeRepresentative_mem θ c i).1
  have hi : Q (y.val.symm v) (y.val.symm v) = (i:D) :=
    ((y⁻¹ : U).property v v).trans (planeRepresentative_mem θ c i).2
  exact ⟨⟨_,hv,hi⟩,(he _).mpr rfl,fun x hx => Subtype.ext ((he x).mp hx)⟩

variable [Module.Finite ℚ D]
local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
local notation "s" => planeIsometryDomain θ c
local notation "P" => planeProjection θ c (b)
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
attribute [local instance] planeIsometriesOver_locallyCompact planeStabilizer_locallyCompact
  planeStabilizer_secondCountable
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space A := (planeCoefficientCoordinates (D := D) ℝ).symm.t2Space
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology A :=
  (planeCoefficientCoordinates (D := D) ℝ).secondCountableTopology
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology

/-- The Borel domain obtained by unfolding the ambient domain over one level. -/
def planeOrbitDomain : Set G := ⋃ x : rationalPlaneFiber θ c i, j (r x) • s

include hc hu hd in
theorem planeOrbitDomain_strict : MeasurableSet (planeOrbitDomain θ c hc hu hd i) ∧
    ∀ y, ∃! g : (L).map (j), (g : G) * y ∈ planeOrbitDomain θ c hc hu hd i := by
  have h := isDiscrete_planeIsometryDiagonal θ c
  refine ⟨MeasurableSet.iUnion fun x => (measurableSet_fundamentalDomain _ h).const_smul (j (r x)),?_⟩
  apply existsUnique_mem_iUnion_smul (Γ := (j).range) _ (fundamentalDomain_unique _ h)
    (fun x => j (r x)) (fun _ => ⟨_,rfl⟩) (existsUnique_planeTransport_map θ c hc hu hd i)
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

/-- Average the nonzero vector counting measure on the ambient domain. -/
def planeThetaMeasure (μ : Measure G) : Measure Z :=
  puncturedThetaMeasure (planeVectorLattice ι D) (μ.restrict (s))
    (fun g => (adelicPlaneAction θ c g).toHomeomorph.toMeasurableEquiv)

include hc hu hd in
theorem planeThetaMeasure_eq_sum (μ : Measure G) [μ.IsHaarMeasure] :
    planeThetaMeasure θ c μ = Measure.sum fun l : rationalLevels θ =>
      (μ.restrict (planeOrbitDomain θ c hc hu hd l)).map (planeProjection θ c (planeParameter θ l)) := by
  let : LocallyCompactSpace G := by infer_instance
  let : SigmaCompactSpace G := by infer_instance
  have : SFinite μ := by infer_instance
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  let T := fun g => (adelicPlaneAction θ c g).toHomeomorph.toMeasurableEquiv
  let Λ := planeVectorLattice ι D
  let Y := {γ : Λ // γ ≠ 0}
  have hT : Measurable (fun z : G × Y => T z.1 z.2.val) :=
    measurable_from_prod_countable_left fun γ => (continuous_adelicPlaneAction θ c γ.val).measurable
  ext S hA
  rw [planeThetaMeasure,puncturedThetaMeasure,Measure.map_apply hT hA,
    Measure.prod_apply_symm (hT hA),lintegral_count,Measure.sum_apply _ hA,
    ← (rationalPlaneFiberEquiv θ c hc).tsum_eq,ENNReal.tsum_sigma']
  refine tsum_congr fun l => ?_
  let f := planeProjection θ c (planeParameter θ l)
  have hf : Measurable f := (continuous_adelicPlaneAction θ c _).measurable
  let ρ := fun x => j (planeTransport θ c hc hu hd l x)
  have h := isDiscrete_planeIsometryDiagonal θ c
  have hs : MeasurableSet (s) := measurableSet_fundamentalDomain _ h
  have hr := pairwise_disjoint_smul («s» := s) (fundamentalDomain_unique _ h) ρ (fun x => ⟨_,rfl⟩)
    (existsUnique_planeTransport_map θ c hc hu hd l)
  change _ = (μ.restrict (⋃ x, ρ x • s)).map f S
  rw [Measure.map_apply hf hA,Measure.restrict_apply (hf hA),inter_iUnion,
    measure_iUnion (fun x y hxy => (hr hxy).mono inter_subset_right inter_subset_right)
      (fun x => (hf hA).inter (hs.const_smul (ρ x)))]
  refine tsum_congr fun x => ?_
  rw [← measure_preimage_mul μ (ρ x),Measure.restrict_apply' hs]
  apply congrArg μ
  ext y
  change (adelicPlaneAction θ c y (planeVectorDiagonal x.val) ∈ S ∧ y ∈ s) ↔
    (adelicPlaneAction θ c (j (planeTransport θ c hc hu hd l x) * y)
      (planeVectorDiagonal (planeLevelVector θ (planeParameter θ l))) ∈ S ∧ ρ x * y ∈ ρ x • s)
  rw [adelicPlaneAction_mul,adelicPlaneAction_diagonal,planeTransport_inv,
    mem_smul_set_iff_inv_smul_mem,smul_eq_mul,inv_mul_cancel_left]

include hc hu hd in
/-- Product integration at each level unfolds the punctured theta measure
with the full stabilizer masses as coefficients. -/
theorem planeThetaMeasure_unfold (μ : Measure G) [μ.IsHaarMeasure]
    (κ : ∀ l : rationalLevels θ, Measure (adelicPlaneStabilizer θ c (planeParameter θ l)))
    [∀ l, (κ l).IsHaarMeasure]
    (ξ : rationalLevels θ → Measure (adelicPlaneSpace ι D)) [∀ l, SFinite (ξ l)]
    (hp : ∀ l, IsOrbitProduct (adelicPlaneInclusion θ c (planeParameter θ l)) μ (κ l) (ξ l)
      (planeProjection θ c (planeParameter θ l))) :
    planeThetaMeasure θ c μ = Measure.sum fun l =>
      κ l (fundamentalDomain _ (isDiscrete_planeDiagonal θ c (planeParameter θ l))) • ξ l := by
  rw [planeThetaMeasure_eq_sum θ c hc hu hd]
  apply congrArg Measure.sum
  funext l
  obtain ⟨hs,ht⟩ := planeOrbitDomain_strict θ c hc hu hd l
  exact planeProjection_map_restrict θ c _ μ (κ l) (ξ l) (hp l) _ hs ht

end Langlands.Global.WeilSiegel
