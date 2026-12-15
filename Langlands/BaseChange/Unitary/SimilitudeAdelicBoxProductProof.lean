import Langlands.BaseChange.Unitary.SimilitudeAdelicBoxProduct
import Langlands.BaseChange.Unitary.SimilitudeSplitOrbitalProductProof
import Langlands.Global.AdelicL2CommonLevel

/-! # Splitting the adelic orbital integral at the retained places -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 2200000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "Xv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
set_option hygiene false in local notation "π" => fun v : V => atPlace k G (Sum.inr v)

private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩

namespace AdelicBox

variable (R : Finset V)

private abbrev H : Option R → Type
  | none => Y
  | some v => Xv v.val

local notation "L" => H k G R
local notation "T" => (Finset.univ.disjSum R : Finset (Place k))
local notation "J" => awayKernel k G T
private local instance : ∀ i, Group (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, TopologicalSpace (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, IsTopologicalGroup (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, T2Space (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, LocallyCompactSpace (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, SecondCountableTopology (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, MeasurableSpace (L i) := by
  intro i
  cases i <;> infer_instance
private local instance : ∀ i, BorelSpace (L i) := by
  intro i
  cases i <;> infer_instance

private def proj : X →ₜ* (∀ i, L i) where
  toFun x := fun i => match i with
    | none => infinite k G x
    | some v => π v.val x
  map_one' := by funext i; cases i <;> exact map_one _
  map_mul' x y := by funext i; cases i <;> exact map_mul _ x y
  continuous_toFun := continuous_pi fun i => by
    cases i with
    | none => exact (infinite k G).continuous
    | some v => exact (π v.val).continuous

private def evalAt (i : Option R) : (∀ j, L j) →ₜ* L i where
  toFun a := a i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

private def unpack (i : Place k) (hi : i ∈ T) : (∀ j, L j) →ₜ* PlaceGroupPoints k G i := by
  cases i with
  | inl w =>
    exact (InfiniteAdelicGroupPoints.atPlace k G w).comp (evalAt k G R none)
  | inr v => exact evalAt k G R (some ⟨v, Finset.inr_mem_disjSum.mp hi⟩)

private def insertHom : (∀ i, L i) →ₜ* X :=
  (finiteSetInsertion k G T).comp {
    toFun := fun a i => unpack k G R i i.property a
    map_one' := funext fun i => map_one (unpack k G R i i.property)
    map_mul' := fun x y => funext fun i => map_mul (unpack k G R i i.property) x y
    continuous_toFun := continuous_pi fun i => (unpack k G R i i.property).continuous }

omit [NumberField k] [LocallyOfFiniteType G.X.hom] in
private theorem inf_ext {x y : Y} (h : ∀ w, InfiniteAdelicGroupPoints.atPlace k G w x =
    InfiniteAdelicGroupPoints.atPlace k G w y) : x = y := by
  apply (InfiniteAdelicGroupPoints.completions k G).injective
  funext w
  exact h w

omit [LocallyOfFiniteType G.X.hom] in
private theorem inf_eq (x : X) (w : NumberField.InfinitePlace k) :
    InfiniteAdelicGroupPoints.atPlace k G w (infinite k G x) = atPlace k G (.inl w) x :=
  (atInfinitePlace_eq_atPlace_infinite k G w x).symm

omit [LocallyOfFiniteType G.X.hom] in
private theorem section_proj (a : ∀ i, L i) : proj k G R (insertHom k G R a) = a := by
  funext i
  change proj k G R (finiteSetInsertion k G T (fun j => unpack k G R j j.property a)) i = _
  cases i with
  | none =>
    change infinite k G (finiteSetInsertion k G T (fun j => unpack k G R j j.property a)) = a none
    apply inf_ext k G
    intro w
    rw [inf_eq, atPlace_finiteSetInsertion_of_mem k G T _
      (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))]
    rfl
  | some v =>
    exact atPlace_finiteSetInsertion_of_mem k G T
      (fun j => unpack k G R j j.property a) (Finset.inr_mem_disjSum.mpr v.property)

omit [LocallyOfFiniteType G.X.hom] in
private theorem ker_proj (x : X) : x ∈ J ↔ proj k G R x = 1 := by
  constructor
  · intro h
    funext i
    cases i with
    | none =>
      apply inf_ext k G
      intro w
      change InfiniteAdelicGroupPoints.atPlace k G w (infinite k G x) =
        InfiniteAdelicGroupPoints.atPlace k G w 1
      rw [inf_eq, map_one]
      exact h _ (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))
    | some v => exact h _ (Finset.inr_mem_disjSum.mpr v.property)
  · rintro h (w|v) hi
    · have hx : infinite k G x = 1 := congrFun h none
      rw [← inf_eq, hx, map_one]
      rfl
    · exact congrFun h (some ⟨v, Finset.inr_mem_disjSum.mp hi⟩)

private def decomp : ((∀ i, L i) × J) ≃ₜ* X :=
  splitMulHomeomorph (proj k G R) (insertHom k G R) J (section_proj k G R) (ker_proj k G R)
    fun a b => commute_finiteSetInsertion k G T (fun i => unpack k G R i i.property a) b

omit [LocallyOfFiniteType G.X.hom] in
private theorem outside (x : X) {v : V} (hv : v ∉ R) :
    π v ((decomp k G R).symm x).2.val = π v x := by
  change π v ((finiteSetInsertion k G T (fun i => unpack k G R i i.property (proj k G R x)))⁻¹ * x) = _
  rw [map_mul, map_inv, atPlace_finiteSetInsertion_of_not_mem k G T _
    (fun h => hv (Finset.inr_mem_disjSum.mp h)), inv_one, one_mul]

local notation "D" => decomp k G R

omit [LocallyOfFiniteType G.X.hom] in
private theorem outside_ext {a b : J} (h : ∀ v ∉ R, π v a.val = π v b.val) : a = b := by
  apply Subtype.ext
  apply ext_atPlace k G
  intro i
  by_cases hi : i ∈ T
  · exact (a.property i hi).trans (b.property i hi).symm
  cases i with
  | inl w => exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))).elim
  | inr v => exact h v (fun hv => hi (Finset.inr_mem_disjSum.mpr hv))

variable (Θ : X →* X) (θ : ∀ i, PlaceGroupPoints k G i →* PlaceGroupPoints k G i)
  (σ : Y →* Y) (hloc : ∀ x i, atPlace k G i (Θ x) = θ i (atPlace k G i x))

private def twists : ∀ i, L i →* L i
  | none => σ
  | some v => θ (.inr v.val)

omit [LocallyOfFiniteType G.X.hom] in
private theorem decomp_twist (hinf : ∀ x, infinite k G (Θ x) = σ (infinite k G x))
    (p : (∀ i, L i) × J) : Θ (D p) = D (piTwist (twists k G R θ σ) p.1,
      awayKernelTwist Θ θ hloc p.2) := by
  obtain ⟨x, rfl⟩ := ((D).symm).surjective p
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply (D).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Prod.ext
  · funext i
    cases i with
    | none => exact hinf x
    | some v => exact hloc x (.inr v.val)
  · apply outside_ext k G R
    intro v hv
    change π v ((D).symm (Θ x)).2.val = π v (Θ ((D).symm x).2.val)
    rw [outside k G R _ hv, hloc, hloc, outside k G R _ hv]

variable {S : Finset V} (U : SimilitudeTensorLevel k G S)

private def levels : ∀ i, Subgroup (PlaceGroupPoints k G i)
  | .inl _ => ⊤
  | .inr v => (U.level v).toSubgroup

private theorem integral : IsUniformlyIntegral k G (levels k G U) := by
  let C : Subgroup (FiniteAdelicGroupPoints k G) := {
    carrier := {x | ∀ v, finiteTensorProjection k G v x ∈ U.level v}
    one_mem' := fun v => by rw [map_one]; exact (U.level v).one_mem
    mul_mem' := fun {x y} hx hy v => by rw [map_mul]; exact (U.level v).mul_mem (hx v) (hy v)
    inv_mem' := fun {x} hx v => by rw [map_inv]; exact (U.level v).inv_mem (hx v) }
  apply isUniformlyIntegral_of_le_finiteLocalImage (C := C) U.compactProduct
  intro v z hz
  refine ⟨finite k G (ofPlace k G (.inr v) z), ?_, ?_⟩
  · intro w
    rw [finiteTensorProjection_finite]
    by_cases h : w = v
    · subst w
      rw [atPlace_ofPlace_same]
      exact hz
    · rw [atPlace_ofPlace_of_ne k G _ _ (fun e => h (Sum.inr.inj e))]
      exact (U.level w).one_mem
  · change finiteTensorProjection k G v (finite k G _) = z
    rw [finiteTensorProjection_finite, atPlace_ofPlace_same]

private theorem unit_iff (b : J) : b ∈ awayUnitSubgroup (levels k G U) ↔
    ∀ v ∉ R, π v b.val ∈ U.level v := by
  constructor
  · exact fun h v hv => h (.inr v) (fun e => hv (Finset.inr_mem_disjSum.mp e))
  · rintro h (w|v) hi
    · exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))).elim
    · exact h v (fun e => hi (Finset.inr_mem_disjSum.mpr e))

private def units : OpenSubgroup J where
  toSubgroup := awayUnitSubgroup (levels k G U)
  isOpen' := by
    convert U.openProduct.preimage ((finite k G).continuous.comp
      (continuous_subtype_val : Continuous (fun b : J => b.val))) using 1
    ext b
    change b ∈ awayUnitSubgroup (levels k G U) ↔ ∀ v, finiteTensorProjection k G v
      (finite k G b.val) ∈ U.level v
    rw [unit_iff]
    simp only [finiteTensorProjection_finite]
    refine ⟨fun h v => ?_, fun h v _ => h v⟩
    by_cases hv : v ∈ R
    · rw [b.property _ (Finset.inr_mem_disjSum.mpr hv)]
      exact (U.level v).one_mem
    · exact h v hv

private theorem units_iff (x : X) : ((D).symm x).2 ∈ units k G R U ↔ ∀ v ∉ R, π v x ∈ U.level v := by
  refine (unit_iff k G R U _).trans ?_
  exact forall_congr' fun v => forall_congr' fun hv => by rw [outside k G R x hv]

private theorem compact_units : IsCompact (units k G R U : Set J) := by
  apply isCompact_awayUnitSubgroup («T» := T) _ (integral k G U)
  rintro (w|v) hi
  · exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))).elim
  · exact U.compactLevel v

private def measures : ∀ i, Measure (L i)
  | none => U.infiniteMeasure
  | some v => U.localMeasure v.val

omit [LocallyOfFiniteType G.X.hom] in
private theorem coords (A : ∀ i, Set (L i)) (B : ∀ v, Set (Xv v))
    (hB : ∀ v : R, B v.val = A (some v)) (x : X) :
    (∀ i, ((D).symm x).1 i ∈ A i) ↔ infinite k G x ∈ A none ∧ ∀ v ∈ R, π v x ∈ B v := by
  constructor
  · refine fun h => ⟨h none, fun v hv => ?_⟩
    exact (hB ⟨v, hv⟩).symm ▸ h (some ⟨v, hv⟩)
  · rintro ⟨ha, hb⟩ (_|v)
    · exact ha
    · rw [← hB v]
      exact hb v.val v.property

private theorem ambient (hSR : S ⊆ R) (A : ∀ i, Set (L i)) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.haar : Measure X) {x | (∀ i, ((D).symm x).1 i ∈ A i) ∧ ((D).symm x).2 ∈ units k G R U} =
      ∏ i, measures k G R U i (A i) := by
  classical
  let : MeasurableSpace (FiniteAdelicGroupPoints k G) := borel _
  let : BorelSpace (FiniteAdelicGroupPoints k G) := ⟨rfl⟩
  let := U.finiteHaar
  let := U.infiniteHaar
  let B : ∀ v, Set (Xv v) := fun v => if h : v ∈ R then A (some ⟨v, h⟩) else Set.univ
  have hB (v : R) : B v.val = A (some v) := dite_eq_left v.property
  have hm (v) (hv : v ∈ R) : MeasurableSet (B v) := by
    dsimp only [B]
    rw [dite_eq_left hv]
    exact hA _
  let C : Set (FiniteAdelicGroupPoints k G) := {x |
    (∀ v ∈ R, finiteTensorProjection k G v x ∈ B v) ∧
    (∀ v ∉ R, finiteTensorProjection k G v x ∈ U.level v)}
  have hC : MeasurableSet C := by
    have : Countable V := finitePlace_countable k
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun v => MeasurableSet.iInter fun hv =>
      (hm v hv).preimage (finiteTensorProjection k G v).continuous.measurable).inter
      (MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
        (U.level v).isOpen.measurableSet.preimage (finiteTensorProjection k G v).continuous.measurable)
  have he : {x : X | (∀ i, ((D).symm x).1 i ∈ A i) ∧ ((D).symm x).2 ∈ units k G R U} =
      (split k G) ⁻¹' ((A none : Set Y) ×ˢ C) := by
    ext x
    change _ ∧ _ ↔ infinite k G x ∈ A none ∧ finite k G x ∈ C
    rw [coords k G R A B hB, units_iff, and_assoc]
    simp only [C, Set.mem_ofPred_eq, finiteTensorProjection_finite]
  rw [he, ← Measure.map_apply (show Measurable (split k G) from (split k G).continuous.measurable) ((hA none).prod hC),
    U.productMeasure, Measure.prod_prod, Fintype.prod_option]
  change U.infiniteMeasure (A none) * U.finiteMeasure C = _
  rw [show U.finiteMeasure C = _ from U.finiteProductMeasure R hSR B hm,
    ← Finset.prod_coe_sort R (fun v => U.localMeasure v (B v))]
  refine congrArg (U.infiniteMeasure (A none) * ·) (Finset.prod_congr rfl ?_)
  intro v _
  rw [hB v]
  rfl

private def locals (m : SimilitudeLocalOrbitalMeasures σ U.infiniteMeasure)
    (n : ∀ v, SimilitudeLocalOrbitalMeasures (θ (.inr v)) (U.localMeasure v)) :
    ∀ i, SimilitudeLocalOrbitalMeasures (twists k G R θ σ i) (measures k G R U i)
  | none => m
  | some v => n v.val

private def boxes (A : Set Y) (B : ∀ v, Set (Xv v)) : ∀ i, Set (L i)
  | none => A
  | some v => B v.val

private def tests (F : Y → ℂ) (f : ∀ v, Xv v → ℂ) : ∀ i, L i → ℂ
  | none => F
  | some v => f v.val

private theorem test_eq (F : Y → ℂ) (f : ∀ v, Xv v → ℂ) :
    (fun z : X => (∏ i, tests k G R F f i (((D).symm z).1 i)) *
      (units k G R U : Set J).indicator (fun _ => (1 : ℂ)) ((D).symm z).2) =
    (fun z => F (infinite k G z) * (∏ v ∈ R, f v (π v z)) *
      {w : X | ∀ v ∉ R, π v w ∈ U.level v}.indicator (fun _ => (1 : ℂ)) z) := by
  funext z
  rw [Fintype.prod_option, ← Finset.prod_coe_sort R (fun v => f v (π v z))]
  apply congrArg (F (infinite k G z) * (∏ v : R, f v.val (π v.val z)) * ·)
  by_cases h : ∀ v ∉ R, π v z ∈ U.level v
  · exact (Set.indicator_of_mem ((units_iff k G R U z).mpr h) _).trans
      (Set.indicator_of_mem (show z ∈ {w : X | ∀ v ∉ R, π v w ∈ U.level v} from h) (fun _ => (1 : ℂ))).symm
  · rw [Set.indicator_of_notMem (mt (units_iff k G R U z).mp h),
      Set.indicator_of_notMem (show z ∉ {w : X | ∀ v ∉ R, π v w ∈ U.level v} from h)]

private theorem box_eq (x : X) (A : Set Y) (B : ∀ v, Set (Xv v)) :
    {c : twistedCentralizer Θ x | (∀ i, ((D).symm c.val).1 i ∈ boxes k G R A B i) ∧
      ((D).symm c.val).2 ∈ units k G R U} = similitudeCentralizerBox k G U Θ x R A B := by
  ext c
  simp only [Set.mem_ofPred_eq, similitudeCentralizerBox, coords k G R (boxes k G R A B) B
    (fun _ => rfl), units_iff, and_assoc]
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem factor : SimilitudeAdelicBoxProduct k G := by
  intro S U R hSR Θ θ σ hΘ hθ hσ hloc hinf x hcomm htail m n M hM hMr ν hright hν A B hA hB F f
  let d := decomp k G R
  let W := units k G R U
  let τ := awayKernelTwist («T» := Finset.univ.disjSum R) Θ θ hloc
  have hτ : ∀ z ∈ W, τ z ∈ W := by
    intro z hz
    apply (unit_iff k G R U _).mpr
    intro v hv
    change π v (Θ z.val) ∈ U.level v
    rw [hloc]
    exact (htail v hv).1 _ ((unit_iff k G R U _).mp hz v hv)
  have hx : (d.symm x).2 ∈ W := (units_iff k G R U x).mpr fun v hv => (htail v hv).2.1
  have hcos : IsTwistedCosetCondition τ (d.symm x).2 (W : Set _) := by
    apply isTwistedCosetCondition_awayUnit (levels k G U) Θ θ hloc (integral k G U)
    rintro (w|v) hi
    · exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))).elim
    · have hv : v ∉ R := fun e => hi (Finset.inr_mem_disjSum.mpr e)
      rw [outside k G R x hv]
      exact (htail v hv).2.2
  have hc : ∀ i, Continuous (twists k G R θ σ i) := by
    rintro (_|v)
    · exact hσ
    · exact hθ _
  have hb : ∀ i, MeasurableSet (boxes k G R A B i) := by
    rintro (_|v)
    · exact hA
    · exact hB _ v.property
  let : LocallyCompactSpace (awayKernel k G (Finset.univ.disjSum R)) :=
    (isClosed_awayKernel k G (Finset.univ.disjSum R)).locallyCompactSpace
  let : SecondCountableTopology (awayKernel k G (Finset.univ.disjSum R)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : BorelSpace (awayKernel k G (Finset.univ.disjSum R)) := Subtype.borelSpace _
  have e := similitudeSplitOrbitalProduct d (twists k G R θ σ) τ Θ hc
    (continuous_awayKernelTwist Θ θ hloc hΘ) (decomp_twist k G R Θ θ σ hloc hinf)
    x (d.symm x).1 (d.symm x).2 rfl hcomm W (compact_units k G R U) hτ hx hcos
    (measures k G R U) (locals k G R θ σ U m n) Measure.haar (ambient k G R U hSR)
    M ν hν (boxes k G R A B) hb (tests k G R F f)
  dsimp only [d, W] at e
  rw [box_eq, test_eq, Fintype.prod_option, Fintype.prod_option
    (fun i => (locals k G R θ σ U m n i).value (tests k G R F f i) (((decomp k G R).symm x).1 i))] at e
  rw [← Finset.prod_coe_sort R (fun v => (((n v).centralizer (π v x) (Subtype.val ⁻¹' B v)).toReal : ℂ)),
    ← Finset.prod_coe_sort R (fun v => (n v).value (f v) (π v x))]
  exact e

end AdelicBox

/-- The orbital integral weighted by the mass of the adelic centralizer box
factors at the retained finite places and at infinity. -/
theorem similitudeAdelicBoxProduct : SimilitudeAdelicBoxProduct k G := AdelicBox.factor k G

end Langlands.BaseChange.Unitary
