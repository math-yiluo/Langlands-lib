import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellExhaustion

/-! # Exhaustion of integrals over families of adeles by integrality conditions

For a finite index type `ι`, this module decomposes the set of families `Y : ι → 𝔸_F` that are
integral at every finite place outside `A ∪ {v}` into the translates, indexed by
`(ι → F_v) / (ι → 𝒪_v)`, of the set of families integral outside `A`. It then exhausts the
integral of an integrable function over all families by these sets. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Global.AdelicCoordinateExhaustion

open MeasureTheory NumberField Filter
open CuspidalPairEisenstein.OpenCellExhaustion (localAdele finiteProjection_localAdele
  finiteProjection_localAdele_of_ne localAdele_add)

variable {F : Type u} [Field F] [NumberField F] (ι : Type*)

/-- The set `U_S` of families `Y : ι → 𝔸_F` whose coordinates have integral component at every
finite place `v ∉ S`. No condition is imposed at the places of `S` or at the archimedean
places. -/
def integralOutside (S : Finset (FinitePlace F)) : Set (ι → Adeles F) :=
  {Y | ∀ v ∉ S, ∀ i, finiteProjection F v (Y i) ∈ v.adicCompletionIntegers F}

/-- The families `ι → 𝒪_v` of integers of `F_v`, as an additive subgroup of `ι → F_v`. -/
def localIntegers (v : FinitePlace F) : AddSubgroup (ι → FiniteCompletion F v) where
  carrier := {y | ∀ i, y i ∈ v.adicCompletionIntegers F}
  zero_mem' _ := (v.adicCompletionIntegers F).zero_mem
  add_mem' hy hz i := (v.adicCompletionIntegers F).add_mem _ _ (hy i) (hz i)
  neg_mem' hy i := (v.adicCompletionIntegers F).neg_mem _ (hy i)

/-- The quotient `(ι → F_v) / (ι → 𝒪_v)`. -/
abbrev LocalQuotient (v : FinitePlace F) :=
  (ι → FiniteCompletion F v) ⧸ localIntegers ι v

variable {ι}

theorem mem_integralOutside_iff (S : Finset (FinitePlace F)) (Y : ι → Adeles F) :
    Y ∈ integralOutside ι S ↔
      ∀ v ∉ S, ∀ i, finiteProjection F v (Y i) ∈ v.adicCompletionIntegers F :=
  Iff.rfl

theorem mem_localIntegers_iff (v : FinitePlace F) (y : ι → FiniteCompletion F v) :
    y ∈ localIntegers ι v ↔ ∀ i, y i ∈ v.adicCompletionIntegers F :=
  Iff.rfl

theorem integralOutside_mono {S S' : Finset (FinitePlace F)} (h : S ⊆ S') :
    integralOutside ι S ⊆ integralOutside ι S' :=
  fun _ hY v hv => hY v (fun hvS => hv (h hvS))

/-- The family with coordinates `y` at the finite place `v` and `0` at every other place. -/
def localFamily (v : FinitePlace F) (y : ι → FiniteCompletion F v) : ι → Adeles F :=
  fun i => localAdele v (y i)

/-- The coordinates at the finite place `v` of a family of adeles. -/
def component (v : FinitePlace F) (Y : ι → Adeles F) : ι → FiniteCompletion F v :=
  fun i => finiteProjection F v (Y i)

theorem component_add (v : FinitePlace F) (Y Z : ι → Adeles F) :
    component v (Y + Z) = component v Y + component v Z := by
  funext i
  exact map_add (finiteProjection F v) (Y i) (Z i)

theorem component_sub (v : FinitePlace F) (Y Z : ι → Adeles F) :
    component v (Y - Z) = component v Y - component v Z := by
  funext i
  exact map_sub (finiteProjection F v) (Y i) (Z i)

@[simp] theorem component_localFamily (v : FinitePlace F) (y : ι → FiniteCompletion F v) :
    component v (localFamily v y) = y := by
  funext i
  exact finiteProjection_localAdele v (y i)

theorem component_localFamily_of_ne {v w : FinitePlace F} (h : w ≠ v)
    (y : ι → FiniteCompletion F v) : component w (localFamily v y) = 0 := by
  funext i
  exact finiteProjection_localAdele_of_ne h (y i)

theorem localFamily_add (v : FinitePlace F) (y z : ι → FiniteCompletion F v) :
    localFamily v (y + z) = localFamily v y + localFamily v z := by
  funext i
  exact localAdele_add v (y i) (z i)

section Topology

variable [Finite ι]

theorem isOpen_localIntegers (v : FinitePlace F) :
    IsOpen (localIntegers ι v : Set (ι → FiniteCompletion F v)) := by
  have h : (localIntegers ι v : Set (ι → FiniteCompletion F v)) =
      ⋂ i, (fun y : ι → FiniteCompletion F v => y i) ⁻¹'
        (v.adicCompletionIntegers F : Set (FiniteCompletion F v)) := by
    ext y
    simp only [SetLike.mem_coe, mem_localIntegers_iff, Set.mem_iInter, Set.mem_preimage]
  rw [h]
  exact isOpen_iInter_of_finite fun i => (Valued.isOpen_integer _).preimage (continuous_apply i)

instance countable_localQuotient (v : FinitePlace F) : Countable (LocalQuotient ι v) := by
  have := finiteCompletion_separableSpace F v
  have : DiscreteTopology (LocalQuotient ι v) :=
    QuotientAddGroup.discreteTopology (isOpen_localIntegers v)
  have : TopologicalSpace.SeparableSpace (LocalQuotient ι v) :=
    (QuotientAddGroup.isQuotientMap_mk _).separableSpace
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

end Topology

theorem continuous_finiteProjection (v : FinitePlace F) :
    Continuous (finiteProjection F v) :=
  (RestrictedProduct.continuous_eval v).comp continuous_snd

/-- The translate of `integralOutside ι A` by the family placed at `v` of the chosen
representative of `y`. -/
def cell (A : Finset (FinitePlace F)) (v : FinitePlace F) (y : LocalQuotient ι v) :
    Set (ι → Adeles F) :=
  (fun Z => localFamily v (Quotient.out y) + Z) '' integralOutside ι A

theorem iUnion_cell (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A) :
    (⋃ y, cell A v y) = integralOutside ι (Finset.cons v A hv) := by
  ext Y
  simp only [Set.mem_iUnion, cell, Set.mem_image]
  constructor
  · rintro ⟨y, Z, hZ, rfl⟩ w hw i
    rw [Finset.mem_cons, not_or] at hw
    show component w (localFamily v (Quotient.out y) + Z) i ∈ _
    rw [component_add, component_localFamily_of_ne hw.1, zero_add]
    exact hZ w hw.2 i
  · intro hY
    let y : LocalQuotient ι v := QuotientAddGroup.mk (component v Y)
    refine ⟨y, Y - localFamily v (Quotient.out y), fun w hw i => ?_, add_sub_cancel _ _⟩
    show component w (Y - localFamily v (Quotient.out y)) i ∈ _
    rw [component_sub]
    by_cases hwv : w = v
    · subst hwv
      rw [component_localFamily]
      have hy : (QuotientAddGroup.mk (Quotient.out y) : LocalQuotient ι w) =
          QuotientAddGroup.mk (component w Y) := Quotient.out_eq y
      rw [QuotientAddGroup.eq] at hy
      have h := (mem_localIntegers_iff w _).1 hy i
      have e : (component w Y - Quotient.out y) i = (-Quotient.out y + component w Y) i := by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        ring
      rw [e]
      exact h
    · rw [component_localFamily_of_ne hwv, sub_zero]
      exact hY w (by rw [Finset.mem_cons, not_or]; exact ⟨hwv, hw⟩) i

theorem pairwise_disjoint_cell (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A) :
    Pairwise (Function.onFun Disjoint (cell (ι := ι) A v)) := by
  intro y y' hyy'
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨Z, hZ, rfl⟩ ⟨Z', hZ', h⟩
  apply hyy'
  have hv' := congrArg (component v) h
  rw [component_add, component_add, component_localFamily, component_localFamily] at hv'
  have hq : (QuotientAddGroup.mk (Quotient.out y) : LocalQuotient ι v) =
      QuotientAddGroup.mk (Quotient.out y') := by
    rw [QuotientAddGroup.eq, mem_localIntegers_iff]
    intro i
    have hi := congrFun hv' i
    simp only [Pi.add_apply] at hi
    have e : -Quotient.out y i + Quotient.out y' i = component v Z i - component v Z' i := by
      linear_combination hi
    show -Quotient.out y i + Quotient.out y' i ∈ _
    rw [e]
    exact (v.adicCompletionIntegers F).sub_mem (hZ v hv i) (hZ' v hv i)
  have e1 : (QuotientAddGroup.mk (Quotient.out y) : LocalQuotient ι v) = y := Quotient.out_eq y
  have e2 : (QuotientAddGroup.mk (Quotient.out y') : LocalQuotient ι v) = y' := Quotient.out_eq y'
  rw [← e1, ← e2, hq]

/-- Every family of adeles indexed by a finite type is integral outside some finite set of
finite places. -/
theorem exists_mem_integralOutside [Finite ι] (Y : ι → Adeles F) :
    ∃ A : Finset (FinitePlace F), Y ∈ integralOutside ι A := by
  have hfin : ∀ i, {v : FinitePlace F | component v Y i ∉ v.adicCompletionIntegers F}.Finite :=
    fun i => Filter.eventually_cofinite.mp (Y i).2.2
  have hU : (⋃ i, {v : FinitePlace F | component v Y i ∉ v.adicCompletionIntegers F}).Finite :=
    Set.finite_iUnion fun i => hfin i
  refine ⟨hU.toFinset, fun v hv i => ?_⟩
  by_contra h
  exact hv (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h⟩))

section Measure

attribute [local instance] borel

local instance adelesBorelSpace : BorelSpace (Adeles F) := ⟨rfl⟩

theorem measurableSet_integralOutside [Countable ι] (S : Finset (FinitePlace F)) :
    MeasurableSet (integralOutside ι S) := by
  have : Countable (FinitePlace F) := finitePlace_countable F
  have h : integralOutside ι S = ⋂ v : {v : FinitePlace F // v ∉ S}, ⋂ i,
      (fun Y : ι → Adeles F => Y i) ⁻¹'
        (finiteProjection F v.1 ⁻¹' (v.1.adicCompletionIntegers F : Set (FiniteCompletion F v.1))) := by
    ext Y
    simp only [mem_integralOutside_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe,
      Subtype.forall]
  rw [h]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun i => ?_
  exact measurable_pi_apply i
    ((Valued.isClosed_integer _).preimage (continuous_finiteProjection v.1)).measurableSet

theorem cell_eq_preimage (A : Finset (FinitePlace F)) (v : FinitePlace F) (y : LocalQuotient ι v) :
    cell A v y = (fun Y => -localFamily v (Quotient.out y) + Y) ⁻¹' integralOutside ι A := by
  ext Y
  simp only [cell, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    rwa [neg_add_cancel_left]
  · intro h
    exact ⟨_, h, add_neg_cancel_left _ _⟩

theorem measurableSet_cell [Countable ι] (A : Finset (FinitePlace F)) (v : FinitePlace F)
    (y : LocalQuotient ι v) : MeasurableSet (cell A v y) := by
  rw [cell_eq_preimage]
  exact (measurable_const_add _) (measurableSet_integralOutside A)

variable (μ : Measure (ι → Adeles F)) [μ.IsAddLeftInvariant]

theorem setIntegral_cell (A : Finset (FinitePlace F)) (v : FinitePlace F)
    (y : LocalQuotient ι v) (f : (ι → Adeles F) → ℂ) :
    ∫ Y in cell A v y, f Y ∂μ =
      ∫ Z in integralOutside ι A, f (localFamily v (Quotient.out y) + Z) ∂μ :=
  (measurePreserving_add_left μ _).setIntegral_image_emb (measurableEmbedding_addLeft _) f _

variable [Finite ι]

/-- **One-place step.** Let `v ∉ A`. If `f` is integrable on the families integral outside
`A ∪ {v}`, and `f(y_v + Z) = c(y) f(Z)` for every class `y` of `(ι → F_v)/(ι → 𝒪_v)` (with its
chosen representative placed at `v`) and every `Z` integral outside `A`, and `∑_y c(y) = L`,
then the integral over the families integral outside `A ∪ {v}` is `L` times the integral over
the families integral outside `A`. -/
theorem setIntegral_cons_eq_mul (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A)
    {f : (ι → Adeles F) → ℂ} (hf : IntegrableOn f (integralOutside ι (Finset.cons v A hv)) μ)
    {c : LocalQuotient ι v → ℂ} {L : ℂ} (hc : HasSum c L)
    (hfac : ∀ y, ∀ Z ∈ integralOutside ι A, f (localFamily v (Quotient.out y) + Z) = c y * f Z) :
    ∫ Y in integralOutside ι (Finset.cons v A hv), f Y ∂μ =
      L * ∫ Y in integralOutside ι A, f Y ∂μ := by
  have : Countable ι := Finite.to_countable
  have h1 := hasSum_integral_iUnion (μ := μ) (f := f) (measurableSet_cell A v)
    (pairwise_disjoint_cell A v hv) (by rwa [iUnion_cell A v hv])
  rw [iUnion_cell A v hv] at h1
  have h2 : (fun y => ∫ Y in cell A v y, f Y ∂μ) =
      fun y => c y * ∫ Z in integralOutside ι A, f Z ∂μ := by
    funext y
    rw [setIntegral_cell, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_integralOutside A) fun Z hZ => hfac y Z hZ
  rw [h2] at h1
  exact h1.unique (hc.mul_right _)

omit [μ.IsAddLeftInvariant] in
/-- **Exhaustion.** Let `f` be integrable on `ι → 𝔸_F`. Suppose that adding a place `v ∉ A'`
to any finite `A' ⊇ S` multiplies the integral of `f` over the families integral outside `A'`
by `c_v`. If `∏_(v ∉ S) c_v` converges to `p`, then `∫ f = p · ∫_(U_S) f`. -/
theorem integral_eq_hasProd_mul_setIntegral (S : Finset (FinitePlace F))
    {f : (ι → Adeles F) → ℂ} (hf : Integrable f μ)
    {c : {v : FinitePlace F // v ∉ S} → ℂ} {p : ℂ} (hc : HasProd c p)
    (hstep : ∀ A : Finset (FinitePlace F), S ⊆ A → ∀ v : {v : FinitePlace F // v ∉ S},
      ∀ hv : v.1 ∉ A,
      ∫ Y in integralOutside ι (Finset.cons v.1 A hv), f Y ∂μ =
        c v * ∫ Y in integralOutside ι A, f Y ∂μ) :
    ∫ Y, f Y ∂μ = p * ∫ Y in integralOutside ι S, f Y ∂μ := by
  classical
  have : Countable ι := Finite.to_countable
  have : Countable (FinitePlace F) := finitePlace_countable F
  let e : {v : FinitePlace F // v ∉ S} ↪ FinitePlace F := Function.Embedding.subtype _
  let s : Finset {v : FinitePlace F // v ∉ S} → Set (ι → Adeles F) := fun B =>
    integralOutside ι (S ∪ B.map e)
  have hmono : Monotone s := fun B B' h =>
    integralOutside_mono (Finset.union_subset_union le_rfl (Finset.map_subset_map.mpr h))
  have hunion : (⋃ B, s B) = Set.univ := by
    refine Set.eq_univ_of_forall fun Y => ?_
    obtain ⟨A, hA⟩ := exists_mem_integralOutside Y
    refine Set.mem_iUnion.mpr ⟨A.subtype (fun v => v ∉ S), ?_⟩
    refine integralOutside_mono (fun v hv => ?_) hA
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ hvS
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨⟨v, hvS⟩, Finset.mem_subtype.mpr hv, rfl⟩)
  have hprod : ∀ B : Finset {v : FinitePlace F // v ∉ S},
      ∫ Y in s B, f Y ∂μ = (∏ v ∈ B, c v) * ∫ Y in integralOutside ι S, f Y ∂μ := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp [s]
    | insert a B ha ih =>
      have hnot : a.1 ∉ S ∪ B.map e := by
        simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
        exact ⟨a.2, fun b hb hba => ha (by
          have : b = a := Subtype.ext hba
          exact this ▸ hb)⟩
      have hins : S ∪ (insert a B).map e = Finset.cons a.1 (S ∪ B.map e) hnot := by
        rw [Finset.map_insert, Finset.union_insert, Finset.cons_eq_insert]
        rfl
      change ∫ Y in integralOutside ι (S ∪ (insert a B).map e), f Y ∂μ = _
      rw [hins, hstep _ Finset.subset_union_left a hnot, Finset.prod_insert ha, mul_assoc]
      exact congrArg (c a * ·) ih
  have hlim1 : Filter.Tendsto (fun B => ∫ Y in s B, f Y ∂μ) Filter.atTop
      (nhds (∫ Y, f Y ∂μ)) := by
    have h := tendsto_setIntegral_of_monotone
      (fun B => measurableSet_integralOutside (ι := ι) _) hmono hf.integrableOn
    rwa [hunion, Measure.restrict_univ] at h
  have hlim2 : Filter.Tendsto (fun B => ∫ Y in s B, f Y ∂μ) Filter.atTop
      (nhds (p * ∫ Y in integralOutside ι S, f Y ∂μ)) := by
    have hc' : Filter.Tendsto (fun B : Finset {v : FinitePlace F // v ∉ S} => ∏ v ∈ B, c v)
        Filter.atTop (nhds p) := hc
    simp_rw [hprod]
    exact hc'.mul_const _
  exact tendsto_nhds_unique hlim1 hlim2

end Measure

end Langlands.Global.AdelicCoordinateExhaustion
