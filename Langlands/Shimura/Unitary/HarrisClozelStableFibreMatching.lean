import Langlands.Shimura.Unitary.HarrisClozelPlaceStableFibreMatching
import Langlands.Shimura.Unitary.SplitOrbitalBoxProduct

/-! # Global stable matching on a regular twisted norm fibre over `ℚ` -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

/-- Carrying a right-invariant measure along an equality of subgroups keeps right invariance. -/
local instance instIsMulRightInvariantTransportOrbitSubgroupMeasure' {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h m0).IsMulRightInvariant :=
  transportOrbitSubgroupMeasure_isMulRightInvariant h m0

section Generic

/-- A measure equal to the transport of `m0` along an equality of subgroups gives the trace of a
set of the ambient group the same mass as `m0`. -/
theorem eq_transportOrbitSubgroupMeasure_preimage_val {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H) (m' : Measure H')
    (hm : m' = transportOrbitSubgroupMeasure h m0) (s : Set G) :
    m' (Subtype.val ⁻¹' s) = m0 (Subtype.val ⁻¹' s) := by
  subst h hm
  rfl

/-- A measure equal to the transport of `m0` along an equality of subgroups gives two sets
described by the same condition on the underlying elements the same mass. -/
theorem eq_transportOrbitSubgroupMeasure_setOf {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H) (m' : Measure H')
    (hm : m' = transportOrbitSubgroupMeasure h m0) (P : G → Prop) (s' : Set H') (s : Set H)
    (hs' : s' = {c : H' | P (c : G)}) (hs : s = {c : H | P (c : G)}) : m' s' = m0 s := by
  subst h hm hs' hs
  rfl

/-- Compatibility of a quotient measure only depends on the subgroup measure through its value:
equal subgroup measures have the same compatible quotient measures. -/
theorem isCompatible_congr_measure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    [MeasurableSpace H] [BorelSpace H] [MeasurableMul H] [MeasurableSpace (LeftQuotient H)]
    [BorelSpace (LeftQuotient H)] {μG : Measure G} {μH μH' : Measure H}
    [μH.IsMulRightInvariant] [μH'.IsMulRightInvariant] {ν : Measure (LeftQuotient H)}
    (h : μH = μH') (hc : IsCompatible H μG μH ν) : IsCompatible H μG μH' ν := by
  subst h
  exact hc

end Generic

section Split

variable {K : Type} [Field K] [NumberField K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] {T : Finset (Place K)} {m : ℕ} (d : Fin m ≃ T)

/-- An adelic point whose components at the places of `T` and away from `T` are those of a
pair `p` is the image of `p` under the splitting. -/
theorem finiteSetDecompositionFin_symm_eq_of_atPlace (x : AdelicGroupPoints K G)
    (p : (∀ k : Fin m, PlaceGroupPoints K G (d k)) × awayKernel K G T)
    (hT : ∀ k, atPlace K G (d k) x = p.1 k)
    (hout : ∀ i ∉ T, atPlace K G i x = atPlace K G i (p.2 : AdelicGroupPoints K G)) :
    (finiteSetDecompositionFin K G T d).symm x = p := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  apply ext_atPlace
  intro i
  by_cases hi : i ∈ T
  · obtain ⟨k, hk⟩ : ∃ k, d k = ⟨i, hi⟩ := d.surjective _
    have hik : i = (d k : Place K) := by rw [hk]
    subst hik
    rw [hT k, atPlace_finiteSetDecompositionFin_of_mem]
  · rw [hout i hi, atPlace_finiteSetDecompositionFin_of_not_mem K G T d p hi]

variable (Θ : AdelicGroupPoints K G →* AdelicGroupPoints K G) (δ : AdelicGroupPoints K G)

/-- A value box of the twisted centralizer cut out by measurable sets at the places of `T` and
an open subgroup away from `T` is measurable. -/
theorem measurableSet_splitCentralizerValueBox [LocallyOfFiniteType G.X.hom]
    (B : ∀ k : Fin m, Set (PlaceGroupPoints K G (d k))) (hB : ∀ k, MeasurableSet (B k))
    (U : OpenSubgroup (awayKernel K G T)) :
    MeasurableSet (splitCentralizerValueBox (finiteSetDecompositionFin K G T d) Θ δ B
      (U : Set (awayKernel K G T))) := by
  have heq : splitCentralizerValueBox (finiteSetDecompositionFin K G T d) Θ δ B
      (U : Set (awayKernel K G T)) =
      (⋂ k, (fun c : twistedCentralizer Θ δ =>
        atPlace K G (d k) (c : AdelicGroupPoints K G)) ⁻¹' B k) ∩
        (fun c : twistedCentralizer Θ δ => ((finiteSetDecompositionFin K G T d).symm c.val).2) ⁻¹'
          (U : Set (awayKernel K G T)) := by
    ext c
    simp only [splitCentralizerValueBox, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
    rfl
  rw [heq]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    apply (hB k).preimage
    apply Continuous.measurable
    exact (atPlace K G (d k)).continuous.comp continuous_subtype_val
  · exact U.isOpen.measurableSet.preimage (continuous_snd.comp
      ((finiteSetDecompositionFin K G T d).symm.continuous.comp continuous_subtype_val)).measurable

/-- Membership in a value box whose away part is the subgroup of elements with components in
given subgroups outside `T`, checked place by place. -/
theorem mem_splitCentralizerValueBox_iff_atPlace
    (B : ∀ k : Fin m, Set (PlaceGroupPoints K G (d k)))
    (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) (c : twistedCentralizer Θ δ) :
    c ∈ splitCentralizerValueBox (finiteSetDecompositionFin K G T d) Θ δ B
        (awayUnitSubgroup (T := T) U : Set (awayKernel K G T)) ↔
      (∀ k, atPlace K G (d k) (c : AdelicGroupPoints K G) ∈ B k) ∧
        ∀ i ∉ T, atPlace K G i (c : AdelicGroupPoints K G) ∈ U i := by
  change ((∀ k, atPlace K G (d k) (c : AdelicGroupPoints K G) ∈ B k) ∧
    ((finiteSetDecompositionFin K G T d).symm (c : AdelicGroupPoints K G)).2 ∈
      awayUnitSubgroup U) ↔ _
  rw [mem_awayUnitSubgroup]
  exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G T d _ hi]

/-- A value box whose sets at the places of `T` are indexed by `T` itself and whose away part is
the subgroup of elements with components in given subgroups outside `T`, described place by
place. -/
theorem splitCentralizerValueBox_eq_setOf_atPlace
    (B : ∀ v : T, Set (PlaceGroupPoints K G v)) (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) :
    splitCentralizerValueBox (finiteSetDecompositionFin K G T d) Θ δ (fun k => B (d k))
        (awayUnitSubgroup (T := T) U : Set (awayKernel K G T)) =
      {c : twistedCentralizer Θ δ | (∀ v : T, atPlace K G v (c : AdelicGroupPoints K G) ∈ B v) ∧
        ∀ i ∉ T, atPlace K G i (c : AdelicGroupPoints K G) ∈ U i} := by
  ext c
  refine (mem_splitCentralizerValueBox_iff_atPlace d Θ δ _ U c).trans
    (and_congr ⟨fun h v => ?_, fun h k => h (d k)⟩ Iff.rfl)
  have hv := h (d.symm v)
  rwa [Equiv.apply_symm_apply] at hv

end Split

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)

section Fibre

omit [Algebra.IsCentral F A] in
/-- Membership in the adelic twisted centralizer is checked place by place. -/
theorem mem_twistedCentralizer_divisionRationalAdelicTwist_iff_atPlace
    {y c : AdelicGroupPoints ℚ GQ} :
    c ∈ twistedCentralizer (divisionRationalAdelicTwist D) y ↔
      ∀ v, atPlace ℚ GQ v c ∈
        twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y) := by
  refine ⟨fun hc v => atPlace_mem_twistedCentralizer D hc v, fun h => ?_⟩
  rw [mem_twistedCentralizer]
  apply ext_atPlace
  intro v
  have hv := (mem_twistedCentralizer _ _ _).mp (h v)
  rw [map_mul, map_mul, map_inv, atPlace_divisionRationalAdelicTwist]
  exact hv

/-- **One twisted centralizer on a global fibre.** For `a ∈ Aˣ` unitary and regular, all points
`y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a` have the same twisted centralizer. -/
theorem twistedCentralizer_divisionRationalAdelicTwist_eq {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y y₀ : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    (hy₀ : y₀ * divisionRationalAdelicTwist D y₀ = divisionRationalAdelicPoint D a) :
    twistedCentralizer (divisionRationalAdelicTwist D) y =
      twistedCentralizer (divisionRationalAdelicTwist D) y₀ := by
  ext c
  rw [mem_twistedCentralizer_divisionRationalAdelicTwist_iff_atPlace,
    mem_twistedCentralizer_divisionRationalAdelicTwist_iff_atPlace]
  refine forall_congr' fun v => ?_
  rw [twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg v
    (atPlace_mul_divisionRationalLocalTwist D hy v)
    (atPlace_mul_divisionRationalLocalTwist D hy₀ v)]

/-- A point of `G_ℚ(𝔸_ℚ)` whose components lie on the local fibres of `1 ⊗ a` at all places lies
on the global fibre. -/
theorem mul_divisionRationalAdelicTwist_of_atPlace {a : Aˣ} {y : AdelicGroupPoints ℚ GQ}
    (h : ∀ v, atPlace ℚ GQ v y ∈ placeTwistedFibre D a v) :
    y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a := by
  apply ext_atPlace
  intro v
  rw [map_mul, atPlace_divisionRationalAdelicTwist, atPlace_divisionRationalAdelicPoint]
  exact h v

/-- A point of `G₀(𝔸_ℚ)` whose image is `g_v⁻¹ (1 ⊗ a) g_v` at every place has image
`g⁻¹ (1 ⊗ a) g`. -/
theorem map_eq_conj_of_atPlace {a : Aˣ} {y' : AdelicGroupPoints ℚ G₀}
    {g : AdelicGroupPoints ℚ GQ}
    (h : ∀ v, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
      (atPlace ℚ G₀ v y') =
        (atPlace ℚ GQ v g)⁻¹ * divisionRationalLocalPoint D v a * atPlace ℚ GQ v g) :
    jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g := by
  apply ext_atPlace
  intro v
  rw [atPlace_map_unitaryDivisionInclusion, map_mul, map_mul, map_inv,
    atPlace_divisionRationalAdelicPoint]
  exact h v

/-- The value of the local centralizer correspondence depends on the conjugator only, not on
the point of `G₀(ℚ_v)`. -/
theorem placeFibreCentralizerEquiv_val_congr {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    {y₁ y₂ : PlaceGroupPoints ℚ G₀ v} {g₁ g₂ : PlaceGroupPoints ℚ GQ v}
    (h₁ : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y₁ =
      g₁⁻¹ * divisionRationalLocalPoint D v a * g₁)
    (h₂ : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y₂ =
      g₂⁻¹ * divisionRationalLocalPoint D v a * g₂)
    (hg : g₁ = g₂) (c : twistedCentralizer (divisionRationalLocalTwist D v) y) :
    (placeFibreCentralizerEquiv D ha hreg v hy h₁ c : PlaceGroupPoints ℚ G₀ v) =
      placeFibreCentralizerEquiv D ha hreg v hy h₂ c := by
  apply ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ v)
    (unitaryDivisionInclusion D)).injective
  rw [placeFibreCentralizerEquiv_apply, placeFibreCentralizerEquiv_apply, hg]

end Fibre

section Global

/-- A finite sum over `Finset.univ` does not depend on the chosen `Fintype` instance. -/
theorem sum_univ_fintype_congr {α β : Type*} [AddCommMonoid β] (i₁ : Fintype α)
    [i₂ : Fintype α] (f : α → β) :
    @Finset.sum α β _ (@Finset.univ α i₁) f = @Finset.sum α β _ (@Finset.univ α i₂) f := by
  rw [Subsingleton.elim i₁ i₂]

/-- The box in the twisted centralizer of `y ∈ G_ℚ(𝔸_ℚ)` cut out by the sets `Subtype.val '' Kc v`
at the places `v ∈ T` and by the good levels at the places outside `T`. -/
def divisionCentralizerBox (T : Finset (Place ℚ)) (y : AdelicGroupPoints ℚ GQ)
    (Kc : ∀ v, Set (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y))) :
    Set (twistedCentralizer (divisionRationalAdelicTwist D) y) :=
  {c | (∀ v : T, atPlace ℚ GQ v (c : AdelicGroupPoints ℚ GQ) ∈ Subtype.val '' Kc v) ∧
    ∀ i ∉ T, atPlace ℚ GQ i (c : AdelicGroupPoints ℚ GQ) ∈ divisionGoodLevels D i}

set_option maxHeartbeats 1000000 in
/-- **The box has positive finite mass.** Let `a ∈ Aˣ` be unitary and regular, `y` a point of
the global fibre of `1 ⊗ a`, `T ⊇ S` finite with `y_i` in the good level and satisfying its
twisted coset condition at every `i ∉ T`, `mC v` Haar measures on the local twisted centralizers
of `y_v` and `Kc v` compact neighbourhoods of `1` there. Then every right-invariant Haar measure
`M` on the twisted centralizer of `y` gives `divisionCentralizerBox D T y Kc` nonzero real
mass. -/
theorem measure_divisionCentralizerBox_toReal_ne_zero
    [(haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant]
    {S : Finset (Place ℚ)} (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {T : Finset (Place ℚ)} (hST : S ⊆ T)
    (htail : ∀ i ∉ T, atPlace ℚ GQ i y ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i) (atPlace ℚ GQ i y)
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)))
    (mC : ∀ v, Measure (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y)))
    [hmC : ∀ v, (mC v).IsHaarMeasure]
    (Kc : ∀ v, Set (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y)))
    (hKc : ∀ v, IsCompact (Kc v)) (hKn : ∀ v, Kc v ∈ 𝓝 1)
    (M : Measure (twistedCentralizer (divisionRationalAdelicTwist D) y))
    [M.IsHaarMeasure] [M.IsMulRightInvariant] :
    (M (divisionCentralizerBox D T y Kc)).toReal ≠ 0 := by
  let d := T.equivFin.symm
  let ΘW := divisionRationalAdelicTwist D
  let θW := divisionRationalLocalTwist D
  let hW := divisionRationalAdelicTwist_atPlace D
  let DW := finiteSetDecompositionFin ℚ GQ T d
  let JW := awayKernelTwist (T := T) ΘW θW hW
  let yJ := (DW.symm y).2
  let UW := awayUnitOpenSubgroup (T := T) (divisionGoodLevels D) (NE.away_unit_open T)
  let hDW := twist_finiteSetDecompositionFin (e := d) ΘW θW hW
  have hΘc : Continuous ΘW := continuous_divisionRationalAdelicTwist D
  have hJc := continuous_awayKernelTwist (T := T) ΘW θW hW hΘc
  have hθWc : ∀ i, Continuous (θW i) := fun i => continuous_divisionRationalLocalTwist D i
  have hUW : IsCompact (UW : Set (awayKernel ℚ GQ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NE.uniformlyIntegral
      (fun i hi => NE.unit_compact i (fun hs => hi (hST hs)))
  have hyJ : yJ ∈ UW := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi]
    exact (htail i hi).1
  have hJW : ∀ k ∈ UW, JW k ∈ UW := fun k hk i hi => by
    change atPlace ℚ GQ i (ΘW k.val) ∈ divisionGoodLevels D i
    rw [hW k.val i]
    exact divisionRationalLocalTwist_mem_divisionGoodLevels D i (hk i hi)
  have hcJW : IsTwistedCosetCondition JW yJ (UW : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ ΘW θW hW NE.uniformlyIntegral yJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi]
    exact (htail i hi).2
  have hy₀ : ∀ v, atPlace ℚ GQ v y * θW v (atPlace ℚ GQ v y) =
      divisionRationalLocalPoint D v a := fun v => atPlace_mul_divisionRationalLocalTwist D hy v
  have hcomm0 : ∀ c c' : twistedCentralizer ΘW y, c * c' = c' * c :=
    centralizerAtPlace_mul_comm ΘW θW hW fun i =>
      localTwistedCentralizer_mul_comm D ha hreg i (hy₀ i)
  have : (NE.tailMeasure hST).Regular := regular_of_isHaarMeasure _
  have : (NE.tailMeasure hST).IsMulRightInvariant := NE.tail_rightInvariant hST
  have := (isClosed_twistedCentralizer JW hJc yJ).locallyCompactSpace
  obtain ⟨mJW, hmJW⟩ : ∃ m : Measure (twistedCentralizer JW yJ), m.IsHaarMeasure :=
    ⟨Measure.haar, inferInstanceAs
      (Measure.haar : Measure (twistedCentralizer JW yJ)).IsHaarMeasure⟩
  have : mJW.Regular := regular_of_isHaarMeasure _
  have : mJW.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJW
    (awayCentralizer_mul_comm d ΘW θW hW y hcomm0)
  obtain ⟨νJW, hνJW⟩ := compatibleMeasureExists (twistedCentralizer JW yJ)
    (isClosed_twistedCentralizer JW hJc yJ) (NE.tailMeasure hST) mJW
  have : ∀ v, LocallyCompactSpace (twistedCentralizer (θW v) (atPlace ℚ GQ v y)) := fun v =>
    (isClosed_twistedCentralizer (θW v) (hθWc v) (atPlace ℚ GQ v y)).locallyCompactSpace
  have hmCr : ∀ v, (mC v).IsMulRightInvariant := fun v =>
    isMulRightInvariant_of_forall_mul_comm (mC v)
      (localTwistedCentralizer_mul_comm D ha hreg v (hy₀ v))
  have : ∀ v, (mC v).Regular := fun v => regular_of_isHaarMeasure _
  have : ∀ v, (NE.localMeasure v).Regular := fun v => regular_of_isHaarMeasure _
  have : ∀ v, (NE.localMeasure v).IsMulRightInvariant := NE.local_rightInvariant
  obtain ⟨ν0, hν0⟩ : ∃ ν0 : ∀ k : Fin T.card, Measure (LeftQuotient
      (twistedCentralizer (θW (d k)) (atPlace ℚ GQ (d k) y))),
      ∀ k, IsCompatible _ (NE.localMeasure (d k)) (mC (d k)) (ν0 k) := by
    choose ν0 hν0 using fun k : Fin T.card => compatibleMeasureExists
      (twistedCentralizer (θW (d k)) (atPlace ℚ GQ (d k) y))
      (isClosed_twistedCentralizer _ (hθWc _) _) (NE.localMeasure (d k)) (mC (d k))
    exact ⟨ν0, hν0⟩
  let p0 : (∀ k : Fin T.card, PlaceGroupPoints ℚ GQ (d k)) × awayKernel ℚ GQ T :=
    (fun k => atPlace ℚ GQ (d k) y, yJ)
  have hp0 : DW.symm y = p0 :=
    finiteSetDecompositionFin_symm_eq_of_atPlace d y p0 (fun k => rfl)
      (fun i hi => (atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi).symm)
  have hbox : splitCentralizerValueBox DW ΘW y (fun k => Subtype.val '' Kc (d k))
      (UW : Set (awayKernel ℚ GQ T)) = divisionCentralizerBox D T y Kc :=
    splitCentralizerValueBox_eq_setOf_atPlace d ΘW y (fun v => Subtype.val '' Kc v)
      (divisionGoodLevels D)
  have hpos : ∀ k : Fin T.card, (mC (d k)).IsOpenPosMeasure := fun k =>
    (hmC (d k)).toIsOpenPosMeasure
  have hfin : ∀ k : Fin T.card, IsFiniteMeasureOnCompacts (mC (d k)) := fun k =>
    (hmC (d k)).toIsFiniteMeasureOnCompacts
  rw [← hbox]
  exact measure_splitCentralizerValueBox_toReal_ne_zero DW (fun k => θW (d k))
    (fun k => hθWc (d k)) JW hJc ΘW hDW y p0 hp0 hcomm0 (fun k => NE.localMeasure (d k))
    (fun k => mC (d k)) ν0 hν0 (NE.tailMeasure hST) UW hUW hJW hyJ mJW νJW hνJW hcJW M
    (fun k => Subtype.val '' Kc (d k))
    (fun k => ((hKc (d k)).image continuous_subtype_val).isClosed.measurableSet)
    (fun k => by
      change mC (d k) (Subtype.val ⁻¹' (Subtype.val '' Kc (d k))) ≠ 0
      rw [Set.preimage_image_eq _ Subtype.val_injective]
      exact (Measure.measure_pos_of_mem_nhds (mC (d k)) (hKn (d k))).ne')
    (fun k => by
      change mC (d k) (Subtype.val ⁻¹' (Subtype.val '' Kc (d k))) ≠ ⊤
      rw [Set.preimage_image_eq _ Subtype.val_injective]
      exact (hKc (d k)).measure_lt_top.ne)

set_option maxHeartbeats 2000000 in
/-- **Division side on the box.** Let `a`, `y`, `T`, `mC`, `Kc` be as in
`measure_divisionCentralizerBox_toReal_ne_zero`, the `mC v` moreover right invariant (so that the
compatibility conditions below can be stated), with `NE` local Haar measures giving the good
levels volume one outside `S ⊆ T`. Let `x` be a point of the global fibre of `1 ⊗ a` equal to
`y` outside `T` and with component `r v` at each `v ∈ T`, `νD v` quotient measures compatible
with `NE.localMeasure v` and `mC v` carried to the twisted centralizer of `r v`, `M` a
right-invariant Haar measure on the twisted centralizer of `y` and `ν` compatible with Haar
measure and `M` carried to the (equal) twisted centralizer of `x`. If `φ` is the restricted
tensor product over `T` of `φT`, then the twisted orbital integral of `φ` at `x`, weighted by the
real `M`-mass of `divisionCentralizerBox D T y Kc`, is `c_E · Π_v mC v (Kc v)` times the product
over `v ∈ T` of the local twisted orbital integrals at `r v`. -/
theorem divisionCentralizerBox_mul_twistedOrbitalIntegral
    [(haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant]
    {S : Finset (Place ℚ)} (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {T : Finset (Place ℚ)} (hST : S ⊆ T)
    (htail : ∀ i ∉ T, atPlace ℚ GQ i y ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i) (atPlace ℚ GQ i y)
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)))
    (mC : ∀ v, Measure (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y)))
    [hmC : ∀ v, (mC v).IsHaarMeasure] [hmCr : ∀ v, (mC v).IsMulRightInvariant]
    (Kc : ∀ v, Set (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y)))
    (hKc : ∀ v, IsCompact (Kc v))
    {x : AdelicGroupPoints ℚ GQ}
    (hx : x * divisionRationalAdelicTwist D x = divisionRationalAdelicPoint D a)
    (hxout : ∀ i ∉ T, atPlace ℚ GQ i x = atPlace ℚ GQ i y)
    (r : ∀ v : T, placeTwistedFibre D a v)
    (hxT : ∀ v : T, atPlace ℚ GQ v x = r v)
    (νD : ∀ v : T, Measure (LeftQuotient
      (twistedCentralizer (divisionRationalLocalTwist D v) (r v : PlaceGroupPoints ℚ GQ v))))
    (hνD : ∀ v : T, IsCompatible _ (NE.localMeasure v) (transportOrbitSubgroupMeasure
      (twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg v (r v).2
        (atPlace_mul_divisionRationalLocalTwist D hy v)) (mC v)) (νD v))
    (M : Measure (twistedCentralizer (divisionRationalAdelicTwist D) y))
    [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (divisionRationalAdelicTwist D) x)))
    (hν : IsCompatible _ haar (transportOrbitSubgroupMeasure
      (twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg hx hy) M) ν)
    (φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (φ : AdelicGroupPoints ℚ GQ → ℂ)
    (hφ : IsAdelicFactorization ℚ T φT (divisionGoodLevels D) φ) :
    ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) *
        twistedOrbitalIntegral (divisionRationalAdelicTwist D) x ν φ =
      (NE.scalar : ℂ) * (∏ v : T, ((mC v (Kc v)).toReal : ℂ)) *
        ∏ v : T, twistedOrbitalIntegral (divisionRationalLocalTwist D v)
          (r v : PlaceGroupPoints ℚ GQ v) (νD v) (φT v) := by
  let d := T.equivFin.symm
  let ΘW := divisionRationalAdelicTwist D
  let θW := divisionRationalLocalTwist D
  let hW := divisionRationalAdelicTwist_atPlace D
  let DW := finiteSetDecompositionFin ℚ GQ T d
  let JW := awayKernelTwist (T := T) ΘW θW hW
  let yJ := (DW.symm y).2
  let UW := awayUnitOpenSubgroup (T := T) (divisionGoodLevels D) (NE.away_unit_open T)
  let hDW := twist_finiteSetDecompositionFin (e := d) ΘW θW hW
  have hΘc : Continuous ΘW := continuous_divisionRationalAdelicTwist D
  have hJc := continuous_awayKernelTwist (T := T) ΘW θW hW hΘc
  have hθWc : ∀ i, Continuous (θW i) := fun i => continuous_divisionRationalLocalTwist D i
  have hUW : IsCompact (UW : Set (awayKernel ℚ GQ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NE.uniformlyIntegral
      (fun i hi => NE.unit_compact i (fun hs => hi (hST hs)))
  have hyJ : yJ ∈ UW := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi]
    exact (htail i hi).1
  have hJW : ∀ k ∈ UW, JW k ∈ UW := fun k hk i hi => by
    change atPlace ℚ GQ i (ΘW k.val) ∈ divisionGoodLevels D i
    rw [hW k.val i]
    exact divisionRationalLocalTwist_mem_divisionGoodLevels D i (hk i hi)
  have hcJW : IsTwistedCosetCondition JW yJ (UW : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ ΘW θW hW NE.uniformlyIntegral yJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi]
    exact (htail i hi).2
  have hy₀ : ∀ v, atPlace ℚ GQ v y * θW v (atPlace ℚ GQ v y) =
      divisionRationalLocalPoint D v a := fun v => atPlace_mul_divisionRationalLocalTwist D hy v
  have hcomm0 : ∀ c c' : twistedCentralizer ΘW y, c * c' = c' * c :=
    centralizerAtPlace_mul_comm ΘW θW hW fun i =>
      localTwistedCentralizer_mul_comm D ha hreg i (hy₀ i)
  have hcommX : ∀ c c' : twistedCentralizer ΘW x, c * c' = c' * c :=
    centralizerAtPlace_mul_comm ΘW θW hW fun i =>
      localTwistedCentralizer_mul_comm D ha hreg i (atPlace_mul_divisionRationalLocalTwist D hx i)
  have : (NE.tailMeasure hST).Regular := regular_of_isHaarMeasure _
  have : (NE.tailMeasure hST).IsMulRightInvariant := NE.tail_rightInvariant hST
  have := (isClosed_twistedCentralizer JW hJc yJ).locallyCompactSpace
  obtain ⟨mJW, hmJW⟩ : ∃ m : Measure (twistedCentralizer JW yJ), m.IsHaarMeasure :=
    ⟨Measure.haar, inferInstanceAs
      (Measure.haar : Measure (twistedCentralizer JW yJ)).IsHaarMeasure⟩
  have : mJW.Regular := regular_of_isHaarMeasure _
  have : mJW.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJW
    (awayCentralizer_mul_comm d ΘW θW hW y hcomm0)
  obtain ⟨νJW, hνJW⟩ := compatibleMeasureExists (twistedCentralizer JW yJ)
    (isClosed_twistedCentralizer JW hJc yJ) (NE.tailMeasure hST) mJW
  have : ∀ v, LocallyCompactSpace (twistedCentralizer (θW v) (atPlace ℚ GQ v y)) := fun v =>
    (isClosed_twistedCentralizer (θW v) (hθWc v) (atPlace ℚ GQ v y)).locallyCompactSpace
  have : ∀ v : T, LocallyCompactSpace
      (twistedCentralizer (θW v) (r v : PlaceGroupPoints ℚ GQ v)) := fun v =>
    (isClosed_twistedCentralizer (θW v) (hθWc v)
      (r v : PlaceGroupPoints ℚ GQ v)).locallyCompactSpace
  have hDj : ∀ v : T, twistedCentralizer (θW v) (r v : PlaceGroupPoints ℚ GQ v) =
      twistedCentralizer (θW v) (atPlace ℚ GQ v y) := fun v =>
    twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg v (r v).2 (hy₀ v)
  have hTh : ∀ v : T, (transportOrbitSubgroupMeasure (hDj v) (mC v)).IsHaarMeasure := fun v =>
    transportOrbitSubgroupMeasure_isHaarMeasure _ _
  have hTr : ∀ v : T, (transportOrbitSubgroupMeasure (hDj v) (mC v)).IsMulRightInvariant :=
    fun v => by
      have := hmCr v
      exact transportOrbitSubgroupMeasure_isMulRightInvariant _ _
  have hTo : ∀ v : T, (transportOrbitSubgroupMeasure (hDj v) (mC v)).IsOpenPosMeasure :=
    fun v => (hTh v).toIsOpenPosMeasure
  have hTf : ∀ v : T, IsFiniteMeasureOnCompacts (transportOrbitSubgroupMeasure (hDj v) (mC v)) :=
    fun v => (hTh v).toIsFiniteMeasureOnCompacts
  have hglob := twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg hx hy
  have : (transportOrbitSubgroupMeasure hglob M).IsHaarMeasure :=
    transportOrbitSubgroupMeasure_isHaarMeasure _ _
  let BW (k : Fin T.card) : Set (PlaceGroupPoints ℚ GQ (d k)) := Subtype.val '' Kc (d k)
  have hBW : ∀ k, MeasurableSet (BW k) := fun k =>
    ((hKc (d k)).image continuous_subtype_val).isClosed.measurableSet
  have hp : DW.symm x = ((fun k => (r (d k) : PlaceGroupPoints ℚ GQ (d k))), yJ) :=
    finiteSetDecompositionFin_symm_eq_of_atPlace d x _ (fun k => hxT (d k))
      (fun i hi => (hxout i hi).trans
        (atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi).symm)
  have hφT : splitProductFunction DW (fun k => φT (d k)) (UW : Set (awayKernel ℚ GQ T)) = φ :=
    splitProductFunction_eq_of_factorization d (Finset.Subset.refl T) hφ
      (f' := φT) (fun _ _ => rfl) (fun _ hi hi' => (hi' hi).elim)
  obtain ⟨mT, hmT⟩ : ∃ mT : ∀ k : Fin T.card, Measure (twistedCentralizer (θW (d k))
      (r (d k) : PlaceGroupPoints ℚ GQ (d k))),
      mT = fun k => transportOrbitSubgroupMeasure (hDj (d k)) (mC (d k)) := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : Measure (twistedCentralizer ΘW x),
      M' = transportOrbitSubgroupMeasure hglob M := ⟨_, rfl⟩
  have hmTr : ∀ k, (mT k).IsMulRightInvariant := fun k => by rw [hmT]; exact hTr (d k)
  have hmTo : ∀ k, (mT k).IsOpenPosMeasure := fun k => by rw [hmT]; exact hTo (d k)
  have hmTf : ∀ k, IsFiniteMeasureOnCompacts (mT k) := fun k => by rw [hmT]; exact hTf (d k)
  have hM'h : M'.IsHaarMeasure := by rw [hM']; infer_instance
  have hM'r : M'.IsMulRightInvariant := by rw [hM']; infer_instance
  have hνD' : ∀ k, IsCompatible _ (NE.localMeasure (d k)) (mT k) (νD (d k)) := fun k =>
    isCompatible_congr_measure (by rw [hmT]) (hνD (d k))
  have hν' : IsCompatible _ haar M' ν := isCompatible_congr_measure hM'.symm hν
  have h := massWeightedTwistedOrbitalIntegral_splitValueBox DW (fun k => θW (d k))
    (fun k => hθWc (d k)) JW hJc ΘW hDW x
    ((fun k => (r (d k) : PlaceGroupPoints ℚ GQ (d k))), yJ) hp hcommX
    (fun k => NE.localMeasure (d k)) mT (fun k => νD (d k)) hνD'
    (NE.tailMeasure hST) UW hUW hJW hyJ mJW νJW hνJW hcJW
    M' NE.scalar haar (NE.ambient_eq_smul hST d)
    ν hν' BW hBW (fun k => φT (d k))
  have hbox : splitCentralizerValueBox DW ΘW y BW (UW : Set (awayKernel ℚ GQ T)) =
      divisionCentralizerBox D T y Kc :=
    splitCentralizerValueBox_eq_setOf_atPlace d ΘW y (fun v => Subtype.val '' Kc v)
      (divisionGoodLevels D)
  have hSx : splitCentralizerValueBox DW ΘW x BW (UW : Set (awayKernel ℚ GQ T)) =
      {c : twistedCentralizer ΘW x | (∀ k, (DW.symm (c : AdelicGroupPoints ℚ GQ)).1 k ∈ BW k) ∧
        (DW.symm (c : AdelicGroupPoints ℚ GQ)).2 ∈ (UW : Set (awayKernel ℚ GQ T))} := rfl
  have hSy : splitCentralizerValueBox DW ΘW y BW (UW : Set (awayKernel ℚ GQ T)) =
      {c : twistedCentralizer ΘW y | (∀ k, (DW.symm (c : AdelicGroupPoints ℚ GQ)).1 k ∈ BW k) ∧
        (DW.symm (c : AdelicGroupPoints ℚ GQ)).2 ∈ (UW : Set (awayKernel ℚ GQ T))} := rfl
  have hM : M' (splitCentralizerValueBox DW ΘW x BW (UW : Set (awayKernel ℚ GQ T))) =
      M (divisionCentralizerBox D T y Kc) :=
    (eq_transportOrbitSubgroupMeasure_setOf hglob M M' hM'
      (fun z : AdelicGroupPoints ℚ GQ =>
        (∀ k, (DW.symm z).1 k ∈ BW k) ∧ (DW.symm z).2 ∈ (UW : Set (awayKernel ℚ GQ T)))
      _ _ hSx hSy).trans (congrArg M hbox)
  have hmT' : ∀ k, mT k = transportOrbitSubgroupMeasure (hDj (d k)) (mC (d k)) := fun k =>
    congrFun hmT k
  have hm : ∀ k, mT k (Subtype.val ⁻¹' BW k) = mC (d k) (Kc (d k)) := fun k => by
    refine (eq_transportOrbitSubgroupMeasure_preimage_val (hDj (d k)) (mC (d k)) (mT k)
      (hmT' k) (BW k)).trans ?_
    change mC (d k) (Subtype.val ⁻¹' (Subtype.val '' Kc (d k))) = _
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  have htl : ((NE.tailMeasure hST (UW : Set (awayKernel ℚ GQ T))).toReal : ℂ) = 1 := by
    rw [show NE.tailMeasure hST (UW : Set _) = 1 from NE.tailMeasure_unit hST]
    simp
  unfold massWeightedTwistedOrbitalIntegral at h
  rw [hM, hφT, htl, mul_one] at h
  refine h.trans (congrArg₂ (· * ·) (congrArg ((NE.scalar : ℂ) * ·)
    ((Finset.prod_congr rfl fun k _ =>
      congrArg (fun z : ℝ≥0∞ => ((z.toReal : ℝ) : ℂ)) (hm k)).trans
        (Equiv.prod_comp d fun v => ((mC v (Kc v)).toReal : ℂ))))
    (Equiv.prod_comp d fun v => twistedOrbitalIntegral (θW v) (r v : PlaceGroupPoints ℚ GQ v)
      (νD v) (φT v)))

set_option maxHeartbeats 2000000 in
/-- **Unitary side on the box.** Let `a`, `y`, `T`, `mC`, `Kc` be as in
`measure_divisionCentralizerBox_toReal_ne_zero` (the good-level conditions on `y` are not needed
here), the `mC v` moreover right invariant, with `NF` local Haar measures giving the good levels volume one outside `S ⊆ T`. Let
`x ∈ G₀(𝔸_ℚ)` have image `h⁻¹ (1 ⊗ a) h`, with `x_i` in the good level and satisfying its coset
condition and `h_i` in the good level at every `i ∉ T`, and components `x_v = r v`, `h_v = g v`
at `v ∈ T` (so the image of `r v` is `(g v)⁻¹ (1 ⊗ a) (g v)`). Let `νU v` be compatible with
`NF.localMeasure v` and the image of `mC v` under the local centralizer correspondence, `M` a
right-invariant Haar measure on the twisted centralizer of `y` and `ν` compatible with Haar measure and the
image of `M` under the adelic centralizer correspondence at `x`. If `f` is the restricted tensor
product over `T` of `fT`, then the orbital integral of `f` at `x`, weighted by the real `M`-mass
of `divisionCentralizerBox D T y Kc`, is `c_F · Π_v mC v (Kc v)` times the product over `v ∈ T`
of the local orbital integrals at `r v`. -/
theorem divisionCentralizerBox_mul_unitaryOrbitalIntegral
    [(haar : Measure (AdelicGroupPoints ℚ G₀)).IsMulRightInvariant]
    {S : Finset (Place ℚ)} (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {T : Finset (Place ℚ)} (hST : S ⊆ T)
    (mC : ∀ v, Measure (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y)))
    [hmC : ∀ v, (mC v).IsHaarMeasure] [∀ v, (mC v).IsMulRightInvariant]
    (Kc : ∀ v, Set (twistedCentralizer (divisionRationalLocalTwist D v) (atPlace ℚ GQ v y)))
    (hKc : ∀ v, IsCompact (Kc v))
    {x : AdelicGroupPoints ℚ G₀} {h : AdelicGroupPoints ℚ GQ}
    (hx : jA x = h⁻¹ * divisionRationalAdelicPoint D a * h)
    (htail : ∀ i ∉ T, atPlace ℚ G₀ i x ∈ unitaryGoodLevels D i ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i)) (atPlace ℚ G₀ i x)
        (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) ∧
      atPlace ℚ GQ i h ∈ divisionGoodLevels D i)
    (r : ∀ v : T, PlaceGroupPoints ℚ G₀ v) (g : ∀ v : T, PlaceGroupPoints ℚ GQ v)
    (hr : ∀ v : T, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
      (r v) = (g v)⁻¹ * divisionRationalLocalPoint D v a * g v)
    (hxT : ∀ v : T, atPlace ℚ G₀ v x = r v) (hhT : ∀ v : T, atPlace ℚ GQ v h = g v)
    (νU : ∀ v : T, Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id (PlaceGroupPoints ℚ G₀ v)) (r v))))
    (hνU : ∀ v : T, IsCompatible _ (NF.localMeasure v) (Measure.map
      (placeFibreCentralizerEquiv D ha hreg v (atPlace_mul_divisionRationalLocalTwist D hy v)
        (hr v)) (mC v)) (νU v))
    (M : Measure (twistedCentralizer (divisionRationalAdelicTwist D) y))
    [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (AdelicGroupPoints ℚ G₀)) x)))
    (hν : IsCompatible _ haar (Measure.map (adelicFibreCentralizerEquiv D ha hreg hy hx) M) ν)
    (fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ) (f : AdelicGroupPoints ℚ G₀ → ℂ)
    (hf : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f) :
    ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) *
        twistedOrbitalIntegral (MonoidHom.id (AdelicGroupPoints ℚ G₀)) x ν f =
      (NF.scalar : ℂ) * (∏ v : T, ((mC v (Kc v)).toReal : ℂ)) *
        ∏ v : T, twistedOrbitalIntegral (MonoidHom.id (PlaceGroupPoints ℚ G₀ v)) (r v) (νU v)
          (fT v) := by
  let d := T.equivFin.symm
  let idG := MonoidHom.id (AdelicGroupPoints ℚ G₀)
  let θG : ∀ i, PlaceGroupPoints ℚ G₀ i →* PlaceGroupPoints ℚ G₀ i :=
    fun i => MonoidHom.id (PlaceGroupPoints ℚ G₀ i)
  have hG : ∀ z i, atPlace ℚ G₀ i (idG z) = θG i (atPlace ℚ G₀ i z) := fun _ _ => rfl
  let DG := finiteSetDecompositionFin ℚ G₀ T d
  let JG := awayKernelTwist (T := T) idG θG hG
  let xJ := (DG.symm x).2
  let UG := awayUnitOpenSubgroup (T := T) (unitaryGoodLevels D) (NF.away_unit_open T)
  let hDG := twist_finiteSetDecompositionFin (e := d) idG θG hG
  have hJc' := continuous_awayKernelTwist (T := T) idG θG hG continuous_id
  have hUG : IsCompact (UG : Set (awayKernel ℚ G₀ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NF.uniformlyIntegral
      (fun i hi => NF.unit_compact i (fun hs => hi (hST hs)))
  have hxJ : xJ ∈ UG := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ G₀ T d x hi]
    exact (htail i hi).1
  have hJG : ∀ k ∈ UG, JG k ∈ UG := fun _ hk => hk
  have hcJG : IsTwistedCosetCondition JG xJ (UG : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ idG θG hG NF.uniformlyIntegral xJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ G₀ T d x hi]
    exact (htail i hi).2.1
  have hy₀ : ∀ v, atPlace ℚ GQ v y * divisionRationalLocalTwist D v (atPlace ℚ GQ v y) =
      divisionRationalLocalPoint D v a := fun v => atPlace_mul_divisionRationalLocalTwist D hy v
  have hcommX : ∀ c c' : twistedCentralizer idG x, c * c' = c' * c :=
    centralizerAtPlace_mul_comm idG θG hG fun i =>
      localUnitaryCentralizer_mul_comm D ha hreg i (hy₀ i)
        (affinePointsTarget_atPlace_eq_conj D hx i)
  have : (NF.tailMeasure hST).Regular := regular_of_isHaarMeasure _
  have : (NF.tailMeasure hST).IsMulRightInvariant := NF.tail_rightInvariant hST
  have := (isClosed_twistedCentralizer JG hJc' xJ).locallyCompactSpace
  obtain ⟨mJG, hmJG⟩ : ∃ m : Measure (twistedCentralizer JG xJ), m.IsHaarMeasure :=
    ⟨Measure.haar, inferInstanceAs
      (Measure.haar : Measure (twistedCentralizer JG xJ)).IsHaarMeasure⟩
  have : mJG.Regular := regular_of_isHaarMeasure _
  have : mJG.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJG
    (awayCentralizer_mul_comm d idG θG hG x hcommX)
  obtain ⟨νJG, hνJG⟩ := compatibleMeasureExists (twistedCentralizer JG xJ)
    (isClosed_twistedCentralizer JG hJc' xJ) (NF.tailMeasure hST) mJG
  let eU (v : T) := placeFibreCentralizerEquiv D ha hreg v (hy₀ v) (hr v)
  have : ∀ v : T, LocallyCompactSpace (twistedCentralizer (θG v) (r v)) := fun v =>
    (isClosed_twistedCentralizer (θG v) continuous_id (r v)).locallyCompactSpace
  have := (isClosed_twistedCentralizer idG continuous_id x).locallyCompactSpace
  have hUh : ∀ v : T, (Measure.map (eU v) (mC v)).IsHaarMeasure := fun v =>
    (eU v).isHaarMeasure_map (mC v)
  have hUr : ∀ v : T, (Measure.map (eU v) (mC v)).IsMulRightInvariant := fun v => by
    have := hUh v
    exact isMulRightInvariant_of_forall_mul_comm _
      (localUnitaryCentralizer_mul_comm D ha hreg v (hy₀ v) (hr v))
  have hUo : ∀ v : T, (Measure.map (eU v) (mC v)).IsOpenPosMeasure := fun v =>
    (hUh v).toIsOpenPosMeasure
  have hUf : ∀ v : T, IsFiniteMeasureOnCompacts (Measure.map (eU v) (mC v)) := fun v =>
    (hUh v).toIsFiniteMeasureOnCompacts
  let E := adelicFibreCentralizerEquiv D ha hreg hy hx
  have hEh : (Measure.map E M).IsHaarMeasure := E.isHaarMeasure_map M
  have : (Measure.map E M).IsMulRightInvariant := by
    have := hEh
    exact isMulRightInvariant_of_forall_mul_comm _ hcommX
  let BGT (v : T) : Set (PlaceGroupPoints ℚ G₀ v) := Subtype.val '' (eU v '' Kc v)
  let BG (k : Fin T.card) : Set (PlaceGroupPoints ℚ G₀ (d k)) := BGT (d k)
  have hBG : ∀ k, MeasurableSet (BG k) := fun k =>
    (((hKc (d k)).image (eU (d k)).continuous).image
      continuous_subtype_val).isClosed.measurableSet
  have hp : DG.symm x = ((fun k => (r (d k) : PlaceGroupPoints ℚ G₀ (d k))), xJ) :=
    finiteSetDecompositionFin_symm_eq_of_atPlace d x _ (fun k => hxT (d k))
      (fun i hi => (atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ G₀ T d x hi).symm)
  have hfT : splitProductFunction DG (fun k => fT (d k)) (UG : Set (awayKernel ℚ G₀ T)) = f :=
    splitProductFunction_eq_of_factorization d (Finset.Subset.refl T) hf
      (f' := fT) (fun _ _ => rfl) (fun _ hi hi' => (hi' hi).elim)
  have h1 := massWeightedTwistedOrbitalIntegral_splitValueBox DG (fun k => θG (d k))
    (fun _ => continuous_id) JG hJc' idG hDG x
    ((fun k => (r (d k) : PlaceGroupPoints ℚ G₀ (d k))), xJ) hp hcommX
    (fun k => NF.localMeasure (d k))
    (fun k => Measure.map (eU (d k)) (mC (d k)))
    (fun k => νU (d k)) (fun k => hνU (d k))
    (NF.tailMeasure hST) UG hUG hJG hxJ mJG νJG hνJG hcJG
    (Measure.map E M) NF.scalar haar (NF.ambient_eq_smul hST d)
    ν hν BG hBG (fun k => fT (d k))
  have hbG : splitCentralizerValueBox DG idG x BG (UG : Set (awayKernel ℚ G₀ T)) =
      {c : twistedCentralizer idG x |
        (∀ v : T, atPlace ℚ G₀ v (c : AdelicGroupPoints ℚ G₀) ∈ BGT v) ∧
        ∀ i ∉ T, atPlace ℚ G₀ i (c : AdelicGroupPoints ℚ G₀) ∈ unitaryGoodLevels D i} :=
    splitCentralizerValueBox_eq_setOf_atPlace d idG x BGT (unitaryGoodLevels D)
  have hpre : E ⁻¹' splitCentralizerValueBox DG idG x BG (UG : Set (awayKernel ℚ G₀ T)) =
      divisionCentralizerBox D T y Kc := by
    rw [hbG]
    ext c
    refine and_congr (forall_congr' fun v => ?_)
      (forall_congr' fun i => imp_congr_right fun hi => ?_)
    · rw [atPlace_adelicFibreCentralizerEquiv D ha hreg hy hx c v,
        placeFibreCentralizerEquiv_val_congr D ha hreg v _ _ (hr v) (hhT v)]
      change _ ∈ Subtype.val '' (eU v '' Kc v) ↔ _ ∈ Subtype.val '' Kc v
      rw [Subtype.val_injective.mem_set_image]
      exact ((eU v).injective.mem_set_image).trans
        (Subtype.val_injective.mem_set_image).symm
    · rw [atPlace_adelicFibreCentralizerEquiv D ha hreg hy hx c i]
      exact placeFibreCentralizerEquiv_mem_unitaryGoodLevels_iff D ha hreg i _ _
        (htail i hi).2.2 _
  have hM : Measure.map E M (splitCentralizerValueBox DG idG x BG (UG : Set _)) =
      M (divisionCentralizerBox D T y Kc) := by
    rw [Measure.map_apply (show Measurable E from E.continuous.measurable)
      (measurableSet_splitCentralizerValueBox d idG x BG hBG UG), hpre]
  have hm : ∀ k, Measure.map (eU (d k)) (mC (d k)) (Subtype.val ⁻¹' BG k) =
      mC (d k) (Kc (d k)) := fun k => by
    rw [Measure.map_apply
      (show Measurable (eU (d k)) from (eU (d k)).continuous.measurable)
      (measurable_subtype_coe (hBG k))]
    change mC (d k) ((eU (d k)) ⁻¹'
      (Subtype.val ⁻¹' (Subtype.val '' (eU (d k) '' Kc (d k))))) = _
    rw [Set.preimage_image_eq _ Subtype.val_injective,
      Set.preimage_image_eq _ (eU (d k)).injective]
  have htl : ((NF.tailMeasure hST (UG : Set (awayKernel ℚ G₀ T))).toReal : ℂ) = 1 := by
    rw [show NF.tailMeasure hST (UG : Set _) = 1 from NF.tailMeasure_unit hST]
    simp
  unfold massWeightedTwistedOrbitalIntegral at h1
  rw [hM, hfT, htl, mul_one] at h1
  refine h1.trans (congrArg₂ (· * ·) (congrArg ((NF.scalar : ℂ) * ·)
    ((Finset.prod_congr rfl fun k _ =>
      congrArg (fun z : ℝ≥0∞ => ((z.toReal : ℝ) : ℂ)) (hm k)).trans
        (Equiv.prod_comp d fun v => ((mC v (Kc v)).toReal : ℂ))))
    (Equiv.prod_comp d fun v => twistedOrbitalIntegral (θG v) (r v) (νU v) (fT v)))

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Global stable matching on a regular twisted norm fibre.** Let `a ∈ Aˣ` be unitary and
regular, `y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a`, `y' ∈ G₀(𝔸_ℚ)` and `g ∈ G_ℚ(𝔸_ℚ)`. Let `NE`,
`NF` be local Haar measures giving the good levels volume one outside `S`, and `T ⊇ S` finite
such that outside `T`: `y_v`, `y'_v` and `g_v` lie in the good levels and the coset conditions
for the good levels hold at `y_v` and `y'_v`. At each place `v ∈ T` let `rD v` represent the
twisted classes of the local fibre of `1 ⊗ a` and `rU v` the conjugacy classes of the local
stable set, the image of `rU v l` being `(gU v l)⁻¹ (1 ⊗ a) (gU v l)`, and suppose the local
functions match stably at `v` (`IsPlaceStableFibreMatching`, with base point `y_v`). For `t`
choosing an index of `rD v` at every `v ∈ T`, let `Y t` be a point of the global fibre with
components `rD v (t v)` at `v ∈ T` and `y_i` at `i ∉ T`; for `t'` choosing an index of `rU v` at
every `v ∈ T`, let `Y' t'` and `gY t'` have components `rU v (t' v)`, `gU v (t' v)` at `v ∈ T`
and `y'_i`, `g_i` at `i ∉ T`, the image of `Y' t'` being `(gY t')⁻¹ (1 ⊗ a) (gY t')`. Let `M` be
a right-invariant Haar measure on the twisted centralizer of `y`, `ν t` quotient measures
compatible with Haar measure and `M` carried to the (equal) twisted centralizer of `Y t`, and
`ν' t'` quotient measures compatible with Haar measure and the image of `M` under the adelic
centralizer correspondence at `Y' t'`. If `φ` and `f` are restricted tensor products over `T` of
the local functions, then `c_F · Σ_t TO_{Y t}(φ) = c_E · Σ_{t'} O_{Y' t'}(f)`, with `c_E`, `c_F`
the ratios of ambient Haar measure to the product measures of `NE`, `NF`. -/
theorem divisionUnitaryStableOrbital_matching
    [(haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant]
    [(haar : Measure (AdelicGroupPoints ℚ G₀)).IsMulRightInvariant]
    {S : Finset (Place ℚ)} (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {y' : AdelicGroupPoints ℚ G₀} {g : AdelicGroupPoints ℚ GQ}
    (T : Finset (Place ℚ)) (hST : S ⊆ T)
    (htail : ∀ i ∉ T,
      atPlace ℚ GQ i y ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i) (atPlace ℚ GQ i y)
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)) ∧
      atPlace ℚ G₀ i y' ∈ unitaryGoodLevels D i ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i)) (atPlace ℚ G₀ i y')
        (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) ∧
      atPlace ℚ GQ i g ∈ divisionGoodLevels D i)
    (φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (rD : ∀ v : T, ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D a v))
    (rU : ∀ v : T, ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D a v))
    (gU : ∀ v : T, Fin (rU v).count → PlaceGroupPoints ℚ GQ v)
    (hgU : ∀ (v : T) (l : Fin (rU v).count),
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        ((rU v).rep l : PlaceGroupPoints ℚ G₀ v) =
          (gU v l)⁻¹ * divisionRationalLocalPoint D v a * gU v l)
    (hloc : ∀ v : T, IsPlaceStableFibreMatching D ha hreg v
      (atPlace_mul_divisionRationalLocalTwist D hy v) (rD v) (rU v) (gU v) (hgU v)
      (NE.localMeasure v) (NF.localMeasure v) (φT v) (fT v))
    (φ : AdelicGroupPoints ℚ GQ → ℂ) (hφ : IsAdelicFactorization ℚ T φT (divisionGoodLevels D) φ)
    (f : AdelicGroupPoints ℚ G₀ → ℂ) (hf : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f)
    (Y : (∀ v : T, Fin (rD v).count) → AdelicGroupPoints ℚ GQ)
    (hYT : ∀ t (v : T), atPlace ℚ GQ v (Y t) = ((rD v).rep (t v) : PlaceGroupPoints ℚ GQ v))
    (hYout : ∀ t, ∀ i ∉ T, atPlace ℚ GQ i (Y t) = atPlace ℚ GQ i y)
    (hYfib : ∀ t, Y t * divisionRationalAdelicTwist D (Y t) = divisionRationalAdelicPoint D a)
    (Y' : (∀ v : T, Fin (rU v).count) → AdelicGroupPoints ℚ G₀)
    (gY : (∀ v : T, Fin (rU v).count) → AdelicGroupPoints ℚ GQ)
    (hY'T : ∀ t (v : T), atPlace ℚ G₀ v (Y' t) = ((rU v).rep (t v) : PlaceGroupPoints ℚ G₀ v))
    (hgYT : ∀ t (v : T), atPlace ℚ GQ v (gY t) = gU v (t v))
    (hY'out : ∀ t, ∀ i ∉ T, atPlace ℚ G₀ i (Y' t) = atPlace ℚ G₀ i y')
    (hgYout : ∀ t, ∀ i ∉ T, atPlace ℚ GQ i (gY t) = atPlace ℚ GQ i g)
    (hY'conj : ∀ t, jA (Y' t) = (gY t)⁻¹ * divisionRationalAdelicPoint D a * gY t)
    (M : Measure (twistedCentralizer (divisionRationalAdelicTwist D) y))
    [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : ∀ t, Measure (LeftQuotient (twistedCentralizer (divisionRationalAdelicTwist D) (Y t))))
    (hν : ∀ t, IsCompatible _ haar (transportOrbitSubgroupMeasure
      (twistedCentralizer_divisionRationalAdelicTwist_eq D ha hreg (hYfib t) hy) M) (ν t))
    (ν' : ∀ t, Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id (AdelicGroupPoints ℚ G₀)) (Y' t))))
    (hν' : ∀ t, IsCompatible _ haar
      (Measure.map (adelicFibreCentralizerEquiv D ha hreg hy (hY'conj t)) M) (ν' t)) :
    (NF.scalar : ℂ) * ∑ t, twistedOrbitalIntegral (divisionRationalAdelicTwist D) (Y t) (ν t) φ =
      (NE.scalar : ℂ) * ∑ t, twistedOrbitalIntegral (MonoidHom.id (AdelicGroupPoints ℚ G₀))
        (Y' t) (ν' t) f := by
  classical
  let θW := divisionRationalLocalTwist D
  let θG : ∀ i, PlaceGroupPoints ℚ G₀ i →* PlaceGroupPoints ℚ G₀ i :=
    fun i => MonoidHom.id (PlaceGroupPoints ℚ G₀ i)
  have hθWc : ∀ i, Continuous (θW i) := fun i => continuous_divisionRationalLocalTwist D i
  have hy₀ : ∀ v, atPlace ℚ GQ v y * θW v (atPlace ℚ GQ v y) =
      divisionRationalLocalPoint D v a := fun v => atPlace_mul_divisionRationalLocalTwist D hy v
  -- local centralizer measures at `y` and compact neighbourhoods of `1`
  have : ∀ v, LocallyCompactSpace (twistedCentralizer (θW v) (atPlace ℚ GQ v y)) := fun v =>
    (isClosed_twistedCentralizer (θW v) (hθWc v) (atPlace ℚ GQ v y)).locallyCompactSpace
  obtain ⟨mC, hmC⟩ : ∃ mC : ∀ v, Measure (twistedCentralizer (θW v) (atPlace ℚ GQ v y)),
      ∀ v, (mC v).IsHaarMeasure := ⟨fun v => Measure.haar, fun v => inferInstanceAs
        (Measure.haar : Measure (twistedCentralizer (θW v) (atPlace ℚ GQ v y))).IsHaarMeasure⟩
  have hex (v : Place ℚ) : ∃ K : Set (twistedCentralizer (θW v) (atPlace ℚ GQ v y)),
      IsCompact K ∧ K ∈ 𝓝 1 := exists_compact_mem_nhds _
  choose Kc hKc hKn using hex
  -- the box identities, one point at a time
  have hMb : ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (measure_divisionCentralizerBox_toReal_ne_zero D NE ha hreg hy
      hST (fun i hi => ⟨(htail i hi).1, (htail i hi).2.1⟩) mC Kc hKc hKn M)
  -- local quotient measures at the representatives
  have : ∀ v, (NE.localMeasure v).Regular := fun v => regular_of_isHaarMeasure _
  have : ∀ v, (NF.localMeasure v).Regular := fun v => regular_of_isHaarMeasure _
  have : ∀ v, (NE.localMeasure v).IsMulRightInvariant := NE.local_rightInvariant
  have : ∀ v, (NF.localMeasure v).IsMulRightInvariant := NF.local_rightInvariant
  have : ∀ (v : T) (j : Fin (rD v).count), LocallyCompactSpace
      (twistedCentralizer (θW v) ((rD v).rep j : PlaceGroupPoints ℚ GQ v)) := fun v j =>
    (isClosed_twistedCentralizer (θW v) (hθWc v) _).locallyCompactSpace
  have : ∀ (v : T) (l : Fin (rU v).count), LocallyCompactSpace
      (twistedCentralizer (θG v) ((rU v).rep l : PlaceGroupPoints ℚ G₀ v)) := fun v l =>
    (isClosed_twistedCentralizer (θG v) continuous_id _).locallyCompactSpace
  have hmCr : ∀ v, (mC v).IsMulRightInvariant := fun v =>
    isMulRightInvariant_of_forall_mul_comm (mC v)
      (localTwistedCentralizer_mul_comm D ha hreg v (hy₀ v))
  have hDj : ∀ (v : T) (j : Fin (rD v).count),
      twistedCentralizer (θW v) ((rD v).rep j : PlaceGroupPoints ℚ GQ v) =
        twistedCentralizer (θW v) (atPlace ℚ GQ v y) := fun v j =>
    twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg v ((rD v).rep j).2 (hy₀ v)
  have : ∀ (v : T) (j : Fin (rD v).count),
      (transportOrbitSubgroupMeasure (hDj v j) (mC v)).IsHaarMeasure := fun v j =>
    transportOrbitSubgroupMeasure_isHaarMeasure _ _
  have : ∀ (v : T) (j : Fin (rD v).count),
      (transportOrbitSubgroupMeasure (hDj v j) (mC v)).IsMulRightInvariant := fun v j =>
    transportOrbitSubgroupMeasure_isMulRightInvariant _ _
  have : ∀ (v : T) (j : Fin (rD v).count),
      (transportOrbitSubgroupMeasure (hDj v j) (mC v)).Regular := fun v j =>
    regular_of_isHaarMeasure _
  let eU (v : T) (l : Fin (rU v).count) :=
    placeFibreCentralizerEquiv D ha hreg v (hy₀ v) (hgU v l)
  have : ∀ (v : T) (l : Fin (rU v).count),
      (Measure.map (eU v l) (mC v)).IsHaarMeasure := fun v l =>
    (eU v l).isHaarMeasure_map (mC v)
  have : ∀ (v : T) (l : Fin (rU v).count),
      (Measure.map (eU v l) (mC v)).IsMulRightInvariant := fun v l =>
    isMulRightInvariant_of_forall_mul_comm _
      (localUnitaryCentralizer_mul_comm D ha hreg v (hy₀ v) (hgU v l))
  have : ∀ (v : T) (l : Fin (rU v).count), (Measure.map (eU v l) (mC v)).Regular := fun v l =>
    regular_of_isHaarMeasure _
  have hexD : ∀ (v : T) (j : Fin (rD v).count), ∃ ν₁ : Measure (LeftQuotient
      (twistedCentralizer (θW v) ((rD v).rep j : PlaceGroupPoints ℚ GQ v))),
      IsCompatible _ (NE.localMeasure v) (transportOrbitSubgroupMeasure (hDj v j) (mC v)) ν₁ :=
    fun v j => compatibleMeasureExists _ (isClosed_twistedCentralizer (θW v) (hθWc v) _) _ _
  choose νD hνD using hexD
  have hexU : ∀ (v : T) (l : Fin (rU v).count), ∃ ν₂ : Measure (LeftQuotient
      (twistedCentralizer (θG v) ((rU v).rep l : PlaceGroupPoints ℚ G₀ v))),
      IsCompatible _ (NF.localMeasure v) (Measure.map (eU v l) (mC v)) ν₂ :=
    fun v l => compatibleMeasureExists _ (isClosed_twistedCentralizer (θG v) continuous_id _) _ _
  choose νU hνU using hexU
  let gD (v : T) (j : Fin (rD v).count) : ℂ :=
    twistedOrbitalIntegral (θW v) ((rD v).rep j : PlaceGroupPoints ℚ GQ v) (νD v j) (φT v)
  let gG (v : T) (l : Fin (rU v).count) : ℂ :=
    twistedOrbitalIntegral (θG v) ((rU v).rep l : PlaceGroupPoints ℚ G₀ v) (νU v l) (fT v)
  have hsum : ∀ v, ∑ j, gD v j = ∑ l, gG v l := fun v =>
    hloc v (mC v) (νD v) (νU v) (hνD v) (hνU v)
  let mass : ℂ := ∏ v : T, ((mC v (Kc v)).toReal : ℂ)
  have hdiv : ∀ t, ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) *
      twistedOrbitalIntegral (divisionRationalAdelicTwist D) (Y t) (ν t) φ =
        (NE.scalar : ℂ) * mass * ∏ v : T, gD v (t v) := fun t =>
    divisionCentralizerBox_mul_twistedOrbitalIntegral D NE ha hreg hy hST
      (fun i hi => ⟨(htail i hi).1, (htail i hi).2.1⟩) mC Kc hKc (hYfib t) (hYout t)
      (fun v => (rD v).rep (t v)) (hYT t) (fun v => νD v (t v)) (fun v => hνD v (t v))
      M (ν t) (hν t) φT φ hφ
  have huni : ∀ t, ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) *
      twistedOrbitalIntegral (MonoidHom.id (AdelicGroupPoints ℚ G₀)) (Y' t) (ν' t) f =
        (NF.scalar : ℂ) * mass * ∏ v : T, gG v (t v) := fun t =>
    divisionCentralizerBox_mul_unitaryOrbitalIntegral D NF ha hreg hy hST mC Kc hKc
      (hY'conj t)
      (fun i hi => ⟨by rw [hY'out t i hi]; exact (htail i hi).2.2.1,
        by rw [hY'out t i hi]; exact (htail i hi).2.2.2.1,
        by rw [hgYout t i hi]; exact (htail i hi).2.2.2.2⟩)
      (fun v => ((rU v).rep (t v) : PlaceGroupPoints ℚ G₀ v)) (fun v => gU v (t v))
      (fun v => hgU v (t v)) (hY'T t) (hgYT t) (fun v => νU v (t v)) (fun v => hνU v (t v))
      M (ν' t) (hν' t) fT f hf
  -- assemble: sums over the choices of representatives are products of local sums
  have hD : ∑ t : (∀ v : T, Fin (rD v).count), ∏ v : T, gD v (t v) = ∏ v, ∑ j, gD v j :=
    (Fintype.prod_sum fun v j => gD v j).symm
  have hG' : ∑ t : (∀ v : T, Fin (rU v).count), ∏ v : T, gG v (t v) = ∏ v, ∑ l, gG v l :=
    (Fintype.prod_sum fun v l => gG v l).symm
  have hL : ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) *
      ((NF.scalar : ℂ) *
        ∑ t, twistedOrbitalIntegral (divisionRationalAdelicTwist D) (Y t) (ν t) φ) =
      (NF.scalar : ℂ) * ((NE.scalar : ℂ) * mass) * ∏ v, ∑ j, gD v j := by
    rw [mul_left_comm ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ), Finset.mul_sum,
      Finset.sum_congr rfl fun t _ => hdiv t, ← Finset.mul_sum, hD]
    ring
  have hR : ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ) *
      ((NE.scalar : ℂ) * ∑ t, twistedOrbitalIntegral (MonoidHom.id (AdelicGroupPoints ℚ G₀))
        (Y' t) (ν' t) f) =
      (NE.scalar : ℂ) * ((NF.scalar : ℂ) * mass) * ∏ v, ∑ l, gG v l := by
    rw [mul_left_comm ((M (divisionCentralizerBox D T y Kc)).toReal : ℂ), Finset.mul_sum,
      Finset.sum_congr rfl fun t _ => huni t, ← Finset.mul_sum, hG']
    ring
  rw [sum_univ_fintype_congr (α := ∀ v : T, Fin (rD v).count) _,
    sum_univ_fintype_congr (α := ∀ v : T, Fin (rU v).count) _]
  apply mul_left_cancel₀ hMb
  rw [hL, hR, Finset.prod_congr rfl fun v _ => hsum v]
  ring

end Global

end Langlands.Shimura.HarrisClozel
