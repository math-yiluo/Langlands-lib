import Langlands.Endoscopy.Real.ProductRealRotationTraceSelection

/-! # Borel measurability of the intrinsic twisted elliptic scalar -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EvenOrthogonal EllipticPlanes EllipticCohomology EllipticSliced
open EllipticDenominator (product product_pull_ne_zero)

section
variable {m : ℕ} {d : ℝˣ} {b : Half m → ℕ}

private theorem continuous_pull (w : SignedOrder m) : Continuous w.pullCircle := by
  apply continuous_pi
  intro i
  unfold SignedOrder.pullCircle
  split <;> first | exact (continuous_apply _).inv | exact continuous_apply _

private theorem continuous_product : Continuous (product (m := m)) := by
  have h (i : Fin m) : Continuous (fun a : Points m => a (some i)) := continuous_apply _
  unfold product
  apply Continuous.mul
  · refine continuous_finsetProd _ fun p _ => Continuous.mul (continuous_const.sub ?_) (continuous_const.sub ?_)
    · exact Units.continuous_val.comp ((h p.val.2).div' (h p.val.1))
    · exact Units.continuous_val.comp ((h p.val.1).mul (h p.val.2)).inv
  · refine continuous_finsetProd _ fun i _ => continuous_const.sub ?_
    exact (Units.continuous_val.comp (h i).inv).pow 2

theorem continuous_twistedEntry (t : PairSigns m) (b : Half m → ℕ) (y : PairSigns m) :
    Continuous (fun u : simpleCoordinates m => twistedEntry t b u.val y) := by
  have h : Continuous (includeCircle m) := continuous_pi fun i =>
    (show Continuous Circle.toUnits from Units.isEmbedding_val₀.continuous_iff.mpr
      continuous_subtype_val).comp (continuous_apply i)
  unfold twistedEntry
  refine continuous_const.mul (continuous_finsetSum _ fun w _ => ?_)
  by_cases hw : w.pullSigns t = y
  · simp only [ite_eq_left hw,characterTerm,tuple]
    have hp := (continuous_pull w).comp (continuous_subtype_val (p := (· ∈ simpleCoordinates m)))
    exact (Units.continuous_val.comp ((ellipticCharacter b).continuous.comp hp)).div
      (continuous_product.comp (h.comp hp)) (fun u => product_pull_ne_zero u.val u.property w)
  · simp only [ite_eq_right hw]
    exact continuous_const

theorem regularEntry_parametrize {t : PairSigns m} {e : Chart d t} (E : ComplexChart e)
    (hb : b none = 0) (y : PairSigns m) (g : full m d) (u : simpleCoordinates m) :
    regularEntry b y (g * (e.rotate u.val * E.realMirror) * g⁻¹) = twistedEntry t b u.val y := by
  rw [regularEntry_conjugate hb]
  exact regularEntry_eq hb y (a := (t,u.val))
    ⟨⟨e,E,(E.realizes_iff_realMirror _ _).mpr rfl⟩,u.property⟩

private theorem isSigmaCompact_entry_inter [SigmaCompactSpace (full m d)]
    (hb : b none = 0) (y t : PairSigns m) {S : Set ℂ} (hS : IsClosed S) :
    IsSigmaCompact (regularEntry b y ⁻¹' S ∩ regularChartSet d t) := by
  by_cases he : Nonempty (Chart d t)
  · obtain ⟨e⟩ := he
    obtain ⟨E⟩ := realEllipticComplexification m d t e
    have : LocallyCompactSpace (simpleCoordinates m) := (isOpen_simpleCoordinates m).locallyCompactSpace
    let f (x : full m d × simpleCoordinates m) := x.1 * (e.rotate x.2.val * E.realMirror) * x.1⁻¹
    have hf : Continuous f := (continuous_fst.mul ((e.continuous_rotate.comp
      (continuous_subtype_val.comp continuous_snd)).mul continuous_const)).mul continuous_fst.inv
    have hfe : Continuous (regularEntry b y ∘ f) := by
      have heq : regularEntry b y ∘ f = fun x => twistedEntry t b x.2.val y := by
        funext x
        exact regularEntry_parametrize E hb y x.1 x.2
      rw [heq]
      exact (continuous_twistedEntry t b y).comp continuous_snd
    rw [regularChartSet_eq_range E,← Set.image_preimage_eq_inter_range]
    exact IsSigmaCompact.image hf (isSigmaCompact_univ.of_isClosed_subset (hS.preimage hfe)
      (Set.subset_univ _))
  · have hz : regularChartSet d t = ∅ := Set.eq_empty_of_forall_notMem fun _ h => he ⟨h.choose⟩
    rw [hz,Set.inter_empty]
    exact isSigmaCompact_empty

theorem measurable_regularEntry_comp [SigmaCompactSpace (full m d)] [T2Space (full m d)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → full m d} (hf : Continuous f) (hb : b none = 0) (y : PairSigns m) :
    Measurable (regularEntry b y ∘ f) := by
  have aux {T : Set (full m d)} (hT : IsSigmaCompact T) : MeasurableSet (f ⁻¹' T) := by
    obtain ⟨K,hK,hU⟩ := hT
    rw [← hU,Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i => ((hK i).isClosed.preimage hf).measurableSet
  let U := ⋃ t : PairSigns m, regularChartSet d t
  have hU : MeasurableSet (f ⁻¹' U) := aux (isSigmaCompact_iUnion _
    (fun t => isSigmaCompact_regularChartSet d t))
  apply measurable_of_isClosed
  intro S hS
  have hA : MeasurableSet (f ⁻¹' (regularEntry b y ⁻¹' S ∩ U)) := by
    apply aux
    unfold U
    rw [Set.inter_iUnion]
    exact isSigmaCompact_iUnion _ fun t => isSigmaCompact_entry_inter hb y t hS
  have hz (x : X) (hx : f x ∉ U) : regularEntry b y (f x) = 0 := by
    have hn : ¬ ∃ a, RegularCoordinates (f x) a := fun h =>
      hx (Set.mem_iUnion.mpr (exists_regularCoordinates_iff.mp h))
    exact ite_eq_right hn
  by_cases h : 0 ∈ S
  · convert hA.union hU.compl using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Function.comp_apply]
    by_cases hx : f x ∈ U
    · simp [hx]
    · simp [hx,hz x hx,h]
  · convert hA using 1
    ext x
    simp only [Set.mem_preimage,Set.mem_inter_iff,Function.comp_apply]
    by_cases hx : f x ∈ U
    · simp [hx]
    · simp [hx,hz x hx,h]

end

namespace Frame.RotationModel

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {d : ℝˣ} {e : Chart d z} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

/-- The intrinsic scalar on the connected slice, zero outside the regular elliptic region. -/
def regularSlice (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (b : Half m → ℕ)
    (y : PairSigns m) (g : R.zeroGroup) : ℂ :=
  regularEntry b y (M.negativeCoset E hm hm' g).val

theorem measurable_regularSlice {b : Half m → ℕ} (hb : b none = 0) (y : PairSigns m) :
    Measurable (M.regularSlice E hm hm' b y) := by
  let H := (homeomorphProd (M.mirrorAction E)).symm.trans (M.mirrorHomeomorph E hm hm').toHomeomorph
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace G := R.locallyCompactSpace
  have : SecondCountableTopology G := R.secondCountableTopology
  have : T2Space (full m d) := H.t2Space
  have : SigmaCompactSpace (full m d) := by
    rw [← isSigmaCompact_univ_iff,← H.surjective.range_eq]
    exact isSigmaCompact_range H.continuous
  exact measurable_regularEntry_comp (continuous_subtype_val.comp
    (M.negativeCoset E hm hm').continuous) hb y

end Frame.RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
