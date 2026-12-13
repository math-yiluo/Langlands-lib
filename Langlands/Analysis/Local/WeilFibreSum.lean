import Langlands.Analysis.Local.WeilFibreLevel

/-! # Finite sums over level orbits in the base -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

/-- The orbit on the base of a lift `g` under right multiplication by `K`. -/
def fibreLevelPiece {G D : Type*} [Group G] [CommGroup D] (q : G →* D) (T K : Subgroup G)
    (g : G) : Set (LeftQuotient (T.map q)) :=
  Set.range fun k : K => leftQuotientMap (T.map q) (q (g * k.val))

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (q : G →* D) (J T : Subgroup G) (R : G → Subgroup J)
  [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  [MeasurableSpace (LeftQuotient (T.map q))] [BorelSpace (LeftQuotient (T.map q))]
  [MeasurableSpace (LeftQuotient (J.subgroupOf T))] [BorelSpace (LeftQuotient (J.subgroupOf T))]
  [∀ g, MeasurableSpace (LeftQuotient (R g))] [∀ g, BorelSpace (LeftQuotient (R g))]
  (ι : ∀ g, LeftQuotient (R g) → LeftQuotient T)
  (μG : Measure G) (μD : Measure D) (μJ : Measure J) (μT : Measure T)
  (μY : Measure (T.map q)) (μS : Measure (J.subgroupOf T))
  (ν : Measure (LeftQuotient T)) (β : Measure (LeftQuotient (T.map q)))
  (ω : ∀ g, Measure (LeftQuotient (R g)))
  [μJ.IsMulRightInvariant] [μS.IsMulRightInvariant]
  [μT.IsMulRightInvariant] [μY.IsMulRightInvariant]
variable {q J T R ι μG μD μJ μT μY μS ν β ω}
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μD.IsHaarMeasure]
  [μJ.IsHaarMeasure] [μT.IsHaarMeasure] [μY.IsHaarMeasure] [μS.IsHaarMeasure]
  (M : IsWeilFibration q J T R ι μG μD μJ μT μY μS ν β ω)
  (l : LeftQuotient (T.map q) → G) (hl : ∀ b, leftQuotientMap _ (q (l b)) = b)

open ProbabilityTheory
open scoped ProbabilityTheory

include M

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace (LeftQuotient J)] [BorelSpace (LeftQuotient T)]
  [BorelSpace (LeftQuotient (J.subgroupOf T))] [∀ g, BorelSpace (LeftQuotient (R g))]
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μJ.IsHaarMeasure] [μT.IsHaarMeasure]
  [μS.IsHaarMeasure] in
/-- The scalar level orbit has unit mass if the level image and its
intersection with the stabilizer image both have unit mass. -/
theorem IsWeilFibration.measure_fibreLevelPiece (K : Subgroup G)
    (ho : IsOpen (K.map q : Set D)) (hD : μD (K.map q : Set D) = 1)
    (hY : μY ((K.map q).subgroupOf (T.map q) : Set (T.map q)) = 1) (g : G) :
    β (fibreLevelPiece q T K g) = 1 := by
  let L : OpenSubgroup D := ⟨K.map q, ho⟩
  have he : fibreLevelPiece q T K g =
      rightTranslate (T.map q) (q g) '' compactOpenQuotientOrbit (T.map q) L := by
    ext b
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨_, ⟨q k.val, ⟨_, k.property, rfl⟩, rfl⟩, ?_⟩
      change leftQuotientMap _ (q k.val * q g) = _
      rw [mul_comm, ← map_mul]
    · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      change leftQuotientMap _ (q (g * k)) = leftQuotientMap _ (q k * q g)
      rw [map_mul, mul_comm]
  have h := M.base.measure_openSubgroup_eq_mul M.closedY L
  change μD (K.map q : Set D) = μY ((K.map q).subgroupOf (T.map q) : Set (T.map q)) * _ at h
  rw [hD, hY, one_mul] at h
  let e := rightTranslate (T.map q) (q g)
  have hm : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  rw [he]
  exact (show β (e '' compactOpenQuotientOrbit (T.map q) L) =
      β (compactOpenQuotientOrbit (T.map q) L) from by
    calc
      _ = β.map e (e '' compactOpenQuotientOrbit (T.map q) L) := by
        rw [(M.base.right_invariant (q g)).map_eq]
      _ = _ := by rw [hm.map_apply, Set.preimage_image_eq _ e.injective]).trans h.symm

/-- An absolutely integrable invariant test is integrable on each fibre
whose level orbit has mass one. -/
theorem IsWeilFibration.integrable_fibre (K : OpenSubgroup G)
    (hK : μJ (K.toSubgroup.subgroupOf J : Set J) = 1)
    {f : LeftQuotient T → ℂ} (hf : Measurable f) (hi : Integrable f ν)
    (hinv : ∀ k ∈ K, ∀ x, f (rightTranslate T k x) = f x)
    (g : G) (hm : MeasurableSet (fibreLevelPiece q T K.toSubgroup g))
    (hv : β (fibreLevelPiece q T K.toSubgroup g) = 1) :
    Integrable (fun z => f (ι g z)) (ω g) := by
  refine ⟨(hf.comp (M.continuous_inclusion g).measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  obtain ⟨a, -, he, hi'⟩ := M.exists_lintegral (fun x => ‖f x‖ₑ) hf.enorm
  let b := ∫⁻ z, ‖f (ι g z)‖ₑ ∂ω g
  have hbound : (fibreLevelPiece q T K.toSubgroup g).indicator (fun _ => b) ≤ a := by
    apply Set.indicator_le
    · rintro _ ⟨k, rfl⟩
      rw [he, ← M.lintegral_mul_level K hK g (show k.val ∈ K from k.property) hf.enorm]
      simp only [hinv _ k.property, b, le_refl]
  have hle := lintegral_mono (μ := β) hbound
  rw [lintegral_indicator_const hm, hv, mul_one, ← hi'] at hle
  exact hle.trans_lt hi.hasFiniteIntegral

include l hl

/-- A level-invariant integrable test supported above finitely many disjoint
orbits of unit mass integrates to a sum of the representative fibre integrals. -/
theorem IsWeilFibration.integral_eq_sum (K : OpenSubgroup G)
    (hK : μJ (K.toSubgroup.subgroupOf J : Set J) = 1)
    {f : LeftQuotient T → ℂ} (hf : Measurable f) (hi : Integrable f ν)
    (hinv : ∀ k ∈ K, ∀ x, f (rightTranslate T k x) = f x)
    {m : ℕ} (r : Fin m → G) (hm : ∀ i, MeasurableSet (fibreLevelPiece q T K.toSubgroup (r i)))
    (hv : ∀ i, β (fibreLevelPiece q T K.toSubgroup (r i)) = 1)
    (hd : Pairwise fun i j => Disjoint (fibreLevelPiece q T K.toSubgroup (r i))
      (fibreLevelPiece q T K.toSubgroup (r j)))
    (hs : ∀ g, f (leftQuotientMap T g) ≠ 0 →
      leftQuotientMap (T.map q) (q g) ∈ ⋃ i, fibreLevelPiece q T K.toSubgroup (r i)) :
    (∫ x, f x ∂ν) = ∑ i, ∫ z, f (ι (r i) z) ∂ω (r i) := by
  let A := fun i => fibreLevelPiece q T K.toSubgroup (r i)
  let a := fun b => ∫ z, f (ι (l b) z) ∂ω (l b)
  have ha (b) : a b = ∫ x, f x ∂M.kernel l hl b :=
    (integral_map (M.continuous_inclusion (l b)).measurable.aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable).symm
  have hz (b) (hb : b ∉ ⋃ i, A i) : a b = 0 := by
    have he (z) : f (ι (l b) z) = 0 := by
      obtain ⟨j, rfl⟩ := (leftQuotient_isOpenQuotientMap (R (l b))).surjective z
      rw [M.inclusion]
      by_contra hn
      have hj : q j.val = 1 := (show j.val ∈ q.ker from M.ker ▸ j.property)
      have h := hs _ hn
      rw [map_mul, hj, mul_one, hl] at h
      exact hb h
    simp only [a, he, integral_zero]
  obtain ⟨hai, he⟩ := M.integral_formula l hl hf hi
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_iUnion_fintype hm hd (fun _ => hai.integrableOn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let c := ∫ z, f (ι (r i) z) ∂ω (r i)
  have hc : Set.EqOn a (fun _ => c) (A i) := by
    rintro _ ⟨k, rfl⟩
    rw [ha]
    have hp := M.kernel_mul_level l hl K hK (r i) (show k.val ∈ K from k.property)
    rw [← hp.integral_comp (rightTranslate T k.val).toMeasurableEquiv.measurableEmbedding f,
      M.kernel_mk]
    simp_rw [hinv _ (show k.val ∈ K from k.property)]
    exact integral_map (M.continuous_inclusion (r i)).measurable.aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable
  rw [setIntegral_congr_fun (hm i) hc, setIntegral_const, measureReal_def, hv i,
    ENNReal.toReal_one, one_smul]

end Langlands.QuotientIntegration
