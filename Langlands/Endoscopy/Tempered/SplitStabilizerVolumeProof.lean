import Langlands.Endoscopy.Tempered.SplitStabilizerVolumeStatement
import Langlands.Endoscopy.Tempered.SplitOrbitScalingProof
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Stabilizer measure from the regular centralizer exponential -/

noncomputable section
open scoped Topology NNReal ENNReal
namespace Langlands.Endoscopy.SplitBC
open Filter MeasureTheory MeasureTheory.Measure HarmonicAnalysis Tempered MulAction _root_.Topology

namespace StabilizerVolume

variable {F V H : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

/-- The additive Haar volume of a homothetic copy of a normalized lattice. -/
theorem scaled [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (L : AddSubgroup V) (ho : IsOpen (L : Set V)) (hμ : μ (L : Set V) = 1) (t : Fˣ) :
    (μ.real (scaledSubgroup L t : Set V) : ℂ) = dilationRadius t ^ Module.finrank F V := by
  let _ := IsModuleTopology.isTopologicalAddGroup F V
  let S : V ≃ₗ[F] V := LinearEquiv.smulOfUnit t⁻¹
  have hd : LinearEquiv.det S = t⁻¹ ^ Module.finrank F V := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    change LinearMap.det ((↑t⁻¹ : F) • (LinearMap.id : V →ₗ[F] V)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Units.val_pow_eq_pow_val]
  have hm : Measurable S := (IsModuleTopology.continuous_of_linearMap S.toLinearMap).measurable
  have h : μ (scaledSubgroup L t : Set V) = μ.map S (L : Set V) := by
    rw [Measure.map_apply hm ho.measurableSet]
    rfl
  rw [map_linearEquiv_addHaar, hd, map_pow, map_inv, inv_pow, inv_inv,
    Measure.smul_apply, hμ] at h
  simp [measureReal_def, h, dilationRadius, ENNReal.smul_def]

omit [LocallyCompactSpace H] in
private theorem normalization (E : Multiplicative V →* H) (he : IsOpenEmbedding E)
    (hcomm : ∀ g h : H, g * h = h * g) (L : AddSubgroup V) (ho : IsOpen (L : Set V))
    (hc : IsCompact (L : Set V)) :
    ∃ (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant), ∀ t : Fˣ,
      (dh.real ((fun x => E (.ofAdd x)) '' (scaledSubgroup L t : Set V)) : ℂ) =
        dilationRadius t ^ Module.finrank F V := by
  let _ : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  let _ : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F _
  let _ : SecondCountableTopology V := secondCountableTopology_of_finiteDimensional F _
  let _ : MeasurableSpace V := _root_.borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative V) := ‹MeasurableSpace V›
  let _ : BorelSpace (Multiplicative V) := ⟨rfl⟩
  let u : V → H := fun x => E (.ofAdd x)
  have hu : IsOpenEmbedding u := he
  let K : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨u '' (L : Set V), hc.image hu.continuous⟩,
      ⟨u 0, mem_interior_iff_mem_nhds.mpr ((hu.isOpenMap _ ho).mem_nhds ⟨0, L.zero_mem, rfl⟩)⟩⟩
  let dh := haarMeasure K
  have hi : dh.IsMulRightInvariant := by
    constructor
    intro g
    rw [show (· * g) = (g * ·) from funext fun h => hcomm h g]
    exact map_mul_left_eq_self dh g
  let μ : Measure V := dh.comap u
  have hh := IsHaarMeasure.comap (mH := inferInstance) dh he
  have : μ.IsAddHaarMeasure := {
    toIsFiniteMeasureOnCompacts := hh.toIsFiniteMeasureOnCompacts
    toIsOpenPosMeasure := hh.toIsOpenPosMeasure
    map_add_left_eq_self := fun v => hh.toIsMulLeftInvariant.map_mul_left_eq_self (.ofAdd v) }
  have hμ : μ (L : Set V) = 1 := by
    rw [show μ = dh.comap u from rfl, hu.measurableEmbedding.comap_apply]
    exact haarMeasure_self (K₀ := K)
  refine ⟨dh, inferInstance, hi, fun t => ?_⟩
  have h := scaled μ L ho hμ t
  rw [measureReal_def, show μ = dh.comap u from rfl, hu.measurableEmbedding.comap_apply] at h
  exact h

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V]
  [IsModuleTopology F V] in
private theorem intersection {G Y : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup Y] [TopologicalSpace Y] [Module F Y] [ContinuousSMul F Y]
    (S : Subgroup G) (u : V → S) (hu : IsOpenEmbedding u) (hu₀ : u 0 = 1)
    (j : V →ₗ[F] Y) (hj : Continuous j) (e : OpenPartialHomeomorph Y G)
    (he : 0 ∈ e.source) (h₀ : e 0 = 1) (heq : ∀ v, j v ∈ e.source → (u v : G) = e (j v))
    (L : AddSubgroup Y) (hc : IsCompact (L : Set Y))
    (t : ℕ → Fˣ) (ht : Tendsto (fun k => (t k : F)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, {h : S | (h : G) ∈ e '' (scaledSubgroup L (t k) : Set Y)} =
      u '' (scaledSubgroup (L.comap j.toAddMonoidHom) (t k) : Set V) := by
  have ho := hu.isOpenMap _ (e.open_source.preimage hj)
  obtain ⟨W, hw, hW⟩ := IsInducing.subtypeVal.isOpen_iff.mp ho
  have h1 : e 0 ∈ W := by
    rw [h₀]
    change (1 : S) ∈ Subtype.val ⁻¹' W
    apply (Set.ext_iff.mp hW 1).mpr
    exact ⟨0, by simpa using he, hu₀⟩
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source hw
  have hmul : IsOpen ((fun p : F × Y => p.1 • p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.smul continuous_snd)
  have hs : ({0} : Set F) ×ˢ (L : Set Y) ⊆ (fun p : F × Y => p.1 • p.2) ⁻¹' U := by
    rintro ⟨a,y⟩ ⟨ha,-⟩
    change a = 0 at ha
    change a • y ∈ U
    rw [ha, zero_smul]
    exact ⟨he,h1⟩
  obtain ⟨A,B,ha,_,ha₀,hb,hab⟩ := generalized_tube_lemma isCompact_singleton hc hmul hs
  filter_upwards [ht.eventually (ha.mem_nhds (ha₀ (Set.mem_singleton 0)))] with k hk
  have hsmall (m : Y) (hm : m ∈ scaledSubgroup L (t k)) : m ∈ U := by
    have h : (t k : F) • ((t k)⁻¹ • m) ∈ U :=
      hab (a := ((t k : F), (t k)⁻¹ • m)) ⟨hk,hb hm⟩
    rwa [← Units.smul_def, smul_inv_smul] at h
  have hmem (v : V) : v ∈ scaledSubgroup (L.comap j.toAddMonoidHom) (t k) ↔
      j v ∈ scaledSubgroup L (t k) := by
    change j ((t k)⁻¹ • v) ∈ L ↔ (t k)⁻¹ • (j v) ∈ L
    rw [Units.smul_def, Units.smul_def, map_smul]
  ext h
  constructor
  · rintro ⟨m,hm,hme⟩
    have hw' : h ∈ Subtype.val ⁻¹' W := by
      change (h : G) ∈ W
      rw [← hme]
      exact (hsmall m hm).2
    obtain ⟨v,hv,rfl⟩ := (Set.ext_iff.mp hW h).mp hw'
    have hv' := e.injOn hv (hsmall m hm).1 ((heq v hv).symm.trans hme.symm)
    exact ⟨v, (hmem v).mpr (hv'.symm ▸ hm), rfl⟩
  · rintro ⟨v,hv,rfl⟩
    have hm := (hmem v).mp hv
    exact ⟨j v, hm, (heq v (hsmall _ hm).1).symm⟩

private theorem matrix_exp {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] [Algebra ℚ A] {X : A} {r : ℕ} (hx : X ^ r = 0) :
    IsNilpotent.exp X = NormedSpace.exp X := by
  rw [IsNilpotent.exp_eq_sum hx, NormedSpace.exp_eq_tsum_rat]
  symm
  apply tsum_eq_sum
  intro i hi
  rw [pow_eq_zero_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)) hx, smul_zero]

end StabilizerVolume

open StabilizerVolume OrbitScaling in
/-- Normalize the stabilizer measure on the exponential of the restricted lattice. -/
theorem splitStabilizerVolume : SplitStabilizerVolumeStatement := by
  intro F _ _ _ _ _ b n c hc G Y hy H
  have hH : H = pointCentralizer (∑ i : Fin n, c i • negativeSimple b F i) := by
    rw [← hy]
    exact stab_eq Y
  rw [hH]
  intro _ _ e L he h₀ hrep hlo hlc
  let Z := ∑ i : Fin n, c i • negativeSimple b F i
  let S := pointCentralizer Z
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : IsModuleTopology F (lieCentralizer Z) := isModuleTopology_submodule _
  let _ : LocallyCompactSpace (points b n F) := locallyCompact_points b n F
  have hs : IsClosed (S : Set (points b n F)) := by
    have h : Continuous (fun g : points b n F => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    exact isClosed_eq (h.mul continuous_const) (continuous_const.mul h)
  let _ : LocallyCompactSpace S := hs.locallyCompactSpace
  have hcomm (g h : S) : g * h = h * g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact (Principal.commute (Principal.opposite_shift (b := b) c hc) g.property h.property).eq
  obtain ⟨hn,hd,E,hE,hi,hr⟩ := splitCentralizerExp F b n c hc
  have hEo := exp_open hn hd E hE hi hr
  have hle : lieCentralizer Z ≤ lieSpace b n F := fun _ h => h.1
  let j := Submodule.inclusion hle
  have hj : IsClosedEmbedding j := by
    let _ := LocalGalois.localNormedField F
    let _ := LocalGalois.localNormedField_complete F
    exact LinearMap.isClosedEmbedding_of_injective (Submodule.ker_inclusion _ _ hle)
  let L' := L.comap j.toAddMonoidHom
  have hLo : IsOpen (L' : Set (lieCentralizer Z)) := hlo.preimage hj.continuous
  have hLc : IsCompact (L' : Set (lieCentralizer Z)) := hj.isCompact_preimage hlc
  obtain ⟨dh,hh,hri,hvol⟩ := normalization (F := F) E hEo hcomm L' hLo hLc
  let u : lieCentralizer Z → S := fun X => E (.ofAdd X)
  have heq (X : lieCentralizer Z) (hX : j X ∈ e.source) : (u X : G) = e (j X) := by
    apply Subtype.ext
    apply Units.ext
    exact (hE (.ofAdd X)).trans ((matrix_exp (hn X)).trans (hrep _ hX).symm)
  have hdim : Module.finrank F (lieCentralizer Z) = n := (splitCentralizer F b n c hc).2.2.2.2
  refine ⟨dh, hh, hri, fun t ht => ?_⟩
  have h := intersection S u hEo (map_one E) j hj.continuous e he h₀ heq L hlc t ht
  filter_upwards [h] with k hk
  rw [hk]
  exact (hvol (t k)).trans (congrArg (fun r : ℕ => dilationRadius (t k) ^ r) hdim)

end Langlands.Endoscopy.SplitBC
