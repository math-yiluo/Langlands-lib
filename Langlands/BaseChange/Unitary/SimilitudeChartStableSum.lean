import Langlands.BaseChange.Unitary.SimilitudeChartRefinement
import Langlands.BaseChange.Unitary.SimilitudeStableFunctionals

/-! # Stable sums under restriction to a multiplier chart -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory MeasureTheory.Measure Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.Shimura.KottwitzLocal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A] [TopologicalSpace P] [IsTopologicalGroup P]
  [MeasurableSpace P] [BorelSpace P] [T2Space P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [TopologicalSpace A] [IsTopologicalGroup A]
  {ν : P →* A} {C : Subgroup A} {K : Subgroup P} {τ : P →* P}

private theorem haar_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {μ η : Measure G} [μ.IsHaarMeasure] [η.IsHaarMeasure]
    {s : Set G} (hμ : μ s = 1) (hη : η s = 1) : μ = η := by
  have h := isMulLeftInvariant_eq_smul μ η
  have he := congrArg (fun m : Measure G => m s) h
  change (μ s) = (↑(haarScalarFactor μ η) : ENNReal) * η s at he
  rw [hμ,hη,mul_one] at he
  have he' : haarScalarFactor μ η = 1 := by exact_mod_cast he.symm
  rwa [he', one_smul] at h

omit [T2Space P] [SecondCountableTopology P] in
private theorem compare_quotients {J : Subgroup P} (hJ : IsClosed (J : Set P))
    {S T : Subgroup J} (hST : S = T) (hT : IsClosed (T : Set J))
    {m m' : Measure J} (hm : m = m') {a : Measure S} {b : Measure T}
    [a.IsMulRightInvariant] [b.IsMulRightInvariant] [b.IsHaarMeasure]
    (hab : a.map (fun x => x.val.val) = b.map (fun x => x.val.val))
    {q : Measure (LeftQuotient S)} {q' : Measure (LeftQuotient T)}
    (hc : IsCompatible S m a q) (hc' : IsCompatible T m' b q')
    (f : LeftQuotient S → ℂ) (g : LeftQuotient T → ℂ)
    (he : ∀ j : J, f (leftQuotientMap S j) = g (leftQuotientMap T j)) (hi : Integrable f q) :
    Integrable g q' ∧ (∫ z, f z ∂q) = ∫ z, g z ∂q' := by
  subst S m
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have e : a = b := (hJ.isClosedEmbedding_subtypeVal.measurableEmbedding.comp
    hT.isClosedEmbedding_subtypeVal.measurableEmbedding).map_injective hab
  subst a
  have hq := IsCompatible.unique hT hc hc'
  have hf : f = g := by
    funext z
    induction z using Quotient.inductionOn with
    | h j => exact he j
  subst q f
  exact ⟨hi,rfl⟩

local notation "J" => Subgroup.comap ν C

namespace ChartOrbitalDisintegration

variable {x : P} {μ : Measure P} {η : Measure (twistedCentralizer τ x)}
  (M : ChartOrbitalDisintegration ν C K τ x μ η)

/-- Centralizer measure in the ambient coordinates at the class determined by `g`. -/
def intersectionConjugate (g : P) : Measure P :=
  M.intersectionHaar.map (fun t => g⁻¹ * t.val.val * g)

omit [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] in
theorem fibreHaar_map (g : P) : (M.fibreHaar g).map (fun t => t.val.val) =
    M.intersectionConjugate g := by
  obtain ⟨e,he,hp⟩ := M.fibre_transport g
  rw [← hp.map_eq, Measure.map_map (show Measurable
    (fun t : chartFibreCentralizer J τ x g => t.val.val) from
      measurable_subtype_coe.comp measurable_subtype_coe) hp.measurable]
  exact congrArg (fun f => M.intersectionHaar.map f) (funext he)

variable {σ : C.comap ν →* C.comap ν} {Y : Set (C.comap ν)} {m : Measure (C.comap ν)} [m.IsHaarMeasure]

theorem fibre_integral (hJ : IsClosed (J : Set P)) (hσ : ∀ j : J, (σ j).val = τ j.val)
    (hc : Continuous σ) (hm : m (K.subgroupOf J).carrier = 1)
    (o : RegularOrbitalMeasures σ m Y) (g : P) (y : Y) (hy : twistedConj τ g x = y.val.val)
    (hn : (o.centralizer y).map (fun t => t.val.val) = M.intersectionConjugate g)
    (f : SchwartzBruhat J)
    (hi : Integrable (fun z => twistedOrbitFunction τ x (chartTestOnProduct J f)
      (chartFibreInclusion J τ x g z)) (M.fibreQuotient g)) :
    Integrable (twistedOrbitFunction σ y.val (f : J → ℂ)) (o.quotient y) ∧
      (∫ z, twistedOrbitFunction τ x (chartTestOnProduct J f)
        (chartFibreInclusion J τ x g z) ∂M.fibreQuotient g) =
        twistedOrbitalIntegral σ y.val (o.quotient y) f := by
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have := M.chartHaar_isHaar
  have := M.fibreHaar_right g
  have := o.haar y
  have := o.rightInvariant y
  have he : chartFibreCentralizer J τ x g = twistedCentralizer σ y.val := by
    apply SetLike.ext
    intro j
    change j.val⁻¹ * twistedConj τ g x * τ j.val = twistedConj τ g x ↔ j⁻¹ * y.val * σ j = y.val
    rw [hy, ← hσ]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine compare_quotients hJ he (isClosed_twistedCentralizer σ hc _)
    (haar_eq M.chartLevel_volume hm) ((M.fibreHaar_map g).trans hn.symm)
    (M.fibre_compatible g) (o.compatible y) _ _ ?_ hi
  intro j
  change chartTestOnProduct J f (twistedConj τ (g * j.val) x) = f (twistedConj σ j y.val)
  have e : twistedConj τ (g * j.val) x = (twistedConj σ j y.val).val := by
    rw [← twistedConj_mul, hy]
    change j.val⁻¹ * y.val.val * τ j.val = _
    rw [← hσ]
    rfl
  rw [e]
  rw [chartTestOnProduct, dite_eq_left (twistedConj σ j y.val).property]

end ChartOrbitalDisintegration

/-- Sum the disintegrations over the ambient classes. The normalization condition
is expressed entirely by pushforwards to the ambient group. -/
theorem ChartOrbitalFamily.stableLinear_eq_chart
    {μ : Measure P} [μ.IsHaarMeasure] {X : Set P} (r : ChartOrbitalFamily τ μ X)
    {σ : J →* J} {Y : Set J} (s : ConjugacyRepresentatives σ Y)
    {m : Measure J} [m.IsHaarMeasure] (o : RegularOrbitalMeasures σ m Y)
    (hJ : IsClosed (J : Set P)) (hσ : ∀ j : J, (σ j).val = τ j.val)
    (hc : Continuous σ) (ht : Continuous τ) (hm : m (K.subgroupOf J).carrier = 1)
    (hμ : μ K.carrier = 1) (hY : ∀ y : J, y ∈ Y ↔ y.val ∈ X)
    (hX : ∀ x ∈ X, ∀ g : P, twistedConj τ g x ∈ X)
    (hr : ∀ i, (r.reps.rep i).val ∈ J)
    (hd : ∀ x : J, x.val ∈ X → HasChartOrbitalDisintegration ν C K τ x)
    (hn : ∀ i (M : ChartOrbitalDisintegration ν C K τ (r.reps.rep i).val μ
        (r.measures.centralizer (r.reps.rep i))) g j,
      twistedConj τ g (r.reps.rep i).val = (s.rep j).val.val →
        (o.centralizer (s.rep j)).map (fun t => t.val.val) = M.intersectionConjugate g)
    {f : SchwartzBruhat J} {F : SchwartzBruhat P} (hf : IsChartSphericalExtension J K f F) :
    (∀ j, Integrable (twistedOrbitFunction σ (s.rep j).val (f : J → ℂ)) (o.quotient (s.rep j))) ∧
      r.stableLinear F = s.signedOrbitalIntegral o (fun _ => 1) f := by
  obtain ⟨R⟩ := ChartRefinement.nonempty r.reps s (fun y => (hY y.val).mp y.property)
  let a (j) := twistedOrbitalIntegral σ (s.rep j).val (o.quotient (s.rep j)) f
  have step (i : Fin r.reps.count) :
      (∀ k, let y := s.rep (R.fibre i k).val
            Integrable (twistedOrbitFunction σ y.val (f : J → ℂ)) (o.quotient y)) ∧
      twistedOrbitalIntegral τ (r.reps.rep i).val (r.measures.quotient (r.reps.rep i)) F =
        ∑ k, a (R.fibre i k).val := by
    let x := r.reps.rep i
    have := r.measures.haar x
    have := r.measures.rightInvariant x
    obtain ⟨M,hM⟩ := (hd ⟨x.val,hr i⟩ x.property).2 μ (r.measures.centralizer x)
      inferInstance hμ (r.measures.haar x)
    obtain ⟨_,_,_,_,hint,hsum⟩ := hM f F hf _ (R.isChartClassFamily hσ hY hX i)
    have he (k) := M.fibre_integral hJ hσ hc hm o _ _ (R.fibre_spec i k)
      (hn i M _ _ (R.fibre_spec i k)) f (hint k)
    have hq := IsCompatible.unique (isClosed_twistedCentralizer τ ht x.val)
      (r.measures.compatible x) M.ambient_compatible
    refine ⟨fun k => (he k).1, ?_⟩
    rw [hq]
    exact hsum.trans (Finset.sum_congr rfl fun k _ => (he k).2)
  constructor
  · intro j
    have hj := (step (R.index j)).1 ((R.fibre (R.index j)).symm ⟨j,rfl⟩)
    rw [Equiv.apply_symm_apply] at hj
    exact hj
  · rw [r.stableLinear_apply]
    simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul]
    exact (Finset.sum_congr rfl fun i _ => (step i).2).trans (R.sum_fibre a)

end Langlands.BaseChange.Unitary
