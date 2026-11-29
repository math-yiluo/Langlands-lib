import Langlands.Geometry.Analytic.GroundFieldExtensionGluedChartSystem
import Langlands.Geometry.Analytic.GroundFieldExtensionAtlas
import Langlands.Geometry.Analytic.FibreProductLocalAtlas

/-! # Scalar extension of the local atlas of a fibre product -/

noncomputable section

universe u u' v w

namespace Langlands.Analytic.FibreProduct.GroundFieldExtension

open Set Topology PresentedAffinoidAlgebra AffinoidAtlasPresentation AffinoidChartSystem
open PresentedAffinoidAlgebra.GroundFieldExtension (map map_comp spectrumProjection)

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, w} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

local notation "D" => FibreProduct.chartSystem f g
local notation "E" => AffinoidChartSystem.extendGroundField (D) L

/-- For arbitrary included pair ranges, extending the whole bounded range
restriction gives the correct map on the extended glued points. -/
theorem chart_mapRangeRestriction {p q : PairIndex f g}
    (h : range ((D).chart p) ⊆ range ((D).chart q))
    (t : BanachSpectrum ((E).algebra p)) :
    (E).chart q (BanachSpectrum.comap (map K L (rangeRestriction f g h)).toBoundedRingHom t) =
      (E).chart p t := by
  let y := spectrumProjection K L (algebra f g p) t
  obtain ⟨s, hs⟩ := h (mem_range_self y)
  obtain ⟨k, hkp, hkq, v, hvp, _⟩ := (D).chart_eq_iff.mp hs.symm
  have ht : t ∈ spectrumProjection K L (algebra f g p) ⁻¹' range ((D).pull hkp) := ⟨v, hvp⟩
  have ht' : t ∈ range ((E).pull hkp) :=
    Eq.mpr (congrArg (fun U => t ∈ U) ((D).represents_groundFieldMap L hkp).2.1) ht
  obtain ⟨r, hr⟩ := ht'
  refine (E).chart_eq_iff.mpr ⟨k, hkq, hkp, r, ?_, hr⟩
  have he := (map_comp (K := K) (L := L) (restriction f g k p hkp)
    (rangeRestriction f g h)).symm.trans
      (congrArg (map K L) (restriction_comp_rangeRestriction f g hkp hkq h))
  have he' := congrArg (fun ψ : BoundedAlgHom L ((E).algebra q) ((E).algebra k) =>
    BanachSpectrum.comap ψ.toBoundedRingHom r) he.symm
  exact he'.trans (congrArg (BanachSpectrum.comap (map K L (rangeRestriction f g h)).toBoundedRingHom) hr)

variable (hA : A.atlas.HasAllLocalDomains) (hB : B.atlas.HasAllLocalDomains) (hC : C.atlas.HasAllLocalDomains)

local notation "a" => localAtlas f g hA hB hC
local notation "S" => IndexedAffinoidAtlas.GroundFieldExtension.chartSystem K L (a)

private def goodPairChart (p : PairIndex f g) (hp : p ∈ goodPairs f g)
    (hne : (range ((D).chart p)).Nonempty) : LocalAtlasIndex f g :=
  ⟨range ((D).chart p), hne, p, hp, rfl⟩

private def pointInGoodPairChart (p : PairIndex f g) (hp : p ∈ goodPairs f g)
    (hne : (range ((D).chart p)).Nonempty) (t : BanachSpectrum ((E).algebra p)) :
    BanachSpectrum ((E).algebra (goodPairChart f g p hp hne).rep) :=
  BanachSpectrum.comap (map K L (rangeRestriction f g (goodPairChart f g p hp hne).range_rep.ge)).toBoundedRingHom t

private theorem chart_pointInGoodPairChart (p : PairIndex f g) (hp : p ∈ goodPairs f g)
    (hne : (range ((D).chart p)).Nonempty) (t : BanachSpectrum ((E).algebra p)) :
    (E).chart (goodPairChart f g p hp hne).rep (pointInGoodPairChart f g L p hp hne t) = (E).chart p t :=
  chart_mapRangeRestriction f g L (goodPairChart f g p hp hne).range_rep.ge t

private theorem continuous_pointInGoodPairChart (p : PairIndex f g) (hp : p ∈ goodPairs f g)
    (hne : (range ((D).chart p)).Nonempty) : Continuous (pointInGoodPairChart f g L p hp hne) :=
  (BanachSpectrum.comapContinuous
    (map K L (rangeRestriction f g (goodPairChart f g p hp hne).range_rep.ge)).toBoundedRingHom).continuous

private theorem chart_localPull (i j : LocalAtlasIndex f g) (h : (S).Sub i j)
    (t : BanachSpectrum ((S).algebra i)) :
    (E).chart j.rep ((S).pull h t) = (E).chart i.rep t :=
  chart_mapRangeRestriction f g L h t

private def localAtlasMap : (S).Space → (E).Space :=
  Quotient.lift (fun z => (E).chart z.1.rep z.2) (by
    rintro ⟨i, s⟩ ⟨j, t⟩ ⟨k, hki, hkj, r, hs, ht⟩
    have h₁ := congrArg ((E).chart i.rep) hs
    have h₂ := congrArg ((E).chart j.rep) ht
    exact (h₁.symm.trans (chart_localPull f g L hA hB hC k i hki r)).trans
      ((chart_localPull f g L hA hB hC k j hkj r).symm.trans h₂))

private theorem goodPairChart_sub {p q : PairIndex f g} (h : Sub f g p q)
    (hp : p ∈ goodPairs f g) (hne : (range ((D).chart p)).Nonempty)
    (j : LocalAtlasIndex f g) (hq : q = j.rep) : (S).Sub (goodPairChart f g p hp hne) j := by
  change range ((D).chart (goodPairChart f g p hp hne).rep) ⊆ range ((D).chart j.rep)
  rw [(goodPairChart f g p hp hne).range_rep, ← hq]
  rintro _ ⟨t, rfl⟩
  exact ⟨(D).pull h t, (D).chart_pull h t⟩

private theorem localAtlasMap_injective : Function.Injective (localAtlasMap f g L hA hB hC) := by
  intro x y h
  obtain ⟨i, s, rfl⟩ := (S).exists_chart x
  obtain ⟨j, t, rfl⟩ := (S).exists_chart y
  have h' : (E).chart i.rep s = (E).chart j.rep t := h
  obtain ⟨p, hp₁, hp₂, r, hr₁, hr₂⟩ := (E).chart_eq_iff.mp h'
  let hp := isDownwardClosed_goodPairs f g hp₁ i.good_rep
  let hne : (range ((D).chart p)).Nonempty := ⟨_, mem_range_self (spectrumProjection K L (algebra f g p) r)⟩
  let k := goodPairChart f g p hp hne
  let r' := pointInGoodPairChart f g L p hp hne r
  have hk₁ := goodPairChart_sub f g L hA hB hC hp₁ hp hne i rfl
  have hk₂ := goodPairChart_sub f g L hA hB hC hp₂ hp hne j rfl
  have hr' : (E).chart k.rep r' = (E).chart p r := chart_pointInGoodPairChart f g L p hp hne r
  refine (S).chart_eq_iff.mpr ⟨k, hk₁, hk₂, r', ?_, ?_⟩
  · apply (E).chart_injective i.rep
    exact (chart_localPull f g L hA hB hC k i hk₁ r').trans
      (hr'.trans (((E).chart_pull hp₁ r).symm.trans (congrArg ((E).chart i.rep) hr₁)))
  · apply (E).chart_injective j.rep
    exact (chart_localPull f g L hA hB hC k j hk₂ r').trans
      (hr'.trans (((E).chart_pull hp₂ r).symm.trans (congrArg ((E).chart j.rep) hr₂)))

include hA hB in
private theorem goodPair_neighborhood_extend (p : PairIndex f g) (t : BanachSpectrum ((E).algebra p)) :
    ∃ (q : PairIndex f g) (hqp : Sub f g q p), q ∈ goodPairs f g ∧ range ((E).pull hqp) ∈ 𝓝 t := by
  let π := spectrumProjection K L (algebra f g p)
  obtain ⟨q, hqp, hq, hn⟩ := exists_goodPair_neighborhood f g hA hB p (π t)
  exact ⟨q, hqp, hq, ((D).represents_groundFieldMap L hqp).2.1.symm ▸
    π.continuous.continuousAt.preimage_mem_nhds hn⟩

private theorem localAtlasMap_surjective : Function.Surjective (localAtlasMap f g L hA hB hC) := by
  intro y
  obtain ⟨p, t, rfl⟩ := (E).exists_chart y
  obtain ⟨q, hqp, hq, hn⟩ := goodPair_neighborhood_extend f g L hA hB p t
  obtain ⟨s, rfl⟩ := mem_of_mem_nhds hn
  let hne : (range ((D).chart q)).Nonempty := ⟨_, mem_range_self (spectrumProjection K L (algebra f g q) s)⟩
  refine ⟨(S).chart (goodPairChart f g q hq hne) (pointInGoodPairChart f g L q hq hne s), ?_⟩
  exact (chart_pointInGoodPairChart f g L q hq hne s).trans ((E).chart_pull hqp s).symm

/-- The scalar extension of the actual original local fibre-product atlas
has the same quotient as all the extended pair charts. -/
def localAtlasHomeomorph : (S).Space ≃ₜ (E).Space := by
  let e := Equiv.ofBijective (localAtlasMap f g L hA hB hC)
    ⟨localAtlasMap_injective f g L hA hB hC, localAtlasMap_surjective f g L hA hB hC⟩
  refine ⟨e, ?_, ?_⟩
  · apply Continuous.quotient_lift
    exact continuous_sigma fun i => (E).continuous_chart i.rep
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    apply continuous_sigma
    intro p
    change Continuous (fun t : BanachSpectrum ((E).algebra p) => e.symm ((E).chart p t))
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨q, hqp, hq, hn⟩ := goodPair_neighborhood_extend f g L hA hB p t
    obtain ⟨s, _⟩ := mem_of_mem_nhds hn
    let hne : (range ((D).chart q)).Nonempty := ⟨_, mem_range_self (spectrumProjection K L (algebra f g q) s)⟩
    let i := goodPairChart f g q hq hne
    let U := range ((E).pull hqp)
    let r : BanachSpectrum ((E).algebra q) ≃ₜ U :=
      ((E).continuous_pull hqp).isClosedEmbedding ((E).pull_injective hqp) |>.isEmbedding.toHomeomorph
    refine ContinuousOn.continuousAt (s := U) ?_ hn
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := ((S).continuous_chart i).comp ((continuous_pointInGoodPairChart f g L q hq hne).comp r.symm.continuous)
    refine hc.congr fun z => ?_
    apply e.injective
    refine (chart_pointInGoodPairChart f g L q hq hne (r.symm z)).trans ?_
    have hz : (E).pull hqp (r.symm z) = z.val := congrArg Subtype.val (r.apply_symm_apply z)
    exact ((E).chart_pull hqp (r.symm z)).symm.trans
      ((congrArg ((E).chart p) hz).trans (e.apply_symm_apply ((E).chart p z.val)).symm)

@[simp]
theorem localAtlasHomeomorph_chart (i : LocalAtlasIndex f g) (t : BanachSpectrum ((S).algebra i)) :
    localAtlasHomeomorph f g L hA hB hC ((S).chart i t) = (E).chart i.rep t := rfl

end Langlands.Analytic.FibreProduct.GroundFieldExtension
