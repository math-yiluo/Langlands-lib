import Langlands.Endoscopy.Weighted.PairedReductionHaar
import Langlands.Endoscopy.Weighted.ReductionHaarProof
import Langlands.Ngo.Nonstandard.TorusHaarProof

/-! # The common scale for two compatible torus measures -/

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
open scoped CategoryTheory.MonObj ValuativeRel NNReal ENNReal Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u

private theorem inertia_rank {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hc : CompatibleTori ψ e d) :
    Module.finrank ℚ (torusInertiaFixed e) = Module.finrank ℚ (torusInertiaFixed d) := by
  have he : (torusInertiaFixed d).map ψ.pull.toLinearMap = torusInertiaFixed e := by
    ext x
    obtain ⟨y, rfl⟩ := ψ.pull.surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    simp only [torusInertiaFixed, Submodule.mem_iInf, LinearMap.mem_eqLocus,
      LinearMap.id_apply, show ∀ σ z,
        (latticeAction e σ).baseChange ℚ (ψ.pull z) = ψ.pull ((latticeAction d σ).baseChange ℚ z)
          from hc, ψ.pull.injective.eq_iff]
  exact (ψ.pull.ofSubmodules _ _ he).finrank_eq.symm

private theorem composite_on_points {F : Type u} [Field F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} {f : T ⟶ U} {g : U ⟶ T} {n : ℕ}
    (h : f ≫ g = n • 𝟙 T) (x : rationalPoints T.toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom g)
      (rationalPoints.map (CommGroupScheme.groupHom f) x) = x ^ n := by
  have he : rationalPoints.map (CommGroupScheme.groupHom (n • 𝟙 T)) x =
      rationalPoints.map (CommGroupScheme.groupHom (𝟙 T)) x ^ n := by
    simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range] using
      CharacterBlockKernelGeneration.rationalPoints_map_sum (Finset.range n) (fun _ => 𝟙 T) x
  trans rationalPoints.map (CommGroupScheme.groupHom (f ≫ g)) x
  · exact (comp_groupHom_comp x f g).symm
  rw [h, he]
  exact congrArg (fun y : rationalPoints T.toGrp => y ^ n) (Category.comp_id x)

private theorem maps_positive {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (f : T ⟶ U) : Set.MapsTo (rationalPoints.map (CommGroupScheme.groupHom f))
      (torusPositive T hT : Set (rationalPoints T.toGrp))
      (torusPositive U hU : Set (rationalPoints U.toGrp)) := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth U.toGrp.X.hom := hU.smooth
  let a := rationalPoints.map (CommGroupScheme.groupHom f)
  have ha : Continuous a := continuous_rationalPointMap F (CommGroupScheme.groupHom f).hom.hom
  intro x hx
  have ht : Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) := hx
  change Tendsto (fun n : ℕ => a x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)
  simpa only [Function.comp_def, map_pow, map_one] using (ha.tendsto 1).comp ht

private theorem scale_of_mass {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {P : Set G} (ho : IsOpen P) (hc : IsCompact P)
    (hne : P.Nonempty) (mu mu₀ : Measure G) (hm : mu.IsHaarMeasure) (hm₀ : mu₀.IsHaarMeasure)
    (a b : ℝ≥0) (hb : 0 < b) (ha : mu P = ↑a) (he : mu₀ P = ↑b) :
    mu = (a / b) • mu₀ := by
  let L : PositiveCompacts G := ⟨⟨P, hc⟩, by rw [ho.interior_eq]; exact hne⟩
  change mu L = ↑a at ha
  change mu₀ L = ↑b at he
  rw [haarMeasure_unique mu L, haarMeasure_unique mu₀ L, ha, he,
    ← smul_assoc, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul, div_mul_cancel₀ _ hb.ne']

/-- Matching is equality of the positive masses, so the reduction measures match
and any matching pair scales them by one common positive factor. -/
theorem pairedReductionHaar {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) :
    PairedReductionHaarStatement ψ e d hT hU := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  let : MeasurableSpace (rationalPoints U.toGrp) := borel (rationalPoints U.toGrp)
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth U.toGrp.X.hom := hU.smooth
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  let : BorelSpace (rationalPoints U.toGrp) := ⟨rfl⟩
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let : IsTopologicalGroup (rationalPoints U.toGrp) := rationalPoint_isTopologicalGroup F U.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : T2Space (rationalPoints U.toGrp) := rationalPoint_t2Space F U.toGrp
  let : LocallyCompactSpace (rationalPoints T.toGrp) := rationalPoint_locallyCompactSpace F T.toGrp
  let : LocallyCompactSpace (rationalPoints U.toGrp) := rationalPoint_locallyCompactSpace F U.toGrp
  let : SecondCountableTopology (rationalPoints T.toGrp) :=
    rationalPoint_secondCountableTopology F T.toGrp
  let : SecondCountableTopology (rationalPoints U.toGrp) :=
    rationalPoint_secondCountableTopology F U.toGrp
  intro hp hc
  have hr := inertia_rank ψ e d hc
  have hm : reductionMass e = reductionMass d := by unfold reductionMass; rw [hr]
  let p := ringChar 𝓀[F]
  obtain ⟨n, f, g, hn, hf, _, hfg, hgf⟩ := torusRealization ψ p e d hT hU hp hc
  let a := rationalPoints.map (CommGroupScheme.groupHom f)
  let b := rationalPoints.map (CommGroupScheme.groupHom g)
  obtain ⟨ho, hP, _⟩ := torusPositive_properties T hT
  obtain ⟨ho', hQ, _⟩ := torusPositive_properties U hU
  let P : OpenSubgroup (rationalPoints T.toGrp) := ⟨torusPositive T hT, ho⟩
  let Q : OpenSubgroup (rationalPoints U.toGrp) := ⟨torusPositive U hU, ho'⟩
  have hb : Set.BijOn a (P : Set (rationalPoints T.toGrp)) (Q : Set (rationalPoints U.toGrp)) := by
    refine ⟨maps_positive hT hU f, ?_, ?_⟩
    · intro x hx y hy he
      apply (proPPower P.toSubgroup p _ hP (hn.pow_right 2)).injOn hx hy
      exact (composite_on_points hfg x).symm.trans ((congrArg b he).trans (composite_on_points hfg y))
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := (proPPower Q.toSubgroup p _ hQ (hn.pow_right 2)).surjOn hy
      exact ⟨b z, maps_positive hU hT g hz, composite_on_points hgf z⟩
  refine ⟨hr, hm, ⟨n, f, hn, hf, hb⟩, ?_⟩
  have hPc : IsCompact (P : Set (rationalPoints T.toGrp)) :=
    isCompact_iff_compactSpace.mpr hP.compactSpace
  have hQc : IsCompact (Q : Set (rationalPoints U.toGrp)) :=
    isCompact_iff_compactSpace.mpr hQ.compactSpace
  have hi : IsCompactOpenIso a P :=
    ⟨continuous_rationalPointMap F (CommGroupScheme.groupHom f).hom.hom,
      hPc, hb.injOn, hb.image_eq.symm ▸ Q.isOpen⟩
  have compare (mu : pointMeasure T) (nu : pointMeasure U) : PairedHaar ψ e d mu nu ↔
      mu.IsHaarMeasure ∧ nu.IsHaarMeasure ∧ mu P = nu Q := by
    rw [(torusHaar ψ e d hT hU hp hc).2.2 n f hn hf mu nu]
    constructor
    · intro h
      exact ⟨h.1, h.2.1, (h.image_eq hi (Set.Subset.refl _)).trans (congrArg nu hb.image_eq)⟩
    · rintro ⟨hu, hv, he⟩
      exact ⟨hu, hv, P, hi, he.trans (congrArg nu hb.image_eq.symm)⟩
  refine ⟨compare, ?_⟩
  rintro mu₀ nu₀ ⟨hu₀, hu⟩ ⟨hv₀, hv⟩
  rw [← hm] at hv
  refine ⟨(compare _ _).mpr ⟨hu₀, hv₀, hu.trans hv.symm⟩, ?_⟩
  intro mu nu hmatch
  obtain ⟨hmu, hnu, he⟩ := (compare _ _).mp hmatch
  have hne : (P : Set (rationalPoints T.toGrp)).Nonempty := ⟨1, P.one_mem⟩
  have ha : 0 < (mu P).toNNReal :=
    ENNReal.toNNReal_pos (P.isOpen.measure_pos mu hne).ne' hPc.measure_ne_top
  have hpos := (reductionHaar e hT).1
  have he' := (ENNReal.coe_toNNReal hPc.measure_ne_top (a := mu P)).symm
  exact ⟨(mu P).toNNReal / reductionMass e, div_pos ha hpos,
    scale_of_mass P.isOpen hPc hne mu mu₀ hmu hu₀ _ _ hpos he' hu,
    scale_of_mass Q.isOpen hQc ⟨1, Q.one_mem⟩ nu nu₀ hnu hv₀ _ _ hpos (he.symm.trans he') hv⟩

end Langlands.Endoscopy.Weighted
