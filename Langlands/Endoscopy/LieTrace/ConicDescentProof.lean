import Langlands.Endoscopy.LieTrace.ConicDescentSlice

/-! # Descent at a nonzero centre and off the rational triple cone -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Filter MeasureTheory Set HarmonicAnalysis HarmonicAnalysis.Distribution
open HarmonicAnalysis.UnitConjugation ConicGerm LieAlgebra Langlands.Algebra Module
open scoped _root_.Topology

namespace ConicDescent
variable {F : Type} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] {Y : Type} [WithNorm Y] [WithScalars F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} {D : Distribution Y}

omit [CharZero F] [IsUltrametricDist Y] [IsUltrametricDist F] in
private lemma reverse_action (μ : Measure Y) [μ.IsAddHaarMeasure] (g : Y ≃ₗ⁅F⁆ Y)
    {c : ℂ} (hg : ScalesOn D univ g c)
    (x : Y) (h : DensityAt μ D (g x)) : DensityAt μ D x := by
  have := secondCountableTopology_of_finiteDimensional F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  let A := g.toLinearEquiv.toContinuousLinearEquiv
  let e := A.toHomeomorph
  have he : pushforward e D = c • D := by
    ext f
    exact hg f _ (subset_univ _) (subset_univ _) (fun _ => rfl)
  have ht := transport e.symm (scale c h)
  rw [← he,pushforward_symm_apply,show e.symm (g x) = x from e.symm_apply_apply x] at ht
  change DensityAt (μ.map A.symm) D x at ht
  exact changeHaar μ ht

omit [CharZero F] [IsUltrametricDist Y] [IsUltrametricDist F] in
private lemma contract (μ : Measure Y) [μ.IsAddHaarMeasure]
    (hD : InnerActions F (ScalesOn D univ)) {s : Y} (hd : DensityAt μ D s)
    (n : adjointCentralizer (K := F) s) (hn : n ∈ tripleCone (adjointCentralizer (K := F) s)) :
    DensityAt μ D (s + (n : Y)) := by
  rcases hn with rfl | ⟨h,w,ht⟩
  · simpa using hd
  obtain ⟨U,ho,hs,d,hi,he⟩ := hd
  have hlim : Tendsto (fun a : F => s + a ^ 2 • (n : Y)) (𝓝[≠] 0) (𝓝 s) := by
    have hc : Continuous (fun a : F => s + a ^ 2 • (n : Y)) := by fun_prop
    exact (show Tendsto _ (𝓝 (0 : F)) (𝓝 s) from by
      simpa using hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨a,ha,hmem⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually (ho.eventually_mem hs))).exists
  let t := Units.mk0 a (show a ≠ 0 from ha)
  obtain ⟨g,hg,c,_,hg'⟩ := hD.2 h n w (lift_triple ht) t
  apply reverse_action μ g hg'
  have hgs : g s = s := by
    have h0 : ⁅(h : Y),s⁆ = 0 := by rw [← lie_skew,show ⁅s,(h : Y)⁆ = 0 from h.2,neg_zero]
    simpa using hg s 0 (by simp [h0])
  have hgn : g n = a^2 • (n : Y) := by
    simpa [t] using hg n 2 (by simpa using (lift_triple ht).lie_h_e_smul F)
  rw [map_add,hgs,hgn]
  exact ⟨U,ho,hmem,d,hi,he⟩

set_option maxHeartbeats 800000 in
private theorem normedDescent (ψ : UnitaryAdditiveCharacter F) (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (hr : HasCentralRadical F Y) (hi : β.lieInvariant Y)
    (hsmall : ∀ (L : Type) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
      [TopologicalSpace L] [IsModuleTopology F L] [IsTopologicalAddGroup L]
      [MeasurableSpace L] [BorelSpace L], finrank F L < finrank F Y → Criterion ψ L)
    (D : Distribution Y) (hD : InnerActions F (ScalesOn D univ))
    (hf : ∀ f : SchwartzBruhat Y, (∀ x ∈ tripleCone Y, f x = 0) →
      D (pairingFourierSB ψ hs hn dY f) = 0) :
    (center F Y ≠ ⊥ → DensityAt dY.measure D 0) ∧
      (center F Y = ⊥ → ∀ x ∉ tripleCone Y, DensityAt dY.measure D x) := by
  have hrad := hr.radical_eq_center
  have := isKilling_centerQuotient hrad
  constructor
  · intro hz
    let H : LieSubalgebra F Y := derivedSeries F Y 1
    let P := (center F Y).toSubmodule
    have : IsKilling F H := isKilling_derived_of_radical_eq_center hrad
    have hrH : HasCentralRadical F H :=
      hasCentralRadical_of_radical_le F H (by rw [radical_eq_bot]; exact bot_le)
    have hcomp : IsCompl P H.toSubmodule := isCompl_center_derived_of_radical_eq_center hrad
    have hlt : finrank F H < finrank F Y := by
      have he := Submodule.finrank_add_eq_of_isCompl hcomp
      have hp : 0 < finrank F P := by
        apply Nat.pos_of_ne_zero
        intro h
        exact hz (LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp h))
      change finrank F H.toSubmodule < _
      omega
    refine density ψ hs hn dY hi hD hf hsmall (H := H) hcomp (center_orth hi)
      (fun _ => lie_zero _) hrH hlt (cone_killing (F := F)) (.inl ?_)
    intro p
    apply translation ψ hs hn dY hf
    intro x hx
    exact center_orth hi p ⟨x,((ConicHowe.mem_tripleCone_iff F x).mp hx).1⟩
  · intro hz x hx
    let s := adjointJordanSemisimpleWithCenter (K := F) x
    have hss : (ad F Y s).IsSemisimple := isSemisimple_ad_adjointJordanSemisimpleWithCenter x
    let H := adjointCentralizer (K := F) s
    have hrH : HasCentralRadical F H := hasCentralRadical_adjointCentralizer hss
    have hlt : finrank F H < finrank F Y := finrank_adjointCentralizer_lt (jordan_nonzero hz x hx)
    have hden : DensityAt dY.measure D s := by
      refine density ψ hs hn dY hi hD hf hsmall (H := H) (isCompl_adjointCentralizer_range hss).symm
        ?_ ?_ hrH hlt (cone_centralizer hss) (.inr ?_)
      · rintro ⟨_,y,rfl⟩ z
        change β z ⁅s,y⁆ = 0
        rw [hs.eq,hi,show ⁅s,(z : Y)⁆ = 0 from z.2,map_zero,neg_zero]
      · intro y
        rw [← lie_skew,show ⁅s,(y : Y)⁆ = 0 from y.2,neg_zero]
      · let a := ad F Y s
        obtain ⟨j,hj⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
        refine ⟨(-j).toContinuousLinearMap,fun p => ?_⟩
        change ⁅-j p,s⁆ = (p : Y)
        rw [neg_lie,lie_skew]
        exact congrArg Subtype.val (LinearMap.congr_fun hj p)
    obtain ⟨n,he,hd,hn⟩ := exists_adjointJordanDerivedCentralizerRemainder (K := F) x
    have hcone : n ∈ tripleCone H := (ConicHowe.mem_tripleCone_iff F n).mpr ⟨hd,hn⟩
    exact he ▸ contract dY.measure hD hden n hcone

end ConicDescent
open ConicDescent

set_option maxHeartbeats 800000 in
theorem conicDescent : ConicDescentStatement := by
  intro F _ _ _ _ _ ψ Y _ _ _ _ _ _ _ _ β hs hn dY hr hi hsmall D hD hf
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have := IsModuleTopology.toContinuousSMul F Y
  let d := (Module.finBasis F Y).equivFun
  let e : Y ≃ₜ (Fin (finrank F Y) → F) :=
    { d.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearMap }
  let n := NormedAddCommGroup.induced Y _ d d.injective
  let m := n.toMetricSpace.replaceTopology e.isEmbedding.eq_induced
  let nY : NormedAddCommGroup Y := { n with toMetricSpace := m, dist_eq := n.dist_eq }
  let nF : NormedSpace F Y := ⟨fun c x => by
    change ‖d (c • x)‖ ≤ ‖c‖ * ‖d x‖
    rw [map_smul,norm_smul]⟩
  let : IsUltrametricDist Y := ⟨fun x y z => by
    change ‖d x - d z‖ ≤ max ‖d x - d y‖ ‖d y - d z‖
    simpa only [dist_eq_norm] using dist_triangle_max (d x) (d y) (d z)⟩
  let : WithNorm Y := { (inferInstance : LieRing Y), nY with }
  let : WithScalars F Y := { (inferInstance : LieAlgebra F Y), nF with }
  exact normedDescent ψ hs hn dY hr hi hsmall D hD hf

end Langlands.Endoscopy.LieTrace
