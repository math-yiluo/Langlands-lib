import Langlands.Endoscopy.LieTrace.ConicDescentActions

/-! # Local coordinates for descent through an orthogonal splitting -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicDescent
open Filter MeasureTheory Metric Set HarmonicAnalysis HarmonicAnalysis.Distribution
open HarmonicAnalysis.UnitConjugation ConicGerm LieAlgebra NormedSpace
open Hecke.TestFunction (pullback)
open scoped _root_.Topology NNReal ENNReal

section Haar
variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]

lemma changeHaar {μ : Measure X} [μ.IsAddHaarMeasure] (ν : Measure X) [ν.IsAddHaarMeasure]
    {D : Distribution X} {x : X} (h : DensityAt μ D x) : DensityAt ν D x := by
  obtain ⟨U,ho,hx,d,hd,he⟩ := h
  let c := μ.addHaarScalarFactor ν
  have hm : μ = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have hd' : Integrable d ν := by
    rw [show ν = ν.addHaarScalarFactor μ • μ from Measure.isAddLeftInvariant_eq_smul _ _]
    exact hd.smul_measure ENNReal.coe_ne_top
  refine ⟨U,ho,hx,fun x => (c : ℂ) * d x,hd'.const_mul _,fun f hf => ?_⟩
  rw [he f hf,hm,integral_smul_nnreal_measure,NNReal.smul_def, Complex.real_smul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
end Haar

variable {F : Type} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] {Y : Type} [WithNorm Y] [WithScalars F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] {P : Submodule F Y} {H : LieSubalgebra F Y}
    {S : (P × H) ≃L[F] Y} {s : Y} {D : Distribution Y}

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] [FiniteDimensional F Y] in
private lemma conjugate (S : (P × H) ≃L[F] Y) (s : Y) (g : Y ≃ₜ Y)
    (hg : pushforward g D = D) (hn : ∀ y z, ‖S.symm (g y - g z)‖ = ‖S.symm (y - z)‖) :
    let E := coord S s
    let G := (E.trans g).trans E.symm
    Isometry G ∧ pushforward G (pushforward E.symm D) = pushforward E.symm D := by
  intro E G
  constructor
  · apply Isometry.of_dist_eq
    intro a b
    have he (y z) : E.symm y - E.symm z = S.symm (y-z) := by
      change S.symm (-s+y) - S.symm (-s+z) = _
      rw [← map_sub,add_sub_add_left_eq_sub]
    rw [dist_eq_norm]
    change ‖E.symm (g (E a)) - E.symm (g (E b))‖ = _
    rw [he,hn,← he,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,dist_eq_norm]
  · unfold G
    rw [pushforward_trans,pushforward_trans,pushforward_apply_symm,hg]

lemma motion (hS : ∀ z, S z = (z.1 : Y) + (z.2 : Y)) (hD : InnerActions F (ScalesOn D univ))
    (hm : (∀ p : P, pushforward (Homeomorph.addLeft (p : Y)) D = D) ∨
      ∃ j : P →L[F] Y, ∀ p, ⁅j p,s⁆ = (p : Y)) :
    ∃ q : P × H → P × H, HasStrictFDerivAt q (ContinuousLinearMap.id F (P × H)) 0 ∧
      (∀ y, q (0,y) = (0,y)) ∧
      ∀ᶠ p in 𝓝 (0 : P), ∃ g : (P × H) ≃ₜ (P × H), Isometry g ∧
        pushforward g (pushforward (coord S s).symm D) = pushforward (coord S s).symm D ∧
        ∀ y : H, q (p,y) = g (0,y) := by
  rcases hm with h | ⟨j,hj⟩
  · refine ⟨id,hasStrictFDerivAt_id 0,fun _ => rfl,?_⟩
    filter_upwards with p
    have e := conjugate S s _ (h p) (fun y z => by simp)
    refine ⟨_,e.1,e.2,fun y => ?_⟩
    change (p,y) = (coord S s).symm ((p : Y) + coord S s (0,y))
    apply (coord S s).injective
    rw [Homeomorph.apply_symm_apply]
    change s + S (p,y) = (p : Y) + (s + S (0,y))
    simp only [hS,Submodule.coe_zero,zero_add]
    abel
  have := FiniteDimensional.complete F Y
  let J := ((op F Y).comp j).comp (ContinuousLinearMap.fst F P H)
  let L : (P × H) →L[F] Y := H.toSubmodule.subtypeL.comp (ContinuousLinearMap.snd F P H)
  let f := fun z : P × H => exp (J z) (s + L z)
  have hd : HasStrictFDerivAt f S.toContinuousLinearMap 0 := by
    have hL : HasStrictFDerivAt (fun z => s + L z) L 0 :=
      (hasStrictFDerivAt_const_add_iff s).mpr L.hasStrictFDerivAt
    refine ((LieKernel.WeylExpChart.hasStrictFDerivAt_exp_comp J).clm_apply hL).congr_fderiv ?_
    rw [map_zero,exp_zero,map_zero,add_zero]
    apply ContinuousLinearMap.ext
    intro z
    change (z.2 : Y) + ⁅j z.1,s⁆ = S z
    rw [hj,hS,add_comm]
  let q := fun z => (coord S s).symm (f z)
  refine ⟨q,?_,?_,?_⟩
  · have h := (hasStrictFDerivAt_const_add_iff (-s)).mpr hd
    refine ((S.symm.toContinuousLinearMap.hasStrictFDerivAt).comp 0 h).congr_fderiv ?_
    ext z <;> simp
  · intro y
    apply (coord S s).injective
    unfold q
    rw [Homeomorph.apply_symm_apply]
    change exp (op F Y (j 0)) (s + (y : Y)) = s + S (0,y)
    simp [hS]
  · have ht := j.continuous.tendsto (0 : P)
    rw [map_zero] at ht
    filter_upwards [ht.eventually hD.1,ht.eventually (exp_eventually (F := F)),
      ht.eventually (exp_norm S)] with p hp he hn
    obtain ⟨g,hg,hd⟩ := hp
    let a := g.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
    have ha : pushforward a D = D := by
      ext b
      rw [pushforward_apply]
      simpa using hd b (pullback a b) (subset_univ _) (subset_univ _) (fun _ => rfl)
    have e := conjugate S s a ha (fun y z => by
      change ‖S.symm (g y - g z)‖ = _
      rw [← map_sub,he g hg]
      simpa using hn (S.symm (y-z)))
    refine ⟨_,e.1,e.2,fun y => ?_⟩
    change (coord S s).symm (exp (op F Y (j p)) (s + (y : Y))) =
      (coord S s).symm (g (s + S (0,y)))
    rw [he g hg,hS]
    simp

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y] [HasCentralRadical F Y]
    {β : LinearMap.BilinForm F Y}

set_option maxHeartbeats 800000 in
theorem density (ψ : UnitaryAdditiveCharacter F) (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (hi : β.lieInvariant Y)
    (hD : InnerActions F (ScalesOn D univ))
    (hf : ∀ f : SchwartzBruhat Y, (∀ x ∈ tripleCone Y, f x = 0) →
      D (pairingFourierSB ψ hs hn dY f) = 0)
    (hsmall : ∀ (L : Type) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
      [TopologicalSpace L] [IsModuleTopology F L] [IsTopologicalAddGroup L]
      [MeasurableSpace L] [BorelSpace L], Module.finrank F L < Module.finrank F Y → Criterion ψ L)
    (hc : IsCompl P H.toSubmodule) (ho : ∀ x : P, ∀ y : H, β y x = 0)
    (hz : ∀ y : H, ⁅(y : Y),s⁆ = 0) (hr : HasCentralRadical F H)
    (hlt : Module.finrank F H < Module.finrank F Y)
    (hcone : ∀ y : H, (y : Y) ∈ tripleCone Y → y ∈ tripleCone H)
    (hm : (∀ p : P, pushforward (Homeomorph.addLeft (p : Y)) D = D) ∨
      ∃ j : P →L[F] Y, ∀ p, ⁅j p,s⁆ = (p : Y)) : DensityAt dY.measure D s := by
  have := FiniteDimensional.proper F P
  have := FiniteDimensional.proper F H
  have : IsModuleTopology F P := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology F H := isModuleTopologyOfFiniteDimensional
  have := secondCountableTopology_of_finiteDimensional F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let dH : AdditiveHaarMeasure H := ⟨Measure.addHaar,inferInstance,inferInstance⟩
  let dP : AdditiveHaarMeasure P := ⟨Measure.addHaar,inferInstance,inferInstance⟩
  let S : (P × H) ≃L[F] Y := (P.prodEquivOfIsCompl H.toSubmodule hc).toContinuousLinearEquiv
  have hS (z) : S z = (z.1 : Y) + (z.2 : Y) := rfl
  obtain ⟨q,hd,hq,hg⟩ := motion hS hD hm
  obtain ⟨R,hR,hlift⟩ := boxes dP.measure dH.measure hd hq hg
  have hp := restricted hs hn hc.symm (fun y x => (hs.eq _ _).trans (ho x y))
  have hh := restricted hs hn hc ho
  have hb (z w) : β (S z) (S w) = β.restrict P z.1 w.1 + β.restrict H.toSubmodule z.2 w.2 := by
    rw [hS,hS,map_add β,LinearMap.add_apply,map_add,map_add,ho,hs.eq (z.1 : Y) (w.2 : Y),ho,
      add_zero,zero_add]
    rfl
  have hL (y : H) (hy : S (0,y) ∈ tripleCone Y) : y ∈ tripleCone H :=
    hcone y (by simpa [hS] using hy)
  have hv := conic ψ (hs.restrict H.toSubmodule) hh dH hs hn dY (hs.restrict P) hp dP S s hb
    (ConicHowe.isClosed_tripleCone F Y) (cone_smul (F := F)) hL hf hR
  have hinner := inner hs hn hi hc ho hS hz hD hR
  have hden := hsmall H hlt (hs.restrict H.toSubmodule) hh dH hr
    (fun x y z => hi x y z) R hinner hv
  have ht := transport (coord S s) (hlift hden)
  have he : coord S s 0 = s := by change s + S 0 = s; simp
  rw [he,pushforward_apply_symm] at ht
  have hmap : (dP.measure.prod dH.measure).map (coord S s) = (dP.measure.prod dH.measure).map S := by
    rw [show ⇑(coord S s) = (s + ·) ∘ S from rfl,← Measure.map_map
      (show Measurable (s + ·) from measurable_const.add measurable_id) S.continuous.measurable, map_add_left_eq_self]
  rw [hmap] at ht
  exact changeHaar dY.measure ht

end Langlands.Endoscopy.LieTrace.ConicDescent
