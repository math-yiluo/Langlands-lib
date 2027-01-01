import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.LieTrace.ConicDescentBoxes
import Langlands.Endoscopy.LieTrace.ConicFourier
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality
import Langlands.HarmonicAnalysis.UnitConjugation.FourierCosetTests

/-! # Fourier support on an orthogonal slice -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicDescent
open Filter MeasureTheory Metric Set HarmonicAnalysis HarmonicAnalysis.Distribution
open HarmonicAnalysis.UnitConjugation ConicGerm
open Hecke.TestFunction (pullback)
open scoped _root_.Topology NNReal

section General
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)

local notation "A" => pairingFourierSB ψ hs hn dY

open private inversion from Langlands.Endoscopy.LieTrace.ConicFourier

private theorem annihilate {D : Distribution Y} {N : Set Y}
    (hD : ∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → D (A f) = 0)
    (f : SchwartzBruhat Y) (hf : ∀ x ∈ N, A f (-x) = 0) : D f = 0 := by
  obtain ⟨c,hc,he⟩ := inversion ψ hs hn dY
  have h := hD (A (A (A f))) (fun x hx => by rw [he,hf x hx,mul_zero])
  have e : A (A (A (A f))) = (c*c) • f := by
    apply Hecke.TestFunction.ext
    intro x
    rw [he,he,neg_neg,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [e,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc hc)

theorem translation {D : Distribution Y} {N : Set Y}
    (hD : ∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → D (A f) = 0)
    (z : Y) (hz : ∀ x ∈ N, β x z = 0) : pushforward (Homeomorph.addLeft z) D = D := by
  ext f
  rw [pushforward_apply,← sub_eq_zero, ← map_sub]
  apply annihilate ψ hs hn dY hD
  intro x hx
  rw [map_sub, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero, pairingFourierSB_apply,
    pairingFourierSB_apply]
  conv_rhs => rw [← integral_add_left_eq_self _ z]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [map_add,map_neg,LinearMap.neg_apply,hz x hx,neg_zero,zero_add]
  rfl

private theorem transformed_scale (b : Fˣ) (f : SchwartzBruhat Y) (y : Y) :
    A (scalarDilation b (A f)) (-y) ≠ 0 ↔ f (b • y) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := inversion ψ hs hn dY
  have h : (distribHaarChar F b ^ Module.finrank F Y : ℝ≥0) ≠ 0 :=
    pow_ne_zero _ distribHaarChar_pos.ne'
  rw [pairingFourierSB_scalarDilation,Submodule.coe_smul_of_tower,Pi.smul_apply,
    scalarDilation_apply,inv_inv,he,smul_neg,neg_neg,NNReal.smul_def,Complex.real_smul]
  have h' := (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr h))
  simp only [ne_eq,mul_eq_zero,h',hc,false_or]

private theorem integral_scaled (b : Fˣ) (f : SchwartzBruhat Y) (hf : f 0 ≠ 0) :
    ofMeasure dY.measure (scalarDilation b (A f)) ≠ 0 := by
  have h := (transformed_scale ψ hs hn dY b f 0).mpr (by simpa)
  simpa [pairingFourierSB_apply] using h

section Coord
variable {P H : Type} [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    [TopologicalSpace P] [IsModuleTopology F P] [IsTopologicalAddGroup P]
    [MeasurableSpace P] [BorelSpace P]
    [AddCommGroup H] [Module F H] [FiniteDimensional F H]
    [TopologicalSpace H] [IsModuleTopology F H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {γ : LinearMap.BilinForm F P} (gs : γ.IsSymm) (gn : γ.Nondegenerate)
    {α : LinearMap.BilinForm F H} (asym : α.IsSymm) (an : α.Nondegenerate)
    (dP : AdditiveHaarMeasure P) (dH : AdditiveHaarMeasure H)
    (S : (P × H) ≃L[F] Y) (s : Y)

/-- Affine coordinates centered at the base point of descent. -/
def coord := S.toHomeomorph.trans (Homeomorph.addLeft s)



private theorem tensor_fourier (hS : ∀ z w, β (S z) (S w) = γ z.1 w.1 + α z.2 w.2)
    (K : SchwartzBruhat P) (f : SchwartzBruhat H) (z : P × H)
    (hz : A (pullback (coord S s).symm (SchwartzBruhat.tensor K f)) (S z) ≠ 0) :
    pairingFourierSB ψ gs gn dP K z.1 ≠ 0 ∧ pairingFourierSB ψ asym an dH f z.2 ≠ 0 := by
  have := secondCountableTopology_of_finiteDimensional F P
  have := secondCountableTopology_of_finiteDimensional F H
  have := secondCountableTopology_of_finiteDimensional F Y
  have := locallyCompactSpace_of_finiteDimensional F P
  have := locallyCompactSpace_of_finiteDimensional F H
  have := locallyCompactSpace_of_finiteDimensional F Y
  let μ := dP.measure.prod dH.measure
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  let c := dY.measure.addHaarScalarFactor (μ.map S)
  have hm : dY.measure = c • μ.map S := Measure.isAddLeftInvariant_eq_smul _ _
  have hSmeas : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  let g := pullback (coord S s).symm (SchwartzBruhat.tensor K f)
  have e : A g (S z) = c • ((ψ (β (S z) s) : ℂ) *
      (pairingFourierSB ψ gs gn dP K z.1 * pairingFourierSB ψ asym an dH f z.2)) := by
    rw [pairingFourierSB_apply, ← integral_add_left_eq_self _ s,hm, integral_smul_nnreal_measure,
      hSmeas.integral_map, pairingFourierSB_apply,
      pairingFourierSB_apply,← integral_prod_mul,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with w
    have hg : g (s + S w) = K w.1 * f w.2 := by
      change SchwartzBruhat.tensor K f ((coord S s).symm (coord S s w)) = _
      rw [Homeomorph.symm_apply_apply]; rfl
    rw [hg,map_add,hS]
    simp only [AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  rw [e, NNReal.smul_def, Complex.real_smul] at hz
  exact mul_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hz))

end Coord
end General

variable {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {H : Type} [NormedAddCommGroup H] [NormedSpace F H] [FiniteDimensional F H] [IsModuleTopology F H]
    [MeasurableSpace H] [BorelSpace H]
    {α : LinearMap.BilinForm F H} (asym : α.IsSymm) (an : α.Nondegenerate)
    (dH : AdditiveHaarMeasure H)

omit [MeasurableSpace H] [BorelSpace H] in
private theorem coset_mem {M : AddSubgroup H} {ho : IsOpen (M : Set H)}
    {hc : IsCompact (M : Set H)} {x y : H} (hy : latticeCosetTest M ho hc x y ≠ 0) :
    ∃ t ∈ M, x + t = y := by
  classical
  rw [latticeCosetTest_apply] at hy
  exact (QuotientAddGroup.mk'_eq_mk' M).mp (eq_comm.mp (of_not_not fun h => hy (ite_eq_right h)))

private theorem phase_period {C : Set H} (hc : IsCompact C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a p : Fˣ) (f : SchwartzBruhat H), (∀ x, f x ≠ 0 → p • x ∈ C) →
      ∀ x y, dist x y ≤ ‖((a*p : Fˣ) : F)‖ * ε →
      scalarDilation a (pairingFourierSB ψ asym an dH f) x =
        scalarDilation a (pairingFourierSB ψ asym an dH f) y := by
  let e := isSelfDualBicharacter_pairingCharacter ψ asym an
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp
    ((e.isOpen_annihilator hc).mem_nhds (e.annihilator C).zero_mem)
  refine ⟨ε,hε,fun a p f hf x y h => ?_⟩
  have ht : (a*p)⁻¹ • (x-y) ∈ e.annihilator C := by
    apply he
    rw [mem_closedBall_zero_iff,smul_sub,← dist_eq_norm]
    exact unscale _ h
  rw [scalarDilation_apply, scalarDilation_apply, pairingFourierSB_apply, pairingFourierSB_apply]
  apply integral_congr_ae
  filter_upwards [] with w
  by_cases hw : f w = 0
  · simp [hw]
  have h1 := e.mem_annihilator.mp ht _ (hf w hw)
  rw [e.symm] at h1
  have h2 : pairingCharacter ψ α (a⁻¹ • (x-y)) w = 1 := by
    rw [← h1,mul_inv_rev,mul_smul]
    unfold pairingCharacter
    rw [Units.smul_def p⁻¹, Units.smul_def p, LinearMap.map_smul₂ α ((p⁻¹ : Fˣ) : F),
      LinearMap.map_smul,
      Units.val_inv_eq_inv_val,inv_smul_smul₀ p.ne_zero]
  have heq : pairingCharacter ψ α (a⁻¹ • x) w = pairingCharacter ψ α (a⁻¹ • y) w := by
    conv_lhs => rw [← sub_add_cancel x y, smul_add,e.map_add_left,h2,one_mul]
  exact congrArg (· * f w) heq

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {P : Type} [NormedAddCommGroup P] [NormedSpace F P] [FiniteDimensional F P] [IsModuleTopology F P]
    [MeasurableSpace P] [BorelSpace P] [IsUltrametricDist P] [ProperSpace P]
    {γ : LinearMap.BilinForm F P} (gs : γ.IsSymm) (gn : γ.Nondegenerate)
    (dP : AdditiveHaarMeasure P) (S : (P × H) ≃L[F] Y) (s : Y)

include gs gn in
set_option maxHeartbeats 800000 in
theorem conic (hS : ∀ z w, β (S z) (S w) = γ z.1 w.1 + α z.2 w.2)
    {N : Set Y} {L : Set H} (hc : IsClosed N) (hN : ∀ a : Fˣ, ∀ x ∈ N, a • x ∈ N)
    (hL : ∀ y, S (0,y) ∈ N → y ∈ L)
    {D : Distribution Y} {R : Distribution H}
    (hD : ∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → D (pairingFourierSB ψ hs hn dY f) = 0)
    (hR : Boxes F dP.measure (pushforward (coord S s).symm D) R) :
    ConicTestVanishing (F := F) (pairingFourierSB ψ asym an dH) L R := by
  intro p a hp ha C hC hd M hMo hMc
  have hsub : ({0} : Set P) ×ˢ C ⊆ S ⁻¹' Nᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hxy
    change x = 0 at hx
    subst x
    exact disjoint_left.mp hd hy (hL y hxy)
  obtain ⟨U,V,ho,_,hu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hC
    (hc.isOpen_compl.preimage S.continuous) hsub
  obtain ⟨r,hr,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hu rfl))
  let K := ballTest hr (0 : P)
  let g := pairingFourierSB ψ gs gn dP K
  let e := isSelfDualBicharacter_pairingCharacter ψ asym an
  obtain ⟨ε,hε,hper⟩ := phase_period ψ asym an dH hC
  obtain ⟨u,hu',hbox⟩ := hR g ε hε
  have hA := e.isCompact_annihilator_compactOpen M hMo hMc
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have hn' := ha.norm
  rw [norm_zero] at hn'
  have hlim := hn'.mul_const B
  rw [zero_mul] at hlim
  filter_upwards [hn'.eventually (ge_mem_nhds hu'), hlim.eventually (ge_mem_nhds hu')]
    with n hn' hBn l x hx
  let b := a n * p^l
  have hb : ‖(b : F)‖ ≤ u := by
    rw [show (b : F) = (a n : F) * (p : F)^l by simp [b],norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp).le)).trans hn'
  let f := latticeCosetTest M hMo hMc x
  let φ := scalarDilation (a n) (pairingFourierSB ψ asym an dH f)
  have hf (w : H) (hw : f w ≠ 0) : p^l • w ∈ C := by
    obtain ⟨t,ht,rfl⟩ := coset_mem hw
    exact hx t ht
  have hφ (y : H) (hy : φ y ≠ 0) : ‖y‖ ≤ u := by
    refine (scale_bound (K := pairingFourierSB ψ asym an dH f) (C := B) ?_ (a n) hy).trans hBn
    intro w hw
    apply hB w
    by_contra hm
    exact hw (by rw [show f = latticeCosetTest M hMo hMc x from rfl, pairingFourierSB_latticeCosetTest_apply,
      indicator_of_notMem hm])
  have hne : ofMeasure dP.measure (scalarDilation b g) ≠ 0 :=
    integral_scaled ψ gs gn dP b K (by simp [K,ballTest_apply,hr.le])
  refine (mul_eq_zero.mp ?_).resolve_left hne
  rw [← hbox b hb φ hφ (hper (a n) (p^l) f hf),pushforward_apply]
  apply annihilate ψ hs hn dY hD
  intro y hy
  obtain ⟨z,rfl⟩ := S.surjective y
  rw [← map_neg]
  by_contra h
  obtain ⟨h1,h2⟩ := tensor_fourier ψ hs hn dY gs gn asym an dP dH S s hS _ _ _ h
  have hK := (transformed_scale ψ gs gn dP b K z.1).mp h1
  have hz := hf _ ((transformed_scale ψ asym an dH (a n) f z.2).mp h2)
  have h1' : b • z.1 ∈ U := by
    apply hrU
    by_contra hu''
    rw [mem_closedBall] at hu''
    exact hK (by rw [show K = ballTest hr (0 : P) from rfl,ballTest_apply,ite_eq_right hu''])
  rw [← mul_smul,mul_comm] at hz
  have hmem := huv (show b • z ∈ U ×ˢ V from ⟨h1',hv hz⟩)
  apply hmem
  rw [Units.smul_def,map_smul]
  exact hN b (S z) hy

end Langlands.Endoscopy.LieTrace.ConicDescent
