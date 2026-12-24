import Langlands.Endoscopy.LieKernel.CartanExponential
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Haar measures in the exponential chart of a regular centralizer: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MeasureTheory.Measure
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances NNReal ENNReal

open private Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart from
  Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof

universe u

namespace Langlands.Endoscopy.LieKernel.CartanExponentialProof

set_option backward.isDefEq.respectTransparency false

section Measures

variable {L : Type*} [AddCommGroup L] [TopologicalSpace L] [LocallyCompactSpace L]
  [MeasurableSpace L]

/-- Inside two open neighbourhoods of zero there is a third one whose measure is finite
and nonzero for every additive Haar measure. -/
theorem exists_small {U₁ U₂ : Set L} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    (h0₁ : (0 : L) ∈ U₁) (h0₂ : (0 : L) ∈ U₂) :
    ∃ W : Set L, IsOpen W ∧ 0 ∈ W ∧ W ⊆ U₁ ∧ W ⊆ U₂ ∧
      ∀ m : Measure L, m.IsAddHaarMeasure → m W ≠ 0 ∧ m W ≠ ∞ := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (0 : L)
  refine ⟨U₁ ∩ U₂ ∩ interior K, (h₁.inter h₂).inter isOpen_interior,
    ⟨⟨h0₁, h0₂⟩, mem_interior_iff_mem_nhds.mpr hKn⟩,
    fun _ h => h.1.1, fun _ h => h.1.2, fun m hm => ⟨?_, ?_⟩⟩
  · exact (((h₁.inter h₂).inter isOpen_interior).measure_pos m
      ⟨0, ⟨h0₁, h0₂⟩, mem_interior_iff_mem_nhds.mpr hKn⟩).ne'
  · exact ((measure_mono fun _ h => interior_subset h.2).trans_lt hK.measure_lt_top).ne

end Measures

/-- Proportional measures that agree on a set of finite nonzero measure are equal. -/
theorem eq_of_smul {α : Type*} [MeasurableSpace α] {m n : Measure α} {c : ℝ≥0}
    (h : m = c • n) {S : Set α} (h0 : n S ≠ 0) (hi : n S ≠ ∞) (hS : m S = n S) : m = n := by
  have hm : m S = c * n S := by rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have he : n S * (c : ℝ≥0∞) = n S * 1 := by rw [mul_one, mul_comm, ← hm, hS]
  have hc : c = 1 := by exact_mod_cast (ENNReal.mul_right_inj h0 hi).mp he
  rw [h, hc, one_smul]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- A Lie exponential is unique, since matrix coefficients determine rational points. -/
theorem lieExponential_unique {X : Space G} {g h : rationalPoints G}
    (hg : IsLieExponential G X g) (hh : IsLieExponential G X h) : g = h := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  exact LocalExp.rational_ext g h fun n ρ => (hg n ρ).unique (hh n ρ)

/-- The Lie algebra is a finite-dimensional space over the local field. -/
theorem lie_top :
    T2Space (Space G) ∧ SecondCountableTopology (Space G) ∧ LocallyCompactSpace (Space G) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : Module.Free F (Space G) := Module.Free.of_divisionRing F (Space G)
  let b := Module.finBasis F (Space G)
  let e : Space G ≃ₜ (Fin (Module.finrank F (Space G)) → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  exact ⟨e.isEmbedding.t2Space, e.isEmbedding.secondCountableTopology,
    e.isOpenEmbedding.locallyCompactSpace⟩

/-- The centralizer of `x` in the Lie algebra is closed. -/
theorem cartan_closed (x : Space G) : IsClosed (Cartan G x : Set (Space G)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : T2Space (Space G) := (lie_top (G := G)).1
  exact isClosed_eq
    (IsModuleTopology.continuous_of_linearMap (LieModule.toEnd F (Space G) (Space G) x))
    (continuous_const (y := (0 : Space G)))

omit [LocallyOfFiniteType G.X.hom] in
/-- A chart of the regular centralizer that matches the two measures on images of open
subsets gives the exponential relation. -/
theorem of_chart {x : Space G} (e : SubgroupExp (Cartan G x) (torus G x))
    (he : ∀ V ∈ e.src, IsLieExponential G V.val (e.f V).val)
    {dV : Measure (Cartan G x)} {dt : Measure (torus G x)}
    (h : ∀ A : Set (Cartan G x), IsOpen A → A ⊆ e.src → dt (e.f '' A) = dV A) :
    CartanExponential G x dV dt := by
  refine ⟨e.src, e.op, e.src.zero_mem, fun V hV => ⟨e.f V, he V hV,
    fun t ht => Subtype.ext (lieExponential_unique ht (he V hV))⟩, fun W hW hWo _ => ?_⟩
  have hset : {t : torus G x | ∃ V ∈ W, IsLieExponential G V.val t.val} = e.f '' W := by
    ext t
    constructor
    · rintro ⟨V, hVW, hVt⟩
      exact ⟨V, hVW, Subtype.ext (lieExponential_unique (he V (hW hVW)) hVt)⟩
    · rintro ⟨V, hVW, rfl⟩
      exact ⟨V, hVW, he V (hW hVW)⟩
  rw [hset, h W hWo hW]

end CartanExponentialProof

open CartanExponentialProof in
/-- On a regular centralizer either Haar measure determines the other via the
exponential, and the relation is homogeneous in the two measures. -/
theorem cartanExponentialExists : CartanExponentialExistsStatement.{u} := by
  intro F _ _ _ _ _ G _ _ x hx
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have hS := (stabilizerStatement G x).1
  have : LocallyCompactSpace (torus G x) := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (torus G x) :=
    hS.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨_, _, _⟩ := lie_top (G := G)
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hC := cartan_closed (G := G) x
  have : LocallyCompactSpace (Cartan G x) := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (Cartan G x) :=
    hC.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨-, e, he⟩ :=
    Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart hx
  let c : SubgroupExp (Cartan G x) (torus G x) := e
  have hc : ∀ V ∈ c.src, IsLieExponential G V.val (c.f V).val := he
  -- Uniqueness of the additive partner of a fixed group measure.
  have uV : ∀ {dV dV' : Measure (Cartan G x)} {dt : Measure (torus G x)},
      dV.IsAddHaarMeasure → dV'.IsAddHaarMeasure →
      CartanExponential G x dV dt → CartanExponential G x dV' dt → dV' = dV := by
    intro dV dV' dt hdV hdV' h h'
    obtain ⟨U, hU, h0, -, hm⟩ := h
    obtain ⟨U', hU', h0', -, hm'⟩ := h'
    obtain ⟨W, hWo, h0W, hW, hW', hfin⟩ := exists_small hU hU' h0 h0'
    exact eq_of_smul (isAddLeftInvariant_eq_smul dV' dV) (hfin dV hdV).1 (hfin dV hdV).2
      ((hm' W hW' hWo h0W).trans (hm W hW hWo h0W).symm)
  -- Uniqueness of the group partner of a fixed additive measure.
  have uT : ∀ {dV : Measure (Cartan G x)} {dt dt' : Measure (torus G x)},
      dV.IsAddHaarMeasure → dt.IsHaarMeasure → dt'.IsHaarMeasure →
      CartanExponential G x dV dt → CartanExponential G x dV dt' → dt' = dt := by
    intro dV dt dt' hdV hdt hdt' h h'
    obtain ⟨U, hU, h0, -, hm⟩ := h
    obtain ⟨U', hU', h0', -, hm'⟩ := h'
    obtain ⟨W, hWo, h0W, hW, hW', hfin⟩ := exists_small hU hU' h0 h0'
    have hv := hm W hW hWo h0W
    have hv' := hm' W hW' hWo h0W
    exact eq_of_smul (isMulLeftInvariant_eq_smul dt' dt) (hv ▸ (hfin dV hdV).1)
      (hv ▸ (hfin dV hdV).2) (hv'.symm.trans hv)
  refine ⟨fun dt hdt => ?_, fun dV hdV => ?_, fun dV dt h k => ?_⟩
  · obtain ⟨a, ha, hv⟩ := c.volume addHaar dt
    have hdV : (a • addHaar : Measure (Cartan G x)).IsAddHaarMeasure :=
      IsAddHaarMeasure.nnreal_smul _ ha.ne'
    have hE : CartanExponential G x (a • addHaar) dt := of_chart c hc fun A hA hAs => by
      rw [Measure.smul_apply]
      exact hv A hA hAs
    exact ⟨a • addHaar, ⟨hdV, hE⟩, fun dV' h' => uV hdV h'.1 hE h'.2⟩
  · obtain ⟨a, ha, hv⟩ := c.volume dV haar
    have hdt : (a⁻¹ • haar : Measure (torus G x)).IsHaarMeasure :=
      IsHaarMeasure.nnreal_smul _ (inv_ne_zero ha.ne')
    have hE : CartanExponential G x dV (a⁻¹ • haar) := of_chart c hc fun A hA hAs => by
      rw [Measure.smul_apply, hv A hA hAs, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact ⟨a⁻¹ • haar, ⟨hdt, hE⟩, fun dt' h' => uT hdV hdt h'.1 hE h'.2⟩
  · obtain ⟨U, hU, h0, hex, hm⟩ := h
    exact ⟨U, hU, h0, hex, fun W hW hWo h0W => by
      rw [Measure.smul_apply, Measure.smul_apply, hm W hW hWo h0W]⟩

end Langlands.Endoscopy.LieKernel
