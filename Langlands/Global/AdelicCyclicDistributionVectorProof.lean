import Langlands.Global.AdelicCyclicDistributionVectorReduction
import Langlands.Global.AdelicGardingApproximationProof
import Langlands.Global.AdelicRationalQuotientSummableLogHeightProof
import Langlands.Global.AdelicSmoothVectorParametrixProof
import Langlands.Global.AdelicTemperedHilbertSchmidt
import Langlands.Representation.Archimedean.SmoothFixedVectors
import Langlands.Representation.Unitary.TemperedIrreducibleComponentProof

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ENNReal

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Archimedean

section Cyclic

variable {Gp : Type*} [Group Gp] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : Gp →* (E →L[ℂ] E)) (f₀ : E)

/-- The closed span of the translates of `f₀` is invariant. -/
theorem mem_cyclicClosure_apply (g : Gp) (x : E)
    (hx : x ∈ (Submodule.span ℂ (Set.range fun g => π g f₀)).topologicalClosure) :
    π g x ∈ (Submodule.span ℂ (Set.range fun g => π g f₀)).topologicalClosure := by
  set Hf := (Submodule.span ℂ (Set.range fun g => π g f₀)).topologicalClosure
  have hspanHf : Submodule.span ℂ (Set.range fun g => π g f₀) ≤ Hf :=
    Submodule.le_topologicalClosure _
  have hle : Submodule.span ℂ (Set.range fun g => π g f₀) ≤ Hf.comap (π g).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    change π g (π h f₀) ∈ Hf
    rw [← mul_apply_eq_comp, ← map_mul]
    exact hspanHf (Submodule.subset_span ⟨g * h, rfl⟩)
  have hcl : IsClosed ((Hf.comap (π g).toLinearMap : Submodule ℂ E) : Set E) :=
    (Submodule.isClosed_topologicalClosure _).preimage (π g).continuous
  exact Submodule.topologicalClosure_minimal _ hle hcl hx

theorem cyclicClosure_ne_bot (hf₀ : f₀ ≠ 0) :
    (Submodule.span ℂ (Set.range fun g => π g f₀)).topologicalClosure ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨f₀, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, ?_⟩), hf₀⟩
  change π 1 f₀ = f₀
  rw [map_one]
  rfl

end Cyclic

section Helpers

/-- A second countable topological group has a countable family of open subgroups contained in
every open subgroup. -/
theorem exists_countable_openSubgroup_family (C : Type*) [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [SecondCountableTopology C] :
    ∃ 𝓛 : Set (Subgroup C), 𝓛.Countable ∧ (∀ L ∈ 𝓛, IsOpen (L : Set C)) ∧
      ∀ L : Subgroup C, IsOpen (L : Set C) → ∃ L' ∈ 𝓛, L' ≤ L := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis C
  refine ⟨(fun b => Subgroup.closure b) '' {b ∈ B | (1 : C) ∈ b},
    (hBc.mono fun b hb => hb.1).image _, ?_, ?_⟩
  · rintro _ ⟨b, ⟨hbB, h1⟩, rfl⟩
    exact Subgroup.isOpen_of_mem_nhds _
      (Filter.mem_of_superset ((hB.isOpen hbB).mem_nhds h1) Subgroup.subset_closure)
  · intro L hL
    obtain ⟨b, hbB, h1b, hbL⟩ := hB.mem_nhds_iff.mp (hL.mem_nhds L.one_mem)
    exact ⟨Subgroup.closure b, ⟨b, ⟨hbB, h1b⟩, rfl⟩, (Subgroup.closure_le L).mpr hbL⟩

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Q" => RationalQuotient F G
local notation "Γ" => rationalSubgroup F G
local notation "μQ" => rationalQuotientHaarMeasure F G

theorem rightAction_mem_unitary (hG : IsConnectedReductive G) (g : AdelicGroupPoints F G) :
    rationalQuotientL2RightAction hG g ∈ unitary (Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ) := by
  have hunit : IsUnit (rationalQuotientL2RightAction hG g) :=
    ⟨⟨rationalQuotientL2RightAction hG g, rationalQuotientL2RightAction hG g⁻¹,
      by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩,
      rfl⟩
  exact IsUnit.mem_unitary_of_star_mul_self hunit
    ((rationalQuotientL2RightAction hG g).norm_map_iff_adjoint_comp_self.mp
      (norm_rationalQuotientL2RightAction hG g))

end Helpers

theorem cyclicIrreducibleDistributionVector_of_inputs
    (hA : Langlands.Analysis.TemperedIrreducibleComponentStatement)
    (hS : RationalQuotientSummableLogHeightStatement)
    (hP : AdelicSmoothVectorParametrixStatement)
    (hGd : AdelicGardingApproximationStatement) :
    CyclicIrreducibleDistributionVectorStatement := by
  intro F _ _ G _ _ _ hred K N d rho hsmooth hKmax hrho hP₀ μG f hf hne
  obtain ⟨m, hm⟩ := hS F G hred K rho hKmax hrho hP₀
  let R := rationalQuotientL2RightAction (F := F) hred
  let f₀ : Lp ℂ 2 (rationalQuotientHaarMeasure F G) := hf.toLp f
  let Hf : Submodule ℂ (Lp ℂ 2 (rationalQuotientHaarMeasure F G)) :=
    (Submodule.span ℂ (Set.range fun g => R g f₀)).topologicalClosure
  have hHf_closed : IsClosed (Hf : Set (Lp ℂ 2 (rationalQuotientHaarMeasure F G))) :=
    Submodule.isClosed_topologicalClosure _
  have hHf_inv : ∀ g, ∀ x ∈ Hf, R g x ∈ Hf := fun g x hx =>
    mem_cyclicClosure_apply R f₀ g x hx
  have hf₀ : f₀ ≠ 0 := by
    intro h0
    apply hne
    have h1 : (f₀ : RationalQuotient F G → ℂ) =ᵐ[rationalQuotientHaarMeasure F G] 0 := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    exact (MemLp.coeFn_toLp hf).symm.trans h1
  have hHf_ne : Hf ≠ ⊥ := cyclicClosure_ne_bot R f₀ hf₀
  obtain ⟨𝓛, h𝓛c, h𝓛o, h𝓛b⟩ :=
    exists_countable_openSubgroup_family (FiniteAdelicGroupPoints F G)
  choose S φ hφ hPid using fun L : 𝓛 => hP F G hred hsmooth L.1 (h𝓛o L.1 L.2)
  let Φ : Set (AdelicGroupPoints F G → ℂ) := ⋃ L : 𝓛, φ L '' (S L : Set _)
  have hΦc : Φ.Countable := by
    have : Countable 𝓛 := h𝓛c.to_subtype
    exact Set.countable_iUnion fun L => (S L).countable_toSet.image _
  have hΦt : ∀ ψ ∈ Φ, Measurable ψ ∧ (∃ C : ℝ, ∀ g, ‖ψ g‖ ≤ C) ∧ HasCompactSupport ψ := by
    intro ψ hψ
    obtain ⟨L, hL⟩ := Set.mem_iUnion.mp hψ
    obtain ⟨a, ha, rfl⟩ := hL
    exact hφ L a ha
  obtain ⟨V, _, _, _, σ, D, J, hσu, hσc, hσi, hDg, hDφ, hJne, hJcl⟩ :=
    hA (AdelicGroupPoints F G) Measure.haar (Lp ℂ 2 (rationalQuotientHaarMeasure F G)) R
      (rightAction_mem_unitary hred) (continuous_rationalQuotientL2RightAction hred)
      Hf hHf_closed hHf_inv hHf_ne (Lp ℂ 2 (rationalQuotientHaarMeasure F G))
      (weightedRightAction rho m hred) (isContinuousRepresentation_weightedRightAction rho m hred)
      (heightInverseMultiplication rho m) (heightInverseMultiplication_injective rho m)
      (fun g x => heightInverseMultiplication_rightAction rho m hred g x)
      (isHilbertSchmidt_heightInverse_integrated hred rho m hm) Φ hΦc hΦt
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  have : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (InfiniteAdelicGroupPoints F G) := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
  let i := (ofInfinite F G).toMonoidHom
  let k := (ofFinite F G).toMonoidHom
  have hcomm : ∀ b c, i b * k c = k c * i b := fun b c => factors_commute F G b c
  have hdec : ∀ a : AdelicGroupPoints F G, ∃ b c, a = i b * k c := fun a =>
    ⟨infinite F G a, finite F G a, by
      change a = ofInfinite F G _ * ofFinite F G _
      rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]⟩
  let σinf := σ.comp i
  let Wm := weightedRightAction rho m hred
  let jm := heightInverseMultiplication rho m
  -- test operators
  let σφ : (AdelicGroupPoints F G → ℂ) → V → V := fun φ u => ∫ g, φ g • σ g u ∂Measure.haar
  have hσφ_sum : ∀ (φ' : AdelicGroupPoints F G → ℂ), Measurable φ' →
      (∃ C : ℝ, ∀ g, ‖φ' g‖ ≤ C) → HasCompactSupport φ' →
      ∀ {α : Type} (s : Finset α) (u : α → V), σφ φ' (∑ x ∈ s, u x) = ∑ x ∈ s, σφ φ' (u x) := by
    intro φ' hm' hb' hc' α s u
    simp only [σφ, map_sum, Finset.smul_sum]
    exact integral_finsetSum s fun x _ =>
      Langlands.Analysis.integrable_smul_orbit_of_test Measure.haar σ hσc φ' hm' hb' hc' (u x)
  -- derivatives of smooth fixed vectors
  have hderiv : ∀ (L : Subgroup (FiniteAdelicGroupPoints F G)) (Xs : List _) (v : V),
      v ∈ Langlands.Archimedean.smoothVectors I σinf → (∀ l ∈ L, σ (k l) v = v) →
      iteratedLieDerivative I σinf Xs v ∈ Langlands.Archimedean.smoothVectors I σinf ∧
        ∀ l ∈ L, σ (k l) (iteratedLieDerivative I σinf Xs v) =
          iteratedLieDerivative I σinf Xs v := by
    intro L Xs v hv hfix
    have hT : ∀ l, ∀ b w, σ (k l) (σinf b w) = σinf b (σ (k l) w) := by
      intro l b w
      change σ (k l) (σ (i b) w) = σ (i b) (σ (k l) w)
      rw [← mul_apply_eq_comp, ← map_mul, ← hcomm, map_mul,
        mul_apply_eq_comp]
    refine ⟨(iteratedLieDerivative_fixed I σinf 1 (fun b w => rfl) Xs hv rfl).1, fun l hl => ?_⟩
    exact (iteratedLieDerivative_fixed I σinf (σ (k l)) (hT l) Xs hv (hfix l hl)).2
  -- the parametrix identity for σ
  have hpar : ∀ (L : 𝓛) (v : V), v ∈ Langlands.Archimedean.smoothVectors I σinf →
      (∀ l ∈ L.1, σ (k l) v = v) →
      v = ∑ a ∈ S L, σφ (φ L a) (iteratedLieDerivative I σinf a v) :=
    fun L v hv hfix => hPid L V σ hσc v hv hfix
  have hmemΦ : ∀ (L : 𝓛) (a : List _), a ∈ S L → φ L a ∈ Φ :=
    fun L a ha => Set.mem_iUnion.mpr ⟨L, a, ha, rfl⟩
  have hkey : ∀ L : 𝓛, ∃ C : ℝ, ∀ v ∈ Langlands.Archimedean.smoothVectors I σinf,
      (∀ l ∈ L.1, σ (k l) v = v) →
      v ∈ D ∧ ∃ c, IsHeightRepresentative rho m (J v) c ∧
        ‖c 1‖ ≤ C * ∑ t ∈ S L ×ˢ S L ×ˢ S L,
          ‖iteratedLieDerivative I σinf (t.2.2 ++ t.2.1 ++ t.1) v‖ := by
    intro L
    classical
    choose! Ca hCa using fun a (ha : a ∈ S L) =>
      exists_isHeightRepresentative_integrated rho m hred (φ L a) (hφ L a ha).1 (hφ L a ha).2.1
        (hφ L a ha).2.2
    choose! Cbc hCbc using fun (p : List _ × List _) (hp : p.1 ∈ S L ∧ p.2 ∈ S L) =>
      (hDφ (φ L p.1) (hφ L p.1 hp.1).1 (hφ L p.1 hp.1).2.1 (hφ L p.1 hp.1).2.2).2 (φ L p.2)
        (hmemΦ L p.2 hp.2)
    let K : List _ × List _ × List _ → ℝ := fun t => max (Ca t.1) 0 * max (Cbc (t.2.1, t.2.2)) 0
    refine ⟨∑ t ∈ S L ×ˢ S L ×ˢ S L, K t, fun v hv hfix => ?_⟩
    let w : List _ × List _ × List _ → V := fun t =>
      iteratedLieDerivative I σinf (t.2.2 ++ t.2.1 ++ t.1) v
    let dd : List _ × List _ × List _ → V := fun t => σφ (φ L t.2.1) (σφ (φ L t.2.2) (w t))
    have hmemS : ∀ t ∈ S L ×ˢ S L ×ˢ S L, t.1 ∈ S L ∧ t.2.1 ∈ S L ∧ t.2.2 ∈ S L := by
      intro t ht
      simp only [Finset.mem_product] at ht
      exact ⟨ht.1, ht.2.1, ht.2.2⟩
    have hddD : ∀ t ∈ S L ×ˢ S L ×ˢ S L, dd t ∈ D := fun t ht =>
      (hCbc (t.2.1, t.2.2) ⟨(hmemS t ht).2.1, (hmemS t ht).2.2⟩ (w t)).1
    have hdecomp : v = ∑ t ∈ S L ×ˢ S L ×ˢ S L, σφ (φ L t.1) (dd t) := by
      have h3 : ∀ a ∈ S L, ∀ b ∈ S L,
          iteratedLieDerivative I σinf b (iteratedLieDerivative I σinf a v) =
            ∑ c ∈ S L, σφ (φ L c) (w (a, b, c)) := by
        intro a ha b hb
        have hsa := hderiv L.1 a v hv hfix
        have hsb := hderiv L.1 b _ hsa.1 hsa.2
        conv_lhs => rw [hpar L _ hsb.1 hsb.2]
        refine Finset.sum_congr rfl fun c hc => ?_
        simp only [w, iteratedLieDerivative_append]
      have h2 : ∀ a ∈ S L, iteratedLieDerivative I σinf a v =
          ∑ b ∈ S L, ∑ c ∈ S L, σφ (φ L b) (σφ (φ L c) (w (a, b, c))) := by
        intro a ha
        have hsa := hderiv L.1 a v hv hfix
        conv_lhs => rw [hpar L _ hsa.1 hsa.2]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [h3 a ha b hb, hσφ_sum (φ L b) (hφ L b hb).1 (hφ L b hb).2.1 (hφ L b hb).2.2]
      conv_lhs => rw [hpar L v hv hfix]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_product, h2 a ha, hσφ_sum (φ L a) (hφ L a ha).1 (hφ L a ha).2.1
        (hφ L a ha).2.2]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hσφ_sum (φ L a) (hφ L a ha).1 (hφ L a ha).2.1 (hφ L a ha).2.2]
    have hσφD : ∀ t ∈ S L ×ˢ S L ×ˢ S L, σφ (φ L t.1) (dd t) ∈ D ∧
        J (σφ (φ L t.1) (dd t)) = ∫ g, φ L t.1 g • Wm g (J (dd t)) ∂Measure.haar := fun t ht =>
      (hDφ (φ L t.1) (hφ L t.1 (hmemS t ht).1).1 (hφ L t.1 (hmemS t ht).1).2.1
        (hφ L t.1 (hmemS t ht).1).2.2).1 (dd t) (hddD t ht)
    have hvD : v ∈ D := by
      rw [hdecomp]
      exact D.sum_mem fun t ht => (hσφD t ht).1
    refine ⟨hvD, ?_⟩
    choose! c hc using fun t (ht : t ∈ S L ×ˢ S L ×ˢ S L) => hCa t.1 (hmemS t ht).1 (J (dd t))
    have hJv : J v = ∑ t ∈ S L ×ˢ S L ×ˢ S L,
        ∫ g, φ L t.1 g • Wm g (J (dd t)) ∂Measure.haar := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun t ht => (hσφD t ht).2
    refine ⟨∑ t ∈ S L ×ˢ S L ×ˢ S L, c t, ?_, ?_⟩
    · rw [hJv]
      exact IsHeightRepresentative.sum _ _ _ fun t ht => (hc t ht).1
    · rw [Finset.sum_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have h1 := (hc t ht).2
      have h2 := (hCbc (t.2.1, t.2.2) ⟨(hmemS t ht).2.1, (hmemS t ht).2.2⟩ (w t)).2
      have hw : ‖w t‖ ≤ ∑ t' ∈ S L ×ˢ S L ×ˢ S L,
          ‖iteratedLieDerivative I σinf (t'.2.2 ++ t'.2.1 ++ t'.1) v‖ :=
        Finset.single_le_sum (f := fun t' => ‖iteratedLieDerivative I σinf
          (t'.2.2 ++ t'.2.1 ++ t'.1) v‖) (fun _ _ => norm_nonneg _) ht
      calc ‖c t 1‖ ≤ Ca t.1 * ‖J (dd t)‖ := h1
        _ ≤ max (Ca t.1) 0 * ‖J (dd t)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max (Ca t.1) 0 * (max (Cbc (t.2.1, t.2.2)) 0 * ‖w t‖) := by
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        _ ≤ K t * ∑ t' ∈ S L ×ˢ S L ×ˢ S L,
            ‖iteratedLieDerivative I σinf (t'.2.2 ++ t'.2.1 ++ t'.1) v‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hw
              (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  -- smooth vectors
  let SmP : V → Prop := fun v => v ∈ Langlands.Archimedean.smoothVectors I σinf ∧
    ∃ L : Subgroup (FiniteAdelicGroupPoints F G), IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∀ l ∈ L, σ (k l) v = v
  have hrepS : ∀ v, SmP v → v ∈ D ∧ ∃ c, IsHeightRepresentative rho m (J v) c := by
    rintro v ⟨hv, L', hL'o, hL'⟩
    obtain ⟨L, hL𝓛, hLle⟩ := h𝓛b L' hL'o
    obtain ⟨C, hC⟩ := hkey ⟨L, hL𝓛⟩
    obtain ⟨hvD, c, hc, -⟩ := hC v hv (fun l hl => hL' l (hLle hl))
    exact ⟨hvD, c, hc⟩
  have hSmP_apply : ∀ v, SmP v → ∀ a, SmP (σ a v) := fun v hv a =>
    smooth_fixed_apply I i k hcomm hdec σ hv.1 hv.2 a
  let Ssub : Submodule ℂ V :=
    { carrier := {v | SmP v}
      zero_mem' := ⟨Submodule.zero_mem _, ⊤, isOpen_univ, fun l _ => map_zero _⟩
      add_mem' := by
        rintro v w ⟨hv, L1, h1o, h1⟩ ⟨hw, L2, h2o, h2⟩
        exact ⟨Submodule.add_mem _ hv hw, L1 ⊓ L2, h1o.inter h2o, fun l hl => by
          rw [map_add, h1 l hl.1, h2 l hl.2]⟩
      smul_mem' := by
        rintro a v ⟨hv, L1, h1o, h1⟩
        exact ⟨Submodule.smul_mem _ a hv, L1, h1o, fun l hl => by rw [map_smul, h1 l hl]⟩ }
  let cof : Ssub → AdelicGroupPoints F G → ℂ := fun v => Classical.choose (hrepS v.1 v.2).2
  have hcof : ∀ v : Ssub, IsHeightRepresentative rho m (J v) (cof v) :=
    fun v => Classical.choose_spec (hrepS v.1 v.2).2
  let ξ₀ : Ssub →ₗ[ℂ] ℂ :=
    { toFun := fun v => cof v 1
      map_add' := fun v w => by
        have h := (hcof v).add (hcof w)
        rw [← map_add] at h
        rw [(hcof (v + w)).unique h, Pi.add_apply]
      map_smul' := fun a v => by
        have h := (hcof v).smul a
        rw [← map_smul] at h
        rw [(hcof (a • v)).unique h, Pi.smul_apply, RingHom.id_apply] }
  obtain ⟨ξ, hξ⟩ := LinearMap.exists_extend ξ₀
  have hξrep : ∀ v (hv : SmP v) c, IsHeightRepresentative rho m (J v) c → ξ v = c 1 := by
    intro v hv c hc
    have h1 : ξ v = ξ₀ ⟨v, hv⟩ := by
      rw [← hξ]
      rfl
    rw [h1]
    change cof ⟨v, hv⟩ 1 = c 1
    rw [(hcof ⟨v, hv⟩).unique hc]
  have hcoef : ∀ v, SmP v → ∃ c, IsHeightRepresentative rho m (J v) c ∧
      ∀ a, ξ (σ a v) = c a := by
    intro v hv
    obtain ⟨hvD, c, hc⟩ := hrepS v hv
    refine ⟨c, hc, fun a => ?_⟩
    have hJ : J (σ a v) = Wm a (J v) := (hDg a v hvD).2
    have hca := hc.translate hred a
    rw [← hJ] at hca
    rw [hξrep _ (hSmP_apply v hv a) _ hca, one_mul]
  refine ⟨V, inferInstance, inferInstance, inferInstance, σ, ξ, m, ?_⟩
  intro ρinf Vsm IsSmooth
  refine ⟨hσu, hσc, hσi, ?_, ?_, ?_, ?_⟩
  · -- continuity on smooth vectors fixed by L'
    intro L' hL'o
    obtain ⟨L, hL𝓛, hLle⟩ := h𝓛b L' hL'o
    obtain ⟨C, hC⟩ := hkey ⟨L, hL𝓛⟩
    let T := S ⟨L, hL𝓛⟩ ×ˢ S ⟨L, hL𝓛⟩ ×ˢ S ⟨L, hL𝓛⟩
    refine ⟨T.image (fun t => t.2.2 ++ t.2.1 ++ t.1), max C 0 * T.card, fun v hv hfix => ?_⟩
    have hfixL : ∀ l ∈ L, σ (k l) v = v := fun l hl => hfix l (hLle hl)
    obtain ⟨-, c, hc, hcb⟩ := hC v hv hfixL
    have hsm : SmP v := ⟨hv, L', hL'o, hfix⟩
    rw [hξrep v hsm c hc]
    have hsum : ∑ t ∈ T, ‖iteratedLieDerivative I σinf (t.2.2 ++ t.2.1 ++ t.1) v‖ ≤
        T.card * ∑ Xs ∈ T.image (fun t => t.2.2 ++ t.2.1 ++ t.1),
          ‖iteratedLieDerivative I σinf Xs v‖ := by
      calc ∑ t ∈ T, ‖iteratedLieDerivative I σinf (t.2.2 ++ t.2.1 ++ t.1) v‖
          ≤ ∑ t ∈ T, ∑ Xs ∈ T.image (fun t => t.2.2 ++ t.2.1 ++ t.1),
              ‖iteratedLieDerivative I σinf Xs v‖ := by
            refine Finset.sum_le_sum fun t ht => ?_
            exact Finset.single_le_sum (f := fun Xs => ‖iteratedLieDerivative I σinf Xs v‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_image_of_mem _ ht)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖c 1‖ ≤ C * ∑ t ∈ T, ‖iteratedLieDerivative I σinf (t.2.2 ++ t.2.1 ++ t.1) v‖ := hcb
      _ ≤ max C 0 * ∑ t ∈ T, ‖iteratedLieDerivative I σinf (t.2.2 ++ t.2.1 ++ t.1) v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ max C 0 * (T.card * ∑ Xs ∈ T.image (fun t => t.2.2 ++ t.2.1 ++ t.1),
          ‖iteratedLieDerivative I σinf Xs v‖) :=
          mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
      _ = _ := by ring
  · -- G(F)-invariance
    intro q hq g v hv
    obtain ⟨c, hc, hca⟩ := hcoef v hv
    rw [hca, hca, hc.2.1 q hq g]
  · -- nonvanishing
    obtain ⟨d₀, hd₀D, hd₀⟩ := hJne
    obtain ⟨ψ, hψt, hψ⟩ := hGd F G hred hsmooth
    have hlim := (hψ (Lp ℂ 2 (rationalQuotientHaarMeasure F G)) Wm
      (isContinuousRepresentation_weightedRightAction rho m hred) (J d₀)).2
    obtain ⟨n, hn⟩ : ∃ n, ∫ g, ψ n g • Wm g (J d₀) ∂Measure.haar ≠ 0 := by
      by_contra hcon
      have hcon' : ∀ n, ∫ g, ψ n g • Wm g (J d₀) ∂Measure.haar = 0 := fun n => by
        by_contra hne'
        exact hcon ⟨n, hne'⟩
      have h0 := hlim.congr hcon'
      exact hd₀ (tendsto_nhds_unique h0 tendsto_const_nhds)
    have hvD := (hDφ (ψ n) (hψt n).1 (hψt n).2.1 (hψt n).2.2).1 d₀ hd₀D
    have hvsm := (hψ V σ hσc d₀).1 n
    have hsm : SmP (σφ (ψ n) d₀) := hvsm
    obtain ⟨c, hc, hca⟩ := hcoef _ hsm
    have hJv : J (σφ (ψ n) d₀) ≠ 0 := by
      rw [hvD.2]; exact hn
    obtain ⟨y, hy⟩ := hc.exists_ne_zero hJv
    exact ⟨σ y.out (σφ (ψ n) d₀), hSmP_apply _ hsm _, by rw [hca]; exact hy⟩
  · -- the coefficients
    intro v hv
    obtain ⟨c, hc, hca⟩ := hcoef v hv
    obtain ⟨hvD, -⟩ := hrepS v hv
    have hpt : ∀ y : RationalQuotient F G, ξ (σ y.out v) = c y.out := fun y => hca y.out
    refine ⟨?_, ?_⟩
    · have := hc.memLp
      simp only [hpt]
      exact this
    · intro Θ hΘ0 horth
      have hΘ : MemLp (fun y : RationalQuotient F G =>
          Θ y.out * (rationalLogHeight F G rho y : ℂ) ^ m) 2 (rationalQuotientHaarMeasure F G) :=
        hΘ0
      simp only [hpt]
      change ∫ y, c y.out * (starRingEnd ℂ) (Θ y.out) ∂(rationalQuotientHaarMeasure F G) = 0
      rw [hc.integral_mul_conj Θ hΘ]
      let Λ := innerSL ℂ (hΘ.toLp _)
      have hΛgen : ∀ g, Λ (jm (R g f₀)) = 0 := by
        intro g
        change inner ℂ (hΘ.toLp _) (jm (R g f₀)) = 0
        rw [← integral_rightTranslate_mul_conj hred f hf g Θ hΘ]
        exact horth g
      have hΛHf : ∀ x ∈ Hf, Λ (jm x) = 0 := by
        have hspan : Submodule.span ℂ (Set.range fun g => R g f₀) ≤
            LinearMap.ker (Λ.toLinearMap.comp jm.toLinearMap) := by
          rw [Submodule.span_le]
          rintro _ ⟨g, rfl⟩
          exact hΛgen g
        have hclosed : IsClosed (LinearMap.ker (Λ.toLinearMap.comp jm.toLinearMap) :
            Set (Lp ℂ 2 (rationalQuotientHaarMeasure F G))) :=
          isClosed_eq (Λ.continuous.comp jm.continuous) continuous_const
        intro x hx
        exact Submodule.topologicalClosure_minimal _ hspan hclosed hx
      have hJcl' := hJcl v hvD
      have hset : closure (jm '' (Hf : Set _)) ⊆ {F' | Λ F' = 0} := by
        refine closure_minimal ?_ (isClosed_eq Λ.continuous continuous_const)
        rintro _ ⟨x, hx, rfl⟩
        exact hΛHf x hx
      exact hset hJcl'

/-- The cyclic subspace of a nonzero vector in `L²([G])` yields an irreducible unitary
representation with a nonzero rationally invariant tempered distribution vector.
The coefficients of its smooth vectors lie in the weighted closure of the cyclic subspace. -/
theorem cyclicIrreducibleDistributionVector : CyclicIrreducibleDistributionVectorStatement :=
  cyclicIrreducibleDistributionVector_of_inputs Langlands.Analysis.temperedIrreducibleComponent
    rationalQuotientSummableLogHeight adelicSmoothVectorParametrix adelicGardingApproximation

end Langlands.Global
