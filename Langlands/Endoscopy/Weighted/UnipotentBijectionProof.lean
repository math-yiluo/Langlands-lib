import Langlands.Endoscopy.Weighted.UnipotentBijection
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Proof of the change of variables for triangular maps

A map `Ψ : V → V` is *unipotent triangular* along a filtration `W` when
`Ψ (y + w) - Ψ y - w ∈ W (i + 1)` for `w ∈ W i`. Such a map is bijective
(`injective_of_triangular`, `surjective_of_triangular`) and preserves every additive Haar
measure (`measurePreserving_of_triangular`, by induction on the length of the filtration and
Fubini's theorem in the form `MeasurePreserving.skew_product`). A map triangular with linear
part `A` is `A` composed with a unipotent triangular map, which gives
`UnipotentBijectionStatement` (`unipotentBijection`).
-/

namespace Langlands.Endoscopy.Weighted

open MeasureTheory Langlands.HarmonicAnalysis

universe s l

namespace UnipotentBijection

variable {F : Type s} [Field F]

/-- A unipotent triangular map is injective. -/
theorem injective_of_triangular {V : Type l} [AddCommGroup V] [Module F V]
    (W : ℕ → Submodule F V) (r : ℕ) (h0 : W 0 = ⊤) (hr : W r = ⊥) (Ψ : V → V)
    (hΨ : ∀ i y, ∀ w ∈ W i, Ψ (y + w) - Ψ y - w ∈ W (i + 1)) : Function.Injective Ψ := by
  intro y y' h
  have key : ∀ i, y' - y ∈ W i := by
    intro i
    induction i with
    | zero => rw [h0]; exact Submodule.mem_top
    | succ i ih =>
      have hi := hΨ i y (y' - y) ih
      have e : y + (y' - y) = y' := by abel
      rw [e, ← h, sub_self, zero_sub] at hi
      exact (W (i + 1)).neg_mem_iff.mp hi
  have hrm := key r
  rw [hr, Submodule.mem_bot, sub_eq_zero] at hrm
  exact hrm.symm

/-- A unipotent triangular map is surjective. -/
theorem surjective_of_triangular {V : Type l} [AddCommGroup V] [Module F V]
    (W : ℕ → Submodule F V) (r : ℕ) (h0 : W 0 = ⊤) (hr : W r = ⊥) (Ψ : V → V)
    (hΨ : ∀ i y, ∀ w ∈ W i, Ψ (y + w) - Ψ y - w ∈ W (i + 1)) : Function.Surjective Ψ := by
  intro v
  have key : ∀ i, ∃ y, v - Ψ y ∈ W i := by
    intro i
    induction i with
    | zero => exact ⟨0, by rw [h0]; exact Submodule.mem_top⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y + (v - Ψ y), ?_⟩
      have hi := hΨ i y (v - Ψ y) hy
      have e : v - Ψ (y + (v - Ψ y)) = -(Ψ (y + (v - Ψ y)) - Ψ y - (v - Ψ y)) := by abel
      rw [e]
      exact (W (i + 1)).neg_mem hi
  obtain ⟨y, hy⟩ := key r
  rw [hr, Submodule.mem_bot, sub_eq_zero] at hy
  exact ⟨y, hy.symm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable (F) in
/-- A measurable unipotent triangular map preserves every additive Haar measure. The proof is by
induction on the length `r` of the filtration: in coordinates `V = C × W 1` for a complement `C`
of `W 1`, the map is `(c, w) ↦ (c₀ + c, g c w)` with each `g c` unipotent triangular on `W 1`. -/
theorem measurePreserving_of_triangular (r : ℕ) :
    ∀ {V : Type l} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
      (μ : Measure V) [μ.IsAddHaarMeasure] (W : ℕ → Submodule F V),
      W 0 = ⊤ → W r = ⊥ → Antitone W →
      ∀ (Ψ : V → V), Measurable Ψ →
      (∀ i y, ∀ w ∈ W i, Ψ (y + w) - Ψ y - w ∈ W (i + 1)) →
      MeasurePreserving Ψ μ μ := by
  induction r with
  | zero =>
    intro V _ _ _ _ _ _ _ μ _ W h0 hr _ Ψ hΨm _
    have hV : ∀ v : V, v = 0 := fun v => by
      have hv : v ∈ W 0 := by rw [h0]; exact Submodule.mem_top
      rwa [hr, Submodule.mem_bot] at hv
    have hΨ : Ψ = id := funext fun v => (hV _).trans (hV v).symm
    rw [hΨ]
    exact MeasurePreserving.id μ
  | succ r ih =>
    intro V _ _ _ _ _ _ _ μ _ W h0 hr hanti Ψ hΨm hΨ
    have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W 1)
    have hCW : IsCompl C (W 1) := hC.symm
    have : LocallyCompactSpace C := locallyCompactSpace_of_finiteDimensional F C
    have : LocallyCompactSpace (W 1) := locallyCompactSpace_of_finiteDimensional F (W 1)
    have : SecondCountableTopology C := secondCountableTopology_of_finiteDimensional F C
    have : SecondCountableTopology (W 1) :=
      secondCountableTopology_of_finiteDimensional F (W 1)
    have : IsTopologicalAddGroup C := IsModuleTopology.isTopologicalAddGroup F C
    have : IsTopologicalAddGroup (W 1) := IsModuleTopology.isTopologicalAddGroup F (W 1)
    let μC : Measure C := Measure.addHaar
    let μW : Measure (W 1) := Measure.addHaar
    let ν : Measure (C × W 1) := μC.prod μW
    let e : (C × W 1) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl C (W 1) hCW
    obtain ⟨c, hc, hce⟩ := exists_map_eq_smul ν μ e
    let pC : V →ₗ[F] C := C.projectionOnto (W 1) hCW
    let pW : V →ₗ[F] W 1 := (W 1).projectionOnto C hCW.symm
    have hpW : Continuous pW := continuous_of_linearMap' pW
    let c₀ : C := pC (Ψ 0)
    let g : C → W 1 → W 1 := fun x w => pW (Ψ ((x : V) + (w : V)))
    have hgm : Measurable (Function.uncurry g) :=
      hpW.measurable.comp (hΨm.comp ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).measurable)
    -- the fibre maps are unipotent triangular for the shifted filtration of `W 1`
    let W' : ℕ → Submodule F (W 1) := fun i => (W (i + 1)).comap (W 1).subtype
    have hW'0 : W' 0 = ⊤ := Submodule.comap_subtype_self (W 1)
    have hW'r : W' r = ⊥ := by
      show (W (r + 1)).comap (W 1).subtype = ⊥
      rw [hr, Submodule.comap_bot, Submodule.ker_subtype]
    have hW'anti : Antitone W' := fun i j hij =>
      Submodule.comap_mono (hanti (Nat.succ_le_succ hij))
    have hg : ∀ x : C, MeasurePreserving (g x) μW μW := by
      intro x
      refine ih μW W' hW'0 hW'r hW'anti (g x) ?_ ?_
      · exact hpW.measurable.comp
          (hΨm.comp (continuous_const.add continuous_subtype_val).measurable)
      · intro i y w hw
        have hw' : (w : V) ∈ W (i + 1) := hw
        set D := Ψ ((x : V) + (y : V) + (w : V)) - Ψ ((x : V) + (y : V)) - (w : V) with hDdef
        have hD : D ∈ W (i + 1 + 1) := hΨ (i + 1) ((x : V) + (y : V)) (w : V) hw'
        have hD1 : D ∈ W 1 := hanti (by omega : 1 ≤ i + 1 + 1) hD
        have hpD : pW D = ⟨D, hD1⟩ := Submodule.projectionOnto_apply_left hCW.symm ⟨D, hD1⟩
        have key : g x (y + w) - g x y - w = pW D := by
          simp only [g, hDdef, map_sub, Submodule.coe_add, add_assoc]
          rw [show pW (w : V) = w from Submodule.projectionOnto_apply_left hCW.symm w]
        show ((g x (y + w) - g x y - w : W 1) : V) ∈ W (i + 1 + 1)
        rw [key, hpD]
        exact hD
    -- the map in the coordinates `C × W 1`
    have hcoord : ∀ p : C × W 1, e.symm (Ψ (e p)) = (c₀ + p.1, g p.1 p.2) := by
      intro p
      have hep : e p = (p.1 : V) + (p.2 : V) := Submodule.coe_prodEquivOfIsCompl' C (W 1) hCW p
      rw [Submodule.prodEquivOfIsCompl_symm_apply]
      refine Prod.ext ?_ ?_
      · have h1 := hΨ 0 0 (e p) (by rw [h0]; exact Submodule.mem_top)
        simp only [zero_add] at h1
        have h2 : pC (Ψ (e p) - Ψ 0 - e p) = 0 :=
          (Submodule.projectionOnto_apply_eq_zero_iff hCW).mpr h1
        have h3 : pC (e p) = p.1 := by
          rw [hep, map_add, Submodule.projectionOnto_apply_left,
            Submodule.projectionOnto_apply_right, add_zero]
        rw [map_sub, map_sub, h3, sub_sub, sub_eq_zero] at h2
        exact h2
      · show pW (Ψ (e p)) = g p.1 p.2
        rw [hep]
    have hΨ' : MeasurePreserving (fun p : C × W 1 => (c₀ + p.1, g p.1 p.2)) ν ν :=
      (measurePreserving_add_left μC c₀).skew_product hgm
        (Filter.Eventually.of_forall fun x => (hg x).map_eq)
    have he : Measurable e := (continuous_of_linearMap' e.toLinearMap).measurable
    have hΨe : Ψ ∘ e = e ∘ (fun p : C × W 1 => (c₀ + p.1, g p.1 p.2)) := by
      funext p
      simp only [Function.comp_apply]
      rw [← hcoord p, LinearEquiv.apply_symm_apply]
    refine ⟨hΨm, ?_⟩
    have hmain : c • μ.map Ψ = c • μ := by
      rw [← Measure.map_smul c hΨm.aemeasurable, ← hce, Measure.map_map hΨm he, hΨe,
        ← Measure.map_map he hΨ'.measurable, hΨ'.map_eq]
    have hc0 : c ≠ 0 := hc.ne'
    calc μ.map Ψ = c⁻¹ • c • μ.map Ψ := (inv_smul_smul₀ hc0 _).symm
      _ = c⁻¹ • c • μ := by rw [hmain]
      _ = μ := inv_smul_smul₀ hc0 _

end UnipotentBijection

open UnipotentBijection in
/-- **Change of variables for triangular maps.** -/
theorem unipotentBijection : UnipotentBijectionStatement.{s, l} := by
  intro F _ _ _ _ V _ _ _ _ _ _ _ μ _ W r h0 hr hanti A hA hAinj Φ hΦm hΦ
  let T : V ≃ₗ[F] V := LinearEquiv.ofInjectiveEndo A hAinj
  have hTA : ∀ v, T v = A v := fun v => rfl
  -- `T⁻¹` preserves every `W i`
  have hTinv : ∀ i, ∀ v ∈ W i, T.symm v ∈ W i := by
    intro i v hv
    have hinj : Function.Injective (A.restrict (hA i)) := by
      intro x y hxy
      apply Subtype.ext
      apply hAinj
      have := congrArg Subtype.val hxy
      simpa [LinearMap.restrict_apply] using this
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
    have hu' : A u = v := congrArg Subtype.val hu
    have hTu : T.symm v = u := by rw [← hu', ← hTA, T.symm_apply_apply]
    rw [hTu]
    exact u.2
  let Ψ : V → V := fun y => T.symm (Φ y)
  have hΨ : ∀ i y, ∀ w ∈ W i, Ψ (y + w) - Ψ y - w ∈ W (i + 1) := by
    intro i y w hw
    have h := hTinv (i + 1) _ (hΦ i y w hw)
    have e : T.symm (Φ (y + w) - Φ y - A w) = Ψ (y + w) - Ψ y - w := by
      simp only [Ψ, map_sub]
      rw [← hTA, T.symm_apply_apply]
    rwa [e] at h
  have hTc : Continuous T := continuous_of_linearMap' T.toLinearMap
  have hTsc : Continuous T.symm := continuous_of_linearMap' T.symm.toLinearMap
  have hΨm : Measurable Ψ := hTsc.measurable.comp hΦm
  have hΦeq : Φ = T ∘ Ψ := funext fun y => (T.apply_symm_apply (Φ y)).symm
  refine ⟨?_, ?_⟩
  · rw [hΦeq]
    exact T.bijective.comp
      ⟨injective_of_triangular W r h0 hr Ψ hΨ, surjective_of_triangular W r h0 hr Ψ hΨ⟩
  · have hmp := measurePreserving_of_triangular F r μ W h0 hr hanti Ψ hΨm hΨ
    rw [hΦeq, ← Measure.map_map hTc.measurable hΨm, hmp.map_eq, map_linearEquiv_addHaar μ T,
      ENNReal.smul_def]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
      HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F,
      LinearEquiv.coe_det]
    rfl

end Langlands.Endoscopy.Weighted
