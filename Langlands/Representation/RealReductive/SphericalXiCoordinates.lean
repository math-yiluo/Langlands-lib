import Langlands.Representation.RealReductive.PositiveCartanChamber
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.SphericalFunctionProduct

/-! # Independence of the Iwasawa coordinates of the elementary spherical function -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory
open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private adjoint_mem_pSpace trace_max_conditions from
  Langlands.Representation.RealReductive.PositiveCartanChamber
open private mem_of_centralizes_maximalAbelian daggerLie_mem_adEigenspace daggerLie_daggerLie from
  Langlands.Representation.RealReductive.IwasawaLieAlgebra
open private nilpotentAd from Langlands.Representation.RealReductive.SphericalFunction

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem exists_adjoint_direction_max (d e : R.IwasawaCoordinates) :
    ∃ k : R.maximalCompact,
      let T := R.adjoint (k : G) (d.direction : R.lieAlgebra)
      ⁅T, (e.direction : R.lieAlgebra)⁆ = 0 ∧
        ∀ (Y : R.lieAlgebra) (a b : ℝ), Y ≠ 0 →
          ⁅T, Y⁆ = a • Y → ⁅(e.direction : R.lieAlgebra), Y⁆ = b • Y → 0 < b → 0 ≤ a := by
  let X : R.lieAlgebra := d.direction
  let D : R.lieAlgebra := e.direction
  let F (k : R.maximalCompact) := involutionTraceForm R.dagger
    (R.adjoint (k : G) X : R.lieAlgebra) D
  have hU : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
    R.isClosedEmbedding.continuous.comp continuous_subtype_val
  have hco : Continuous (fun k : R.maximalCompact =>
      ((R.adjoint (k : G) X : R.lieAlgebra) : 𝔸)) := by
    simp only [R.coe_adjoint_apply]
    exact ((Units.continuous_val.comp hU).mul continuous_const).mul
      (Units.continuous_val.comp hU.inv)
  have hF : Continuous F :=
    (((involutionTraceForm R.dagger).flip (D : 𝔸)).continuous_of_finiteDimensional).comp hco
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set R.maximalCompact).Nonempty) hF.continuousOn
  let T := R.adjoint (k : G) X
  have hT : T ∈ R.pSpace := adjoint_mem_pSpace R k (d.isMaximalAbelian.prop.1 d.direction.property)
  have hD : D ∈ R.pSpace := e.isMaximalAbelian.prop.1 e.direction.property
  refine ⟨k, trace_max_conditions R T D hT hD ?_⟩
  intro j
  have hmax : F (j * k) ≤ F k := hk (show j * k ∈ Set.univ from trivial)
  simpa only [F, T, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hmax

private theorem exists_iwasawa_compact_conjugator (d e : R.IwasawaCoordinates) :
    ∃ k : R.maximalCompact,
      let A := R.adjoint (k : G)
      d.split.toSubmodule.map A.toLinearMap = e.split.toSubmodule ∧
        (R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)).map A.toLinearMap =
          R.iwasawaNilpotentSpace (e.direction : R.lieAlgebra) := by
  obtain ⟨k, hTD, hroots⟩ := exists_adjoint_direction_max d e
  let A := R.adjoint (k : G)
  let X : R.lieAlgebra := d.direction
  let D : R.lieAlgebra := e.direction
  let T := A X
  let N := R.iwasawaNilpotentSpace X
  let M := R.iwasawaNilpotentSpace D
  have hA (Y Z : R.lieAlgebra) : A ⁅Y, Z⁆ = ⁅A Y, A Z⁆ :=
    R.maximalCompactAdjoint_lie k Y Z
  have hAp {Y : R.lieAlgebra} (hY : Y ∈ R.pSpace) : A Y ∈ R.pSpace :=
    adjoint_mem_pSpace R k hY
  have hAinvp {Y : R.lieAlgebra} (hY : Y ∈ R.pSpace) : A.symm Y ∈ R.pSpace := by
    have he : A.symm Y = R.adjoint ((k⁻¹ : R.maximalCompact) : G) Y := by
      change ((R.adjoint (k : G))⁻¹) Y = _
      rw [Subgroup.coe_inv, map_inv]
    rw [he]
    exact adjoint_mem_pSpace R k⁻¹ hY
  have hD : D ∈ R.pSpace := e.isMaximalAbelian.prop.1 e.direction.property
  have hT : T ∈ R.pSpace := hAp (d.isMaximalAbelian.prop.1 d.direction.property)
  have hback {Y : R.lieAlgebra} (hY : Y ∈ R.pSpace) (hTY : ⁅T, Y⁆ = 0) :
      A.symm Y ∈ d.split := by
    apply mem_of_centralizes_maximalAbelian R d.isMaximalAbelian (hAinvp hY)
    apply (d.isRegular _).mp
    apply A.injective
    rw [hA, A.apply_symm_apply, A.map_zero]
    exact hTY
  have hD₁ : A.symm D ∈ d.split := hback hD hTD
  have hfor {Y : R.lieAlgebra} (hY : Y ∈ d.split) : A Y ∈ e.split := by
    apply mem_of_centralizes_maximalAbelian R e.isMaximalAbelian
      (hAp (d.isMaximalAbelian.prop.1 hY))
    apply (e.isRegular _).mp
    have hc : ⁅A.symm D, Y⁆ = 0 :=
      congrArg Subtype.val (d.isMaximalAbelian.prop.2.trivial ⟨_, hD₁⟩ ⟨_, hY⟩)
    simpa only [hA, A.apply_symm_apply, A.map_zero] using congrArg A hc
  have hT₂ : T ∈ e.split := hfor d.direction.property
  refine ⟨k, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨Y, hY, rfl⟩
      exact hfor hY
    · intro Y hY
      have hc : ⁅T, Y⁆ = 0 :=
        congrArg Subtype.val (e.isMaximalAbelian.prop.2.trivial ⟨_, hT₂⟩ ⟨_, hY⟩)
      exact ⟨A.symm Y, hback (e.isMaximalAbelian.prop.1 hY) hc, A.apply_symm_apply Y⟩
  · have hbasis {V W : Submodule ℝ R.lieAlgebra} {ι : Type} (b : Module.Basis ι ℝ V)
        (L : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hb : ∀ i, L (b i : R.lieAlgebra) ∈ W) :
        ∀ Y : V, L (Y : R.lieAlgebra) ∈ W := by
      have hle : (⊤ : Submodule ℝ V) ≤ W.comap (L.comp V.subtype) := by
        rw [← b.span_eq]
        exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
      exact fun Y => hle (show Y ∈ (⊤ : Submodule ℝ V) from trivial)
    obtain ⟨_, b, α, hα, hαbr, -⟩ := d.positiveRootBasis
    obtain ⟨_, c, β, hβ, hβbr, -⟩ := e.positiveRootBasis
    have hposmem {H Y : R.lieAlgebra} {a : ℝ} (ha : 0 < a) (hY : ⁅H, Y⁆ = a • Y) :
        Y ∈ R.iwasawaNilpotentSpace H :=
      (le_iSup (fun t : {t : ℝ // 0 < t} => (LieAlgebra.ad ℝ R.lieAlgebra H).eigenspace t.val)
        ⟨a, ha⟩) (Module.End.mem_eigenspace_iff.mpr hY)
    apply le_antisymm
    · have hmem := hbasis (W := M) b A.toLinearMap (fun i => by
        let Y := A (b i : R.lieAlgebra)
        let a := α i d.direction
        let bval := α i ⟨A.symm D, hD₁⟩
        have hY : Y ≠ 0 := fun hy => b.ne_zero i (Subtype.ext (A.injective (hy.trans A.map_zero.symm)))
        have ha : ⁅T, Y⁆ = a • Y := by
          simpa only [hA, A.map_smul] using congrArg A (hαbr i d.direction)
        have hb : ⁅D, Y⁆ = bval • Y := by
          simpa only [hA, A.apply_symm_apply, A.map_smul] using
            congrArg A (hαbr i ⟨A.symm D, hD₁⟩)
        have hbpos : 0 < bval := by
          by_contra! hle
          rcases hle.lt_or_eq with hneg | heq
          · have hYa := Module.End.mem_eigenspace_iff.mp
              (daggerLie_mem_adEigenspace R hT (Module.End.mem_eigenspace_iff.mpr ha))
            have hYb := Module.End.mem_eigenspace_iff.mp
              (daggerLie_mem_adEigenspace R hD (Module.End.mem_eigenspace_iff.mpr hb))
            have hYne : R.daggerLie Y ≠ 0 := by
              intro h
              apply hY
              rw [← daggerLie_daggerLie R Y, h, map_zero]
            have hn := hroots (R.daggerLie Y) (-a) (-bval) hYne hYa hYb (neg_pos.mpr hneg)
            exact (not_le_of_gt (hα i)) (neg_nonneg.mp hn)
          · have hc := (e.isRegular Y).mp (by simpa only [heq, zero_smul] using hb)
            have hz := ha.symm.trans (hc ⟨T, hT₂⟩)
            exact (smul_ne_zero (ne_of_gt (hα i)) hY) hz
        exact hposmem hbpos hb)
      rintro _ ⟨Y, hY, rfl⟩
      exact hmem ⟨Y, hY⟩
    · have hmem := hbasis (W := N) c A.symm.toLinearMap (fun i => by
        let Y : R.lieAlgebra := c i
        let a := β i ⟨T, hT₂⟩
        have hY : Y ≠ 0 := fun hy => c.ne_zero i (Subtype.ext hy)
        have ha : ⁅T, Y⁆ = a • Y := hβbr i ⟨T, hT₂⟩
        have hb : ⁅D, Y⁆ = β i e.direction • Y := hβbr i e.direction
        have hanonneg : 0 ≤ a := hroots Y a _ hY ha hb (hβ i)
        have hX : ⁅X, A.symm Y⁆ = a • A.symm Y := by
          apply A.injective
          simpa only [hA, A.apply_symm_apply, A.map_smul] using ha
        have hapos : 0 < a := hanonneg.lt_of_ne (fun heq => by
          have hc := (d.isRegular (A.symm Y)).mp (by simpa only [← heq, zero_smul] using hX)
          have hz := congrArg A (hc ⟨A.symm D, hD₁⟩)
          have hz' : ⁅D, Y⁆ = 0 := by
            simpa only [hA, A.apply_symm_apply, A.map_zero] using hz
          exact smul_ne_zero (ne_of_gt (hβ i)) hY (hb.symm.trans hz'))
        exact hposmem hapos hX)
      intro Y hY
      exact ⟨A.symm Y, hmem ⟨Y, hY⟩, A.apply_symm_apply Y⟩

local notation "K" => R.maximalCompact

private local instance : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
private local instance : MeasurableSpace K := borel K
private local instance : BorelSpace K := ⟨rfl⟩

/-- The elementary spherical function at spectral parameter zero is independent of the
Iwasawa coordinates for the fixed maximal compact subgroup. -/
theorem sphericalXi_eq_of_iwasawaCoordinates (d e : R.IwasawaCoordinates) (g : G) :
    sphericalXi d g = sphericalXi e g := by
  obtain ⟨k, hs, hn⟩ := exists_iwasawa_compact_conjugator d e
  let A := R.adjoint (k : G)
  let AS := A.ofSubmodules _ _ hs
  let AN := A.ofSubmodules _ _ hn
  have hrho (X : d.split) : e.rho (AS X) = d.rho X := by
    have hc : AN.conj (nilpotentAd d X) = nilpotentAd e (AS X) := by
      apply LinearMap.ext
      intro Y
      obtain ⟨Z, rfl⟩ := AN.surjective Y
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, AN.symm_apply_apply]
      apply Subtype.ext
      exact R.maximalCompactAdjoint_lie k X Z
    simp only [IwasawaCoordinates.rho, LinearMap.smul_apply, LinearMap.comp_apply,
      smul_eq_mul, ← hc, LinearMap.trace_conj']
  have hw (x : G) : e.iwasawaWeight ((k : G) * x) = d.iwasawaWeight x := by
    obtain ⟨X, Y, j, hx⟩ := d.exists_iwasawa_factors x
    have hfact : (k : G) * x = R.exp (AS X : R.lieAlgebra) * R.exp (AN Y : R.lieAlgebra) *
        ((k * j : K) : G) := by
      change (k : G) * x = R.exp (A X) * R.exp (A Y) * ((k * j : K) : G)
      rw [hx, R.exp_adjoint_eq, R.exp_adjoint_eq, Subgroup.coe_mul]
      group
    rw [IwasawaCoordinates.iwasawaWeight, IwasawaCoordinates.iwasawaWeight,
      hfact, e.projection_factors, hx, d.projection_factors, hrho]
  rw [sphericalXi_eq_integral_iwasawaWeight, sphericalXi_eq_integral_iwasawaWeight]
  calc
    _ = ∫ j : K, e.iwasawaWeight (((k * j : K) : G) * g) ∂HarishChandraSchwartz.normalizedHaar K :=
      integral_congr_ae (Filter.Eventually.of_forall fun j => by
        simpa only [Subgroup.coe_mul, mul_assoc] using (hw ((j : G) * g)).symm)
    _ = _ := integral_mul_left_eq_self (μ := HarishChandraSchwartz.normalizedHaar K)
      (fun j : K => e.iwasawaWeight ((j : G) * g)) k

end Langlands.RealReductive.RealReductiveGroup
