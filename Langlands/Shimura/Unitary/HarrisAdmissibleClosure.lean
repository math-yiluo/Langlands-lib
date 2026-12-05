import Langlands.Representation.Archimedean.AdmissibleCompactFiniteClosure
import Langlands.Representation.Archimedean.CompactSmoothFiniteDensity
import Langlands.Representation.Archimedean.LieGroupSmoothDensity
import Langlands.Representation.Archimedean.OneParameterParametrix
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Shimura.Unitary.HarrisUnitaryCompactAverage
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryGeneration
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Closure of compact-finite invariant subspaces in Harris unitary representations -/

noncomputable section

open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.LinearLieGroup FiniteVectors
open DerivativeSmoothVectors

private theorem continuous_action_of_isometries
    {G H : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (π : G →* (H →L[ℂ] H)) (hπ : ∀ v, Continuous (fun g => π g v))
    (hnorm : ∀ g v, ‖π g v‖ = ‖v‖) : IsContinuousRepresentation π := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, v⟩
  change Tendsto (fun p : G × H => π p.1 p.2) (𝓝 (g, v)) (𝓝 (π g v))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun p : G × H => ‖p.2 - v‖ + ‖π p.1 v - π g v‖)
      (𝓝 (g, v)) (𝓝 0) := by
    have hc : Continuous (fun p : G × H => ‖p.2 - v‖ + ‖π p.1 v - π g v‖) :=
      (continuous_snd.sub continuous_const).norm.add
        (((hπ v).comp continuous_fst).sub continuous_const).norm
    simpa only [sub_self, norm_zero, add_zero] using hc.tendsto (g, v)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun p => ?_) h
  calc
    _ = ‖π p.1 (p.2 - v) + (π p.1 v - π g v)‖ := by rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖π p.1 (p.2 - v)‖ + ‖π p.1 v - π g v‖ := norm_add_le _ _
    _ = _ := by rw [hnorm]

private theorem subrepresentation_admissible
    {G H : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {π : G →* (H →L[ℂ] H)} {K : Subgroup G} (hadm : Archimedean.IsAdmissible π K)
    (W : Subrepresentation (normCompactRepresentation K π)) :
    IsAdmissibleGKModule W.toRepresentation := by
  intro m τ hτ
  let f : gkIntertwiners W.toRepresentation m τ →ₗ[ℂ] intertwiners π K m τ :=
    { toFun := fun T => ⟨W.toSubmodule.subtype.comp T.val, fun k x => by
        change (T.val (τ k *ᵥ x) : H) = π (k : G) (T.val x : H)
        exact congrArg Subtype.val (T.property k x)⟩
      map_add' := fun T U => Subtype.ext (LinearMap.ext fun x => rfl)
      map_smul' := fun a T => Subtype.ext (LinearMap.ext fun x => rfl) }
  let : FiniteDimensional ℂ (intertwiners π K m τ) := hadm m τ hτ
  exact Module.Finite.of_injective f (fun T U h => Subtype.ext (LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun A : intertwiners π K m τ => A.val x) h)))

/-- In an admissible unitary representation of the Harris group, a compact-finite
subrepresentation stable under tangent derivatives has invariant closure, and it
contains every compact-finite vector of that closure. -/
def HarrisAdmissibleClosureStatement : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : HarrisUnitaryGroup n I d →* (H →L[ℂ] H)),
    let K := harrisUnitaryK n I d
    (∀ g v w, inner ℂ (π g v) (π g w) = inner ℂ v w) →
    (∀ v, Continuous fun g => π g v) →
    Archimedean.IsAdmissible π K →
    ∀ W : Subrepresentation (normCompactRepresentation K π),
      (∀ w ∈ W.toSubmodule, IsFiniteVector (normCompactRepresentation K π) w) →
      (∀ (c : ℝ → HarrisUnitaryGroup n I d) (X : HarrisUnitaryLieAlgebra n I),
        IsHarrisUnitaryTangent c X →
        ∀ w ∈ W.toSubmodule, ∃ w' ∈ W.toSubmodule, HasDerivAt (fun t => π (c t) w) w' 0) →
      (∀ g, ∀ w ∈ W.toSubmodule.topologicalClosure, π g w ∈ W.toSubmodule.topologicalClosure) ∧
      ∀ w ∈ W.toSubmodule.topologicalClosure, IsFiniteVector (normCompactRepresentation K π) w →
        w ∈ W.toSubmodule

theorem harrisAdmissibleClosure : HarrisAdmissibleClosureStatement := by
  intro n I _ _ d H _ _ _ π K hinner hπ hadm W hfin hdiff
  let G := HarrisUnitaryGroup n I d
  let A := HarrisUnitaryLieModel n I d
  let hG := isExpLieAlgebra_of_isClosed G (isClosed_harrisUnitaryGroup n I d)
  let : ChartedSpace A G := hG.chartedSpace
  let : LieGroup 𝓘(ℝ, A) ∞ G := hG.lieGroup ∞
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let : SecondCountableTopology G := secondCountableTopology_subgroup G
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp (by
    change IsCompact (harrisUnitaryK n I d : Set G)
    rw [← harrisUnitaryCompact_eq]
    exact isCompact_harrisUnitaryCompact)
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let ν : Measure K := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have hnorm (g : G) (v : H) : ‖π g v‖ = ‖v‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact congrArg (fun z : ℂ => Real.sqrt z.re) (hinner g v v)
  have hR : IsContinuousRepresentation π := continuous_action_of_isometries π hπ hnorm
  let ρ := normCompactRepresentation K π
  let M := W.toSubmodule.topologicalClosure
  have hrecover (w : H) (hw : w ∈ M) (hwfin : IsFiniteVector ρ w) : w ∈ W.toSubmodule :=
    admissibleCompactFiniteClosure K ν π W hR (subrepresentation_admissible hadm W) hfin hw hwfin
  refine ⟨?_, hrecover⟩
  have hK (k : K) (w : H) (hw : w ∈ M) : π (k : G) w ∈ M := by
    exact map_mem_closure (π (k : G)).continuous hw
      (fun _ hv => W.apply_mem_toSubmodule k hv)
  let P := M.starProjection
  let P_K : ρ.IntertwiningMap ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ P.toLinearMap
      (fun k v => Analysis.starProjection_map_of_invariant ρ (fun k => hnorm k)
        M hK k v)
  have hP (w : H) (hwfin : IsFiniteVector ρ w) : P w ∈ W.toSubmodule :=
    hrecover (P w) (M.starProjection_apply_mem _) (hwfin.map P_K)
  let D := DerivativeSmoothVectors 𝓘(ℝ, A) π
  let ev : D →L[ℂ] H := derivativeCLM 𝓘(ℝ, A) π []
  let e := (harrisUnitaryCompactComparison n I d).symm
  let j : K →ₜ* G := ⟨K.subtype, continuous_subtype_val⟩
  have hD : Dense {z : D | IsFiniteVector ρ (ev z)} := by
    exact CompactSmoothFiniteDensity.dense_finiteSmoothVectors π j ν
      (harrisUnitaryCompactMatrixRep.comp e.toMonoidHom)
      (fun v => (continuous_harrisUnitaryCompactMatrixRep v).comp e.continuous)
      (fun _ _ h => e.injective (harrisUnitaryCompactMatrixRep_injective h))
  have hS : Dense (Archimedean.smoothVectors 𝓘(ℝ, A) π : Set H) :=
    lieGroupSmoothDensity A G μ H π hπ
  have hexp (Y : A) (t : ℝ) (w : H) (hw : w ∈ M) :
      π (harrisUnitaryExp n I d (t • Y)) w ∈ M := by
    let c : ℝ → G := fun s => harrisUnitaryExp n I d (s • Y)
    have hc0 : c 0 = 1 := (isHarrisUnitaryTangent_exp Y).1
    have hcadd (s t : ℝ) : c (s + t) = c s * c t := hG.expG_add_smul Y s t
    have hcs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, A) ∞ c :=
      hG.contMDiff_expG_comp (contDiff_id.smul contDiff_const)
    let X : A := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, A) c 0 (1 : ℝ)
    let δ : D →L[ℂ] H := derivativeCLM 𝓘(ℝ, A) π [X]
    have hd (z : D) : HasDerivAt (fun s => π (c s) (ev z)) (δ z) 0 := by
      change HasDerivAt (fun s => π (c s) (toSmooth 𝓘(ℝ, A) π z : H))
        (lieDerivative 𝓘(ℝ, A) π X (toSmooth 𝓘(ℝ, A) π z)) 0
      simpa only [hc0, map_one, one_apply_eq_self] using
        OneParameterParametrix.hasDerivAt_orbit_oneParameter π hcs hcadd
          (toSmooth 𝓘(ℝ, A) π z).property 0
    have hskew {a b a' b' : H} (ha : HasDerivAt (fun s => π (c s) a) a' 0)
        (hb : HasDerivAt (fun s => π (c s) b) b' 0) :
        inner ℂ a b' + inner ℂ a' b = 0 := by
      have h := HasDerivAt.inner ℂ ha hb
      simp only [hc0, map_one, one_apply_eq_self] at h
      have he : (fun s => inner ℂ (π (c s) a) (π (c s) b)) = fun _ => inner ℂ a b :=
        funext fun s => hinner (c s) a b
      rw [he] at h
      exact h.unique (hasDerivAt_const _ _)
    have hweakFinite (z : D) (hz : IsFiniteVector ρ (ev z)) :
        inner ℂ (P (ev z)) (δ z) + inner ℂ (P (δ z)) (ev z) = 0 := by
      obtain ⟨p, hp, hp'⟩ := hdiff c _ (isHarrisUnitaryTangent_exp Y) _ (hP _ hz)
      have hpp : P p = p := M.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hp)
      have h₁ : inner ℂ (P (ev z)) p = inner ℂ (ev z) p := by
        change inner ℂ (M.starProjection (ev z)) p = _
        rw [Submodule.inner_starProjection_left_eq_right]
        exact congrArg (inner ℂ (ev z)) hpp
      have h₂ : inner ℂ p (P (ev z)) = inner ℂ p (ev z) := by
        change inner ℂ p (M.starProjection (ev z)) = _
        rw [← Submodule.inner_starProjection_left_eq_right]
        exact congrArg (fun a => inner ℂ a (ev z)) hpp
      have ha := hskew hp' (hd z)
      have hb := hskew (hd z) hp'
      have hp₀ := hskew hp' hp'
      rw [← h₁] at hb
      rw [← h₂] at ha
      rw [show inner ℂ (P (δ z)) (ev z) = inner ℂ (δ z) (P (ev z)) from
        M.inner_starProjection_left_eq_right (δ z) (ev z)]
      linear_combination ha + hb - hp₀
    have hweak (z : D) : inner ℂ (P (ev z)) (δ z) + inner ℂ (P (δ z)) (ev z) = 0 :=
      Set.EqOn.closure hweakFinite
        (((P.comp ev).continuous.inner δ.continuous).add ((P.comp δ).continuous.inner ev.continuous))
        continuous_const (hD z)
    have hcoefSmooth (v : Archimedean.smoothVectors 𝓘(ℝ, A) π) :
        inner ℂ (P (π (c t) (v : H))) (π (c t) (v : H)) = inner ℂ (P v) v := by
      let F : ℝ → ℂ := fun s => inner ℂ (P (π (c s) (v : H))) (π (c s) (v : H))
      have hzero (s : ℝ) : HasDerivAt F 0 s := by
        let z := (toSmooth 𝓘(ℝ, A) π).symm (smoothRepresentation 𝓘(ℝ, A) π (c s) v)
        have hz : ev z = π (c s) (v : H) := by
          change (toSmooth 𝓘(ℝ, A) π z : H) = _
          simp only [z, LinearEquiv.apply_symm_apply, smoothRepresentation_apply]
        have hshift : HasDerivAt (fun a => π (c a) (v : H)) (δ z) s := by
          have h : HasDerivAt (fun a => π (c a) (ev z)) (δ z) (s - s) := by
            rw [sub_self]
            exact hd z
          convert h.comp_sub_const s s using 1
          funext a
          change π (c a) (v : H) = π (c (a - s)) (ev z)
          rw [hz, ← mul_apply_eq_comp, ← map_mul, ← hcadd, sub_add_cancel]
        have hP' := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hshift
        have h := HasDerivAt.inner ℂ hP' hshift
        change HasDerivAt F
          (inner ℂ (P (π (c s) (v : H))) (δ z) + inner ℂ (P (δ z)) (π (c s) (v : H))) s at h
        rwa [← hz, hweak] at h
      have h := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
        (fun s => (hzero s).deriv) t 0
      simpa only [F, hc0, map_one, one_apply_eq_self] using h
    have hcoef : inner ℂ (P (π (c t) w)) (π (c t) w) = inner ℂ (P w) w :=
      Set.EqOn.closure (s := (Archimedean.smoothVectors 𝓘(ℝ, A) π : Set H))
        (fun v hv => hcoefSmooth ⟨v, hv⟩) ((P.comp (π (c t))).continuous.inner (π (c t)).continuous)
        (P.continuous.inner continuous_id) (hS w)
    let y := π (c t) w
    have hy : inner ℂ (P y) y = inner ℂ y y := by
      rw [show inner ℂ (P y) y = inner ℂ (P w) w from hcoef,
        show P w = w from M.starProjection_eq_self_iff.mpr hw]
      exact (hinner (c t) w w).symm
    have horth : inner ℂ (y - P y) (P y) = 0 :=
      M.starProjection_inner_eq_zero _ _ (M.starProjection_apply_mem y)
    have hzero : inner ℂ (y - P y) (y - P y) = 0 := by
      rw [inner_sub_right, horth, inner_sub_left, hy, sub_self, sub_zero]
    exact M.starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
  intro g w hw
  by_cases hn : 0 < n
  · let S : Subgroup G :=
      { carrier := {a | ∀ w ∈ M, π a w ∈ M ∧ π a⁻¹ w ∈ M}
        one_mem' := fun w hw => by simpa only [inv_one, map_one, one_apply_eq_self] using And.intro hw hw
        mul_mem' := fun {a b} ha hb w hw => by
          exact ⟨by rw [map_mul]; exact (ha _ (hb w hw).1).1,
            by rw [mul_inv_rev, map_mul]; exact (hb _ (ha w hw).2).2⟩
        inv_mem' := fun ha w hw => ⟨(ha w hw).2, by rw [inv_inv]; exact (ha w hw).1⟩ }
    have hKS : harrisUnitaryCompact n I d ≤ S := by
      rw [harrisUnitaryCompact_eq]
      exact fun k hk w hw => ⟨hK ⟨k, hk⟩ w hw, hK ⟨k, hk⟩⁻¹ w hw⟩
    have hexpS (Y : A) : harrisUnitaryExp n I d Y ∈ S := by
      intro w hw
      have hneg : (harrisUnitaryExp n I d Y)⁻¹ = harrisUnitaryExp n I d ((-1 : ℝ) • Y) := by
        rw [neg_smul, one_smul]
        exact (hG.expG_neg Y).symm
      exact ⟨by simpa only [one_smul] using hexp Y 1 w hw, hneg ▸ hexp Y (-1) w hw⟩
    have htop := harrisUnitaryGroup_eq_top_of_compact_exp hn S hKS hexpS
    have hg : g ∈ S := htop ▸ Subgroup.mem_top g
    exact (hg w hw).1
  · have hn0 : n = 0 := by omega
    have hg : g = 1 := by
      subst n
      exact Subsingleton.elim _ _
    simpa only [hg, map_one, one_apply_eq_self] using hw

end Langlands.Shimura
