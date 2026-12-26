import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalCell
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # Smooth local coordinates adapted to parabolic induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Filter Function Set _root_.Topology
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "𝔤" => R.lieAlgebra
local notation "valG" => (fun g : G => ((R.toUnits g : 𝔸ˣ) : 𝔸))

private theorem inverse_for_product (F : 𝔤 → G) (hF : F 0 = 1)
    (hs : ContDiffAt ℝ ∞ (valG ∘ F) 0)
    (hd : HasFDerivAt (valG ∘ F) R.lieAlgebra.toSubmodule.subtypeL 0) :
    ∃ T : 𝔸 → 𝔤, T 1 = 0 ∧ ContDiffAt ℝ ∞ T 1 ∧ ∀ᶠ g in 𝓝 (1 : G), F (T (valG g)) = g := by
  let p := subspaceProj R.lieAlgebra.toSubmodule
  let L := p ∘ (expPartialHomeomorph 𝔸).symm
  have hL : ContDiffAt ℝ ∞ L 1 := p.contDiff.contDiffAt.comp _
    ((contDiffOn_expPartialHomeomorph_symm 𝔸).contDiffAt
      ((expPartialHomeomorph 𝔸).open_target.mem_nhds (one_mem_expPartialHomeomorph_target 𝔸)))
  have hL1 : L 1 = 0 := by simp [L, expPartialHomeomorph_symm_one]
  have heq (g : G) : R.expChart 1 g = L (valG g) := by
    change p ((expPartialHomeomorph 𝔸).symm (((((R.toUnits.rangeRestrict 1)⁻¹ *
      R.toUnits.rangeRestrict g : R.toUnits.range) : 𝔸ˣ) : 𝔸))) = _
    rw [map_one, inv_one, one_mul]
    rfl
  let H := L ∘ (valG ∘ F)
  have h0 : (valG ∘ F) 0 = 1 := by simp [hF]
  have hH0 : H 0 = 0 := by rw [show H 0 = L ((valG ∘ F) 0) from rfl, h0, hL1]
  have hH : ContDiffAt ℝ ∞ H 0 := (show ContDiffAt ℝ ∞ L ((valG ∘ F) 0) by
    rw [h0]; exact hL).comp _ hs
  have hdH : HasFDerivAt H ((ContinuousLinearEquiv.refl ℝ 𝔤).toContinuousLinearMap) 0 := by
    have hlog := hasFDerivAt_expSymm_one (𝔸 := 𝔸)
    rw [← h0] at hlog
    refine ((p.hasFDerivAt.comp _ hlog).comp _ hd).congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
    exact subspaceProj_coe R.lieAlgebra.toSubmodule X
  let e := hH.toOpenPartialHomeomorph H hdH (by simp)
  have he0 : (0 : 𝔤) ∈ e.source := hH.mem_toOpenPartialHomeomorph_source _ _
  have hT0 : (0 : 𝔤) ∈ e.target := hH0 ▸ (show H 0 ∈ e.target from e.map_source he0)
  have hinv : ContDiffAt ℝ ∞ e.symm (L 1) := by
    rw [hL1, ← hH0]
    exact hH.to_localInverse hdH (by simp)
  let T := e.symm ∘ L
  have hT : ContDiffAt ℝ ∞ T 1 := hinv.comp _ hL
  have hT1 : T 1 = 0 := by
    exact (congrArg e.symm (hL1.trans hH0.symm)).trans (e.left_inv he0)
  refine ⟨T, hT1, hT, ?_⟩
  have hval : Continuous valG := Units.continuous_val.comp R.isEmbedding.continuous
  have ht : Tendsto valG (𝓝 1) (𝓝 1) := by simpa using hval.tendsto 1
  have hFcont : ContinuousAt F 0 :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuousAt_iff.2 hs.continuousAt
  have hsrc := (R.expChart 1).open_source.mem_nhds
    (show (1 : G) ∈ (R.expChart 1).source from R.expChartedSpace.mem_chart_source 1)
  have htn : Tendsto T (𝓝 1) (𝓝 0) := hT1 ▸ hT.continuousAt
  have hfn : Tendsto F (𝓝 0) (𝓝 1) := hF ▸ hFcont
  have hln : Tendsto L (𝓝 1) (𝓝 0) := hL1 ▸ hL.continuousAt
  filter_upwards [hsrc, (hfn.comp (htn.comp ht)).eventually hsrc,
    (hln.comp ht).eventually (e.open_target.mem_nhds hT0)] with g hg hfg hlg
  apply (R.expChart 1).injOn hfg hg
  rw [heq, heq]
  exact e.right_inv hlg

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "W" => (P.oppositePair.nilradical × P.zeroLevi.lieAlgebra × P.splitPart × P.nilradical)

private theorem tangent_splitting :
    ∃ A : 𝔤 →L[ℝ] W, ∀ X : 𝔤, ((A X).1 : 𝔸) + (A X).2.1 + (A X).2.2.1 + (A X).2.2.2 = X := by
  let L : W →ₗ[ℝ] 𝔸 :=
    { toFun := fun z => (z.1 : 𝔸) + z.2.1 + z.2.2.1 + z.2.2.2
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add] }
  have h : R.lieAlgebra.toSubmodule ≤ LinearMap.range L := by
    intro X hX
    rw [← P.oppositeNilradical_sup_parabolicSubalgebra.1, P.parabolicSubalgebra_eq] at hX
    obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨z, hz, n, hn, rfl⟩ := Submodule.mem_sup.mp hy
    let Z : P.leviLie := ⟨z,hz⟩
    refine ⟨(⟨b,hb⟩, ⟨_, P.sub_splitCoord_mem_zeroLevi Z⟩, P.splitCoord (P.leviExp Z), ⟨n,hn⟩), ?_⟩
    change b + (z - (P.splitCoord (P.leviExp Z) : 𝔸)) + (P.splitCoord (P.leviExp Z) : 𝔸) + n = _
    abel
  obtain ⟨A, hA⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let i := Submodule.inclusion h
  refine ⟨(A.comp i).toContinuousLinearMap, fun X => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hA (i X))

private theorem exp_linear_zero (A : 𝔤 →L[ℝ] 𝔸) :
    HasFDerivAt (fun X => NormedSpace.exp (A X)) A 0 := by
  have h : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (A 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
  exact (h.comp _ A.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- A smooth choice of four exponential coordinates around the identity. -/
theorem exists_local_opposite_coordinates :
    ∃ T : 𝔸 → W, T 1 = 0 ∧ ContDiffAt ℝ ∞ T 1 ∧
      ∀ᶠ g in 𝓝 (1 : G), let z := T (valG g);
        (P.oppositePair.nilradicalExpHomeomorph z.1 : G) *
          ((P.zeroLevi.exp z.2.1 : G) * R.exp ⟨z.2.2.1, P.splitPart_le z.2.2.1.2⟩ *
            (P.nilradicalExpHomeomorph z.2.2.2 : G)) = g := by
  obtain ⟨A, hA⟩ := P.tangent_splitting
  let A₁ := (ContinuousLinearMap.snd ℝ _ _).comp A
  let A₂ := (ContinuousLinearMap.snd ℝ _ _).comp A₁
  let B : 𝔤 →L[ℝ] 𝔸 := P.oppositePair.nilradical.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp A)
  let M : 𝔤 →L[ℝ] 𝔸 := P.zeroLevi.lieAlgebra.toSubmodule.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp A₁)
  let D : 𝔤 →L[ℝ] 𝔸 := P.splitPart.subtypeL.comp ((ContinuousLinearMap.fst ℝ _ _).comp A₂)
  let N : 𝔤 →L[ℝ] 𝔸 := P.nilradical.subtypeL.comp ((ContinuousLinearMap.snd ℝ _ _).comp A₂)
  let F (X : 𝔤) : G := (P.oppositePair.nilradicalExpHomeomorph (A X).1 : G) *
      ((P.zeroLevi.exp (A X).2.1 : G) * R.exp ⟨(A X).2.2.1, P.splitPart_le (A X).2.2.1.2⟩ *
        (P.nilradicalExpHomeomorph (A X).2.2.2 : G))
  have hF : valG ∘ F = fun X => NormedSpace.exp (B X) *
      (NormedSpace.exp (M X) * NormedSpace.exp (D X) * NormedSpace.exp (N X)) := by
    funext X
    simp only [Function.comp_apply, F, map_mul, Units.val_mul, ← P.zeroLevi_toUnits_apply,
      RealReductiveGroup.toUnits_exp, toUnits_nilradicalExpHomeomorph, coe_expUnit]
    rfl
  have h0 : F 0 = 1 := by
    apply R.toUnits_injective
    apply Units.ext
    change (valG ∘ F) 0 = _
    rw [hF]
    simp
  have hs : ContDiffAt ℝ ∞ (valG ∘ F) 0 := by
    rw [hF]
    have he (L : 𝔤 →L[ℝ] 𝔸) : ContDiff ℝ ∞ (fun X => NormedSpace.exp (L X)) :=
      (contDiff_exp 𝔸).comp L.contDiff
    exact ((he B).mul (((he M).mul (he D)).mul (he N))).contDiffAt
  have hd : HasFDerivAt (valG ∘ F) R.lieAlgebra.toSubmodule.subtypeL 0 := by
    rw [hF]
    refine ((exp_linear_zero B).mul' (((exp_linear_zero M).mul'
      (exp_linear_zero D)).mul' (exp_linear_zero N))).congr_fderiv
        (ContinuousLinearMap.ext fun X => ?_)
    have h : B X + M X + D X + N X = X := hA X
    simp
    exact Eq.trans (by abel) h
  obtain ⟨T,hT,hTs,hTg⟩ := inverse_for_product F h0 hs hd
  exact ⟨A ∘ T, by simp [hT], A.contDiff.contDiffAt.comp _ hTs, hTg⟩

end ParabolicPair
end Langlands.RealReductive
