import Langlands.Representation.RealReductive.CartanSplitTangentSpan
import Langlands.Representation.RealReductive.ProductChartInverse

/-! # Local compact-split-compact coordinates at a regular split element -/

noncomputable section

open Filter Langlands.LinearLieGroup
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- In exponential coordinates about a regular split element, compact-split-compact
factorization has locally analytic choices of the three Lie algebra variables. -/
def CartanSplitLocalCoordinatesStatement : Prop :=
  ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, α H ≠ 0) →
      ∃ (l r : R.lieAlgebra → R.realKAlgebra) (b : R.lieAlgebra → P.splitPart),
        AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ r 0 ∧ AnalyticAt ℝ b 0 ∧
        l 0 = 0 ∧ r 0 = 0 ∧ b 0 = 0 ∧
        ∀ᶠ X in 𝓝 (0 : R.lieAlgebra),
          (P.splitPartExp H : G) * R.exp X =
            R.exp (l X) * (P.splitPartExp (H + b X) : G) * R.exp (r X)

set_option maxHeartbeats 800000 in
theorem cartanSplitLocalCoordinates : CartanSplitLocalCoordinatesStatement (R := R) := by
  intro P hmin H hH
  let a : G := P.splitPartExp H
  let k := R.realKAlgebra.toSubmodule
  let D := (R.adjoint a⁻¹).toLinearMap
  let V := k × P.splitPart × k
  let left : V →ₗ[ℝ] R.lieAlgebra :=
    (D.comp k.subtype).comp (LinearMap.fst ℝ k (P.splitPart × k))
  let split : V →ₗ[ℝ] R.lieAlgebra :=
    P.splitLieMap.comp ((LinearMap.fst ℝ P.splitPart k).comp (LinearMap.snd ℝ k _))
  let right : V →ₗ[ℝ] R.lieAlgebra :=
    k.subtype.comp ((LinearMap.snd ℝ P.splitPart k).comp (LinearMap.snd ℝ k _))
  let addParts := left + split + right
  have hsurj : Function.Surjective addParts := by
    intro X
    have hX : X ∈ (k.map D ⊔ LinearMap.range P.splitLieMap) ⊔ k :=
      (cartanSplitTangentSpan P hmin H hH).symm ▸ Submodule.mem_top
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨Y₁, hY₁, Y₂, ⟨T, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hY
    obtain ⟨U, hU, rfl⟩ := Submodule.mem_map.mp hY₁
    exact ⟨(⟨U, hU⟩, T, ⟨Z, hZ⟩), rfl⟩
  obtain ⟨s, hs⟩ := addParts.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let i := R.lieAlgebra.toSubmodule.subtypeL
  let L := (i.toLinearMap.comp (left.comp s)).toContinuousLinearMap
  let B := (i.toLinearMap.comp (split.comp s)).toContinuousLinearMap
  let J := (i.toLinearMap.comp (right.comp s)).toContinuousLinearMap
  let product (X : R.lieAlgebra) : 𝔸 :=
    NormedSpace.exp (L X) * NormedSpace.exp (B X) * NormedSpace.exp (J X)
  have hp0 : product 0 = 1 := by simp [product]
  have hpA : AnalyticAt ℝ product 0 :=
    (((NormedSpace.exp_analytic (𝕂 := ℝ) (L 0)).comp (L.analyticAt 0)).mul
      ((NormedSpace.exp_analytic (𝕂 := ℝ) (B 0)).comp (B.analyticAt 0))).mul
      ((NormedSpace.exp_analytic (𝕂 := ℝ) (J 0)).comp (J.analyticAt 0))
  have hdexp (A : R.lieAlgebra →L[ℝ] 𝔸) :
      HasFDerivAt (fun X => NormedSpace.exp (A X)) A 0 := by
    have hd : HasFDerivAt NormedSpace.exp (1 : 𝔸 →L[ℝ] 𝔸) (A 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)
    exact (hd.comp 0 A.hasFDerivAt).congr_fderiv (by ext X; rfl)
  have hpd : HasFDerivAt product i 0 := by
    refine (((hdexp L).mul' (hdexp B)).mul' (hdexp J)).congr_fderiv ?_
    ext X
    have hsum : L X + B X + J X = (X : 𝔸) :=
      congrArg Subtype.val (LinearMap.congr_fun hs X)
    change _ = (X : 𝔸)
    simp only [Pi.mul_apply, map_zero, NormedSpace.exp_zero, MulOpposite.op_one, one_mul,
      add_apply, one_smul]
    calc
      _ = L X + B X + J X := by abel
      _ = _ := hsum
  let log := (expPartialHomeomorph 𝔸).symm
  let Φ (X : R.lieAlgebra) : R.lieAlgebra :=
    subspaceProj R.lieAlgebra.toSubmodule (log (product X))
  have hlogA : AnalyticAt ℝ log (product 0) := hp0.symm ▸ analyticAt_expSymm_one
  have hlogd : HasFDerivAt log (1 : 𝔸 →L[ℝ] 𝔸) (product 0) :=
    hp0.symm ▸ hasFDerivAt_expSymm_one
  have hlogProduct : AnalyticAt ℝ (fun X => log (product X)) 0 := hlogA.comp hpA
  have hΦA : AnalyticAt ℝ Φ 0 := by
    have hproj := (subspaceProj R.lieAlgebra.toSubmodule).analyticAt (log (product 0))
    exact hproj.comp (f := fun X : R.lieAlgebra => log (product X)) (x := 0) hlogProduct
  have hΦ0 : Φ 0 = 0 := by simp [Φ, log, hp0, expPartialHomeomorph_symm_one]
  have hΦd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ R.lieAlgebra) 0 :=
    ((subspaceProj R.lieAlgebra.toSubmodule).hasFDerivAt.comp 0 (hlogd.comp 0 hpd))
      |>.congr_fderiv (ContinuousLinearMap.ext fun X =>
        subspaceProj_coe R.lieAlgebra.toSubmodule X)
  obtain ⟨ψ, hψA, hψ0, hψ⟩ := exists_analyticAt_localInverse hΦA hΦ0 hΦd
  let coordinates := s.toContinuousLinearMap ∘ ψ
  have hc : AnalyticAt ℝ coordinates 0 :=
    (s.toContinuousLinearMap.analyticAt (ψ 0)).comp hψA
  have hc0 : coordinates 0 = 0 := by simp [coordinates, hψ0]
  let l (X : R.lieAlgebra) : R.realKAlgebra := (coordinates X).1
  let b (X : R.lieAlgebra) : P.splitPart := (coordinates X).2.1
  let r (X : R.lieAlgebra) : R.realKAlgebra := (coordinates X).2.2
  have hcRight : AnalyticAt ℝ (fun X => (coordinates X).2) 0 :=
    analyticAt_snd.comp hc
  refine ⟨l, r, b, analyticAt_fst.comp hc, analyticAt_snd.comp hcRight,
    analyticAt_fst.comp hcRight, ?_, ?_, ?_, ?_⟩
  · simp [l, hc0]
  · simp [r, hc0]
  · simp [b, hc0]
  let hG := R.isExpLieAlgebra
  let g (Y : R.lieAlgebra) :=
    R.exp (left (s Y)) * R.exp (split (s Y)) * R.exp (right (s Y))
  have hg (Y : R.lieAlgebra) : ((R.toUnits (g Y) : 𝔸ˣ) : 𝔸) = product Y := by
    simp only [g, map_mul, Units.val_mul, R.coe_toUnits_exp, product]
    rfl
  have hn : ∀ᶠ X in 𝓝 (0 : R.lieAlgebra), product (ψ X) ∈ hG.nhdOne := by
    have hcont := hpA.continuousAt.comp_of_eq hψA.continuousAt hψ0
    apply hcont.preimage_mem_nhds (hG.isOpen_nhdOne.mem_nhds ?_)
    rw [Function.comp_apply, hψ0, hp0]
    exact hG.one_mem_nhdOne
  filter_upwards [hψ, hn] with X hX hXn
  have he : R.exp X = g (ψ X) := by
    let z : R.toUnits.range := ⟨R.toUnits (g (ψ X)), ⟨_, rfl⟩⟩
    have hz : ((z : 𝔸ˣ) : 𝔸) ∈ hG.nhdOne := by
      change ((R.toUnits (g (ψ X)) : 𝔸ˣ) : 𝔸) ∈ hG.nhdOne
      rwa [hg]
    have hm := hG.symm_mem_lie hz
    change log ((R.toUnits (g (ψ X)) : 𝔸ˣ) : 𝔸) ∈ R.lieAlgebra.toSubmodule at hm
    rw [hg] at hm
    have hf := congrArg Subtype.val hX
    change (subspaceProj R.lieAlgebra.toSubmodule (log (product (ψ X))) : 𝔸) = X at hf
    rw [subspaceProj_of_mem hm] at hf
    apply R.toUnits_injective
    apply Units.ext
    rw [R.coe_toUnits_exp, hg, ← hG.exp_symm hXn, hf]
  rw [he]
  change a * (R.exp (R.adjoint a⁻¹ (l X)) * R.exp (P.splitLieMap (b X)) * R.exp (r X)) =
    R.exp (l X) * (P.splitPartExp (H + b X) : G) * R.exp (r X)
  rw [R.exp_adjoint_eq, inv_inv, P.splitPartExp_add, Subgroup.coe_mul,
    P.coe_splitPartExp (b X)]
  simp [a, ParabolicPair.splitLieMap, mul_assoc]
  rfl

end Langlands.RealReductive.ParabolicPair
