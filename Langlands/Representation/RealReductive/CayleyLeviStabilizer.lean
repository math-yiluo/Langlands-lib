import Langlands.Representation.RealReductive.ConnectedSeriesIntertwiner
import Langlands.Representation.RealReductive.CayleyLeviConnectedSeries
import Langlands.Representation.RealReductive.CompactCartanTranslationSpectrum
import Langlands.Representation.RealReductive.AdjacentWallCompactSum

/-! # Compact stabilizers of regular Cayley Levi parameters -/

noncomputable section
set_option autoImplicit false
open Langlands.Algebra.HarishChandra Langlands.LinearLieGroup MeasureTheory
open scoped Classical TensorProduct ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

section Shift
variable {t : LieSubalgebra ℝ R.lieAlgebra}

/-- The real scalars for which translation along a form lands on some root hyperplane. -/
def singularCartanShifts (R : RealReductiveGroup 𝔸 G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam β : t →ₗ[ℝ] ℂ) : Set ℝ := {r | ¬ R.IsRegularParameter t (lam + r • β)}

set_option maxHeartbeats 700000 in
theorem finite_singularCartanShifts (ht : R.IsCompactCartan t) {lam β : t →ₗ[ℝ] ℂ}
    (hr : ∀ γ : t →ₗ[ℝ] ℂ, R.IsRoot t γ → γ (R.compactCartanCorootGenerator β) = 0 →
      R.rootPairing t lam γ ≠ 0) : (R.singularCartanShifts t lam β).Finite := by
  let bad (γ : t →ₗ[ℝ] ℂ) := -R.rootPairing t lam γ / R.rootPairing t β γ
  refine ((compactCartanCharacterData R t ht).2.2.1.image bad).subset ?_
  intro r h
  change ¬ ∀ γ, R.IsRoot t γ → R.rootPairing t (lam + r • β) γ ≠ 0 at h
  push Not at h
  obtain ⟨γ,hγ,he⟩ := h
  rw [← R.rootPairingLeft_apply, map_add, map_smul, smul_eq_mul,
    R.rootPairingLeft_apply, R.rootPairingLeft_apply] at he
  have hn : R.rootPairing t β γ ≠ 0 := by
    intro hz
    have hzero : γ (R.compactCartanCorootGenerator β) = 0 := by
      apply Complex.ext
      · exact (compactCartanRootNegation R t ht γ hγ).1 _
      rw [R.rootPairing_comm ht.2 β γ] at hz
      rw [compactCartanCorootGenerator, map_smul, Complex.smul_im, smul_eq_mul,
        show (γ (R.corootVector t β)).im = 0 from hz, mul_zero, Complex.zero_im]
    rw [hz,mul_zero,add_zero] at he
    exact hr γ hγ hzero he
  exact ⟨γ,hγ,(div_eq_iff hn).mpr (by linarith)⟩

end Shift

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

open private imaginary_ext from Langlands.Representation.RealReductive.CompactWallOrientation
namespace RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "Z" => rankOneRootKernel α
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)
local notation "W" => rootReflectionGroup (R.cartanSliceSubalgebra h)

private theorem wallOrbitWeight_one (a : k →ₗ[ℝ] ℂ) (z : Z) :
    wallOrbitWeight α ν(a) 1 z = a (T z) := by
  change R.cartanSliceForm h (P.splitWallParameter hh a)
    (R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] z.val)) = _
  rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul,
    P.splitWallParameter_tangent]

include hα in
set_option maxHeartbeats 1800000 in
theorem tangent_fixed_of_regular_rate {Δ : Set (k →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem k Δ)
    (hI : R.IsInnerType) {a : k →ₗ[ℝ] ℂ} (hr : IsRealCorootRegular ν(a))
    (j : R.compactWeylGroup k) (he : ∀ z : Z, discreteSeriesWeylRate ht a j (T z) = a (T z)) :
    ∀ z : Z, discreteSeriesWeylInverse ht j (T z) = T z := by
  obtain ⟨w,hw,_⟩ := P.existsUnique_wallWeylAction hh ht hΔ hI hr j
  have hwt : wallOrbitWeight α ν(a) w = wallOrbitWeight α ν(a) 1 := by
    ext1 z
    rw [← IsWallWeylAction.tangent P hh ht hw, he, P.wallOrbitWeight_one]
  have hw' := (P.wallOrbitWeight_eq_iff hα ν(a) hh
    (hr.injective (R.isSplitCartan_cartanSliceSubalgebra h hh.1)) 1 w).mp hwt
  intro z
  apply imaginary_ext
  intro b _
  apply congrArg Complex.im
  change discreteSeriesWeylRate ht b j (T z) = b (T z)
  rw [IsWallWeylAction.tangent P hh ht hw]
  rcases hw' with h1|h1
  · rw [h1, P.wallOrbitWeight_one]
  · rw [h1, P.wallOrbitWeight_partner hα, P.wallOrbitWeight_one]

variable (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
  (hb : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (hl : R.IsHarishChandraParameter (P.inverseCayleyCartan hh.1) lam)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => P.wallLeviForm hh Q hQ
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ
local notation "J" => P.wallLeviTangent hh hα ht Q hQ
local notation "D" => P.wallLeviWeylMap hh hα ht Q hQ
local notation "Δ" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))

include ha hg hl hα in
set_option maxHeartbeats 2000000 in
theorem wallLeviWeylMap_eq_self [ConnectedSpace G] [Fintype (R.compactWeylGroup k)]
    (hr : Q.zeroLevi.IsRegularParameter B (L lam)) (j : R.compactWeylGroup k)
    (hj : j ∈ P.wallNormalFiber hh ht β) (he : ∀ x : B, L lam (D j x) = L lam x) :
    ∀ x : B, D j x = x := by
  have hβ := IsPositiveSystem.isRoot R k ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hf := finite_singularCartanShifts ht (lam := lam) (β := β) (by
    rw [hg]
    exact (P.isRegularParameter_wallLeviForm_iff hh hα ht Q hQ).mp hr)
  obtain ⟨r,hr'⟩ := Infinite.exists_notMem_finset hf.toFinset
  let a := lam + r • β
  have hreg : R.IsRegularParameter k a := by
    by_contra h
    exact hr' (hf.mem_toFinset.mpr h)
  have hi (X : k) : (a X).re = 0 := by
    simp only [a, LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, Complex.smul_re,
      IsHarishChandraParameter.re_eq_zero R ht hl, (compactCartanRootNegation R k ht β hβ).1,
      smul_zero, add_zero]
  have hz (z : Z) : β (T z) = 0 := by
    rw [P.eq_inverseCayleyRoot_of_generator hh ht hβ hg,
      P.inverseCayleyRoot_apply hh.1 _ z.val 0 (by rw [zero_smul, add_zero]; rfl)]
    simp
  have ea (x : B) : a (J x) = L lam x := by
    rw [P.wallLeviForm_apply hh hα ht Q hQ]
    change (lam + r • β) (T (A x)) = _
    rw [LinearMap.add_apply, LinearMap.smul_apply, hz, smul_zero, add_zero]
  have hfix := P.tangent_fixed_of_regular_rate hh hα ht ha R.isInnerType_of_connectedSpace
    ((P.splitWallParameter_coroots hh ht).regular ht hreg hi) j (by
      intro z
      obtain ⟨x,rfl⟩ := (A).surjective z
      change a (discreteSeriesWeylInverse ht j (J x)) = a (J x)
      rw [← P.wallLeviTangent_weylMap hh hα ht Q hQ hg hβ hj, ea, ea, he])
  intro x
  apply P.wallLeviTangent_injective hh hα ht Q hQ
  rw [P.wallLeviTangent_weylMap hh hα ht Q hQ hg hβ hj]
  exact hfix (A x)

local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => P.wallLeviExtension hh ht Q hQ
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ

include hα ha hg hb hl in
set_option maxHeartbeats 1800000 in
theorem mem_wallLeviExtension_of_fixesCartanParameter [ConnectedSpace G]
    (hr : Q.zeroLevi.IsRegularParameter B (L lam)) (m : M) (hm : m ∈ Q.zeroLevi.maximalCompact)
    (hf : Q.zeroLevi.FixesCartanParameter B (L lam) m) : m ∈ U := by
  have hc : Q.zeroLevi.conjSubalgebra m B = B := by
    apply conjSubalgebra_eq_of_mapsTo
    intro X hX
    obtain ⟨Y,hY,_⟩ := hf ⟨X,hX⟩
    change Q.zeroLevi.adjoint m X ∈ B
    rw [hY]
    exact Y.property
  let d := (Q.zeroLevi.cartanConjLieEquiv hc).toLinearEquiv.toLinearMap
  have hd (x : B) : Q.zeroLevi.adjoint m x = (d x : Q.zeroLevi.lieAlgebra) :=
    (Q.zeroLevi.coe_cartanConjLieEquiv hc x).symm
  have he (x : B) : L lam (d x) = L lam x := by
    obtain ⟨y,hy,hy'⟩ := hf x
    rw [show d x = y from Subtype.ext ((hd x).symm.trans hy), hy']
  let : Finite (R.compactWeylGroup k) := R.finite_compactWeylGroup (compactCartanExponential R) ht
  let : Fintype (R.compactWeylGroup k) := Fintype.ofFinite _
  have hd' := (P.mem_wallLeviActions_iff hh hα ht Q hQ ha hg hb d).mpr ⟨m,hm,hd⟩
  obtain ⟨j,hj,hjd⟩ := Finset.mem_image.mp hd'
  have hfix := P.wallLeviWeylMap_eq_self hh hα ht Q hQ ha hg hl hr j hj (hjd.symm ▸ he)
  apply P.mem_wallLeviExtension_of_fixes hh hα ht Q hQ ha hg hb m
  intro x
  rw [hd, ← hjd, hfix]

include hα ha hg hb hl in
set_option maxHeartbeats 1600000 in
theorem wallLeviConnectedSeries_intertwiner_eq_zero [ConnectedSpace G]
    {μ : Measure Q.zeroLevi.identityComponent.zeroGroup} {σ : HilbertRepresentation.{v,w} H}
    (hσ : Q.zeroLevi.identityComponent.IsDiscreteSeriesOfParameter
      (Q.zeroLevi.identityComponentCartanSubalgebra B) (P.wallLeviConnectedParameter hh Q hQ lam) μ σ)
    (g : M) (hg' : g ∉ U) (T₀ : σ.Space →L[ℂ] σ.Space)
    (hT : ∀ (x : H) y, T₀ (σ.action x y) = σ.action (MulAut.conjNormal g x) (T₀ y)) :
    T₀ = 0 := by
  have h₀ := Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
  have hr := (Q.zeroLevi.isRegularParameter_identityComponentCartanFormEquiv_iff hB.1
    (L lam)).mp hσ.2.2.1
  exact intertwiner_eq_zero_of_fixesCartanParameter_mem hB h₀ hσ
    (P.connectedComponent_le_wallLeviExtension hh ht Q hQ)
    (P.mem_wallLeviExtension_of_fixesCartanParameter hh hα ht Q hQ ha hg hb hl hr) g hg' T₀ hT

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
