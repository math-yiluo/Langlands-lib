import Langlands.Representation.RealReductive.CompactCorootTransport
import Langlands.Representation.RealReductive.InverseCayleySliceWeights
import Langlands.Representation.RealReductive.RegularCartanOrbitProjection
import Langlands.Representation.RealReductive.RankOneSplitCoroot
import Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport

/-! # Real coroot values with at most one singular pair -/
noncomputable section
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private rootReflectionGroup_lift from Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

/-- The parameter is real on normalized coroots, and any two normalized
coroots annihilated by it agree up to sign. -/
structure HasRealCorootValuesOnePair {M : Type*} [LieRing M] [LieAlgebra ℂ M]
    {J : LieSubalgebra ℂ M} (ν : J →ₗ[ℂ] ℂ) : Prop where
  real : ∀ {α x}, IsNormalizedCoroot α x → (ν x).im = 0
  unique : ∀ {α x β y}, IsNormalizedCoroot α x → IsNormalizedCoroot β y →
    ν x = 0 → ν y = 0 → x = y ∨ x = -y

namespace HasRealCorootValuesOnePair
variable {M N : Type*} [LieRing M] [LieAlgebra ℂ M] [LieRing N] [LieAlgebra ℂ N]
  {J : LieSubalgebra ℂ M} {J' : LieSubalgebra ℂ N} {ν : J →ₗ[ℂ] ℂ}

theorem pullback (hν : HasRealCorootValuesOnePair ν) (E : N ≃ₗ⁅ℂ⁆ M) (T : J' ≃ₗ[ℂ] J)
    (hE : ∀ y : J', E (y : N) = (T y : M)) {μ : J' →ₗ[ℂ] ℂ} (he : ∀ y, μ y = ν (T y)) :
    HasRealCorootValuesOnePair μ where
  real {α x} ha := by rw [he]; exact hν.real (ha.map E T hE)
  unique {α x β y} ha hb hx hy := by
    rw [he] at hx hy
    rcases hν.unique (ha.map E T hE) (hb.map E T hE) hx hy with heq|heq
    · exact Or.inl (T.injective heq)
    · exact Or.inr (T.injective (heq.trans (map_neg T y).symm))

theorem weyl [FiniteDimensional ℂ M] (hν : HasRealCorootValuesOnePair ν)
    (hj : IsSplitCartan J) (w : rootReflectionGroup J) : HasRealCorootValuesOnePair (w.val ν) := by
  let : IsLieAbelian J := hj.isLieAbelian
  obtain ⟨E,T,hE,hT,_⟩ := rootReflectionGroup_lift w
  exact hν.pullback E T hE (hT ν)
end HasRealCorootValuesOnePair

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {h t : LieSubalgebra ℝ R.lieAlgebra}
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "L" => R.complexLieAlgebra
local notation "K" => R.complexCartanSubalgebra t
local notation "H" => R.complexCartanSubalgebra h
set_option maxHeartbeats 1600000

private theorem coroot_eq_compact (ht : R.IsCompactCartan t) {α : K →ₗ[ℂ] ℂ} {x : K}
    (ha : IsNormalizedCoroot α x) : ∃ β, R.IsRoot t β ∧ x = R.compactCartanCorootElement β := by
  obtain ⟨β,hβ,he⟩ := R.isCompactCorootTransport_complexCartanForm ht _ _ ha
  refine ⟨β,hβ,(Module.evalEquiv ℂ K).injective ?_⟩
  apply LinearMap.ext
  intro f
  let ν := (f.restrictScalars ℝ).comp
    ((complexifiedLieSubalgebraEquiv t).toLinearEquiv.toLinearMap.restrictScalars ℝ |>.comp
      (TensorProduct.mk ℝ ℂ t 1))
  have hf : f = R.complexCartanForm ν := by
    apply R.complexCartan_ext
    intro X
    rw [R.complexCartanForm_one]
    rfl
  change f x = f (R.compactCartanCorootElement β)
  rw [hf, he]

theorem hasRealCorootValuesOnePair_compact (ht : R.IsCompactCartan t) {lam : t →ₗ[ℝ] ℂ}
    (hi : ∀ X, (lam X).re = 0)
    (hs : ∀ α β, R.IsRoot t α → R.IsRoot t β → R.rootPairing t lam α = 0 →
      R.rootPairing t lam β = 0 → α = β ∨ α = -β) :
    HasRealCorootValuesOnePair (R.complexCartanForm lam) := by
  have hz (β) (hb : R.IsRoot t β) (he : R.complexCartanForm lam (R.compactCartanCorootElement β) = 0) :
      R.rootPairing t lam β = 0 := by
    rw [R.compactCartanForm_corootElement ht hb hi, Complex.ofReal_eq_zero,
      R.compactCartanCorootEvaluation_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (div_ne_zero (by norm_num) (rootPairing_self_pos R ht hb).ne')
  constructor
  · intro α x ha
    obtain ⟨β,hβ,rfl⟩ := R.coroot_eq_compact ht ha
    rw [R.compactCartanForm_corootElement ht hβ hi, Complex.ofReal_im]
  · intro α x β y ha hb hx hy
    obtain ⟨a,ha',rfl⟩ := R.coroot_eq_compact ht ha
    obtain ⟨b,hb',rfl⟩ := R.coroot_eq_compact ht hb
    rcases hs a b ha' hb' (hz a ha' hx) (hz b hb' hy) with e|e
    · exact Or.inl (congrArg _ e)
    · right
      simp [e,compactCartanCorootElement,R.corootVector_neg ht.2,complexCartanOne,TensorProduct.tmul_neg]

/-- The reality and uniqueness conditions depend only on the infinitesimal
character across theta-stable Cartans in an inner-type group. -/
theorem hasRealCorootValuesOnePair_of_character (hR : R.IsInnerType)
    (ht : R.IsCompactCartan t) {Δ : Set (t →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem t Δ)
    {lam : t →ₗ[ℝ] ℂ} (hp : HasRealCorootValuesOnePair (R.complexCartanForm lam))
    (hh : R.IsThetaStableCartan h) (ν : h →ₗ[ℝ] ℂ)
    (hχ : R.cartanSliceParameterCharacter hh.1 (R.cartanSliceForm h ν) =
      R.compactCartanCentralCharacter ht hΔ lam) : HasRealCorootValuesOnePair (R.complexCartanForm ν) := by
  induction h using WellFounded.induction (measure (fun h : LieSubalgebra ℝ R.lieAlgebra =>
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace))).wf with
  | h b ih =>
    by_cases hc : R.IsCompactCartan b
    · obtain ⟨k,hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hc ht
      let E := R.complexAdjoint k
      have hm := R.complexCartanSubalgebra_map_adjoint hk
      let T := E.ofSubalgebras (R.complexCartanSubalgebra b) K hm
      let d : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0
      have hw := R.isCartanWeightTransport_pullback ht hΔ ht.1 hc.1
        (R.isCartanWeightTransport_id ht hΔ d) E hm (hR k) (by
          intro z
          apply Subtype.ext
          exact innerTypeEnvelopingCenter A G R hR k z.val z.property)
      have he : R.cartanSliceParameterCharacter hc.1 (R.cartanSliceForm b (R.cartanFormPullback T lam)) =
          R.cartanSliceParameterCharacter hh.1 (R.cartanSliceForm b ν) := (hw.1 lam).trans hχ.symm
      rw [R.cartanSliceParameterCharacter_eq_complex, R.cartanSliceParameterCharacter_eq_complex] at he
      have hS := R.isSplitCartan_complexified splitCartanOfReductive b hc.1
      obtain ⟨w,hw'⟩ := (highestWeightParameterCharacter_eq_iff hS _ _).mp he
      rw [← hw']
      exact (hp.pullback E T.toLinearEquiv (fun _ => rfl)
        (fun y => LinearMap.congr_fun (R.complexCartanForm_pullback T lam) y)).weyl hS w
    obtain ⟨α,hα⟩ := R.exists_realCartanRoot_of_not_compact ht hh hc
    obtain ⟨P⟩ := R.nonempty_realCartanRootTriple hh hα
    have hp' := ih (P.inverseCayleyCartan hh.1)
      (Nat.lt_of_succ_le (P.finrank_inverseCayleyCartan_splitPart hh).le)
      (P.isThetaStableCartan_inverseCayleyCartan hh) (P.inverseCayleyForm hh.1 ν)
      ((P.inverseCayleyForm_character hh.1 ν).trans hχ)
    exact hp'.pullback (R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator))
      (P.inverseCayleyComplexEquiv hh.1).toLinearEquiv (fun _ => rfl)
      (fun y => (P.inverseCayleyForm_apply hh.1 ν y).symm)

variable {R}
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)

/-- The triple equations use only the real part of the weight. -/
theorem exists_normalized_coroot :
    ∃ β, IsNormalizedCoroot β (R.complexCartanOne P.coroot) := by
  let a := Complex.ofRealCLM.toLinearMap.comp (Complex.reLm.comp α)
  let P' : R.RealCartanRootTriple h a :=
    ⟨P.positive,P.coroot,P.positive_bracket,P.negative_bracket,P.coroot_value,P.bracket⟩
  exact ⟨_,P'.normalized_complexCartanOne (P'.isRealCartanRoot_of_im_eq_zero fun _ => rfl)⟩

theorem sliceCoroot_im_zero {ν : h →ₗ[ℝ] ℂ} (hp : HasRealCorootValuesOnePair (R.complexCartanForm ν)) :
    (R.cartanSliceForm h ν P.sliceCoroot).im = 0 := by
  obtain ⟨_,ha⟩ := P.exists_normalized_coroot
  unfold sliceCoroot
  rw [R.cartanSliceForm_apply_transport]
  exact hp.real ha

/-- With at most one pair of singular coroots, a Cartan carrying a zero
split rate becomes compact after a single inverse Cayley transform. -/
theorem compact_inverse_of_zero_rate (ht : R.IsCompactCartan t) (hh : R.IsThetaStableCartan h)
    {ν : h →ₗ[ℝ] ℂ} (hp : HasRealCorootValuesOnePair (R.complexCartanForm ν))
    (hz : R.sliceSplitRate (R.cartanSliceForm h ν) = 0) :
    R.IsCompactCartan (P.inverseCayleyCartan hh.1) := by
  let F := P.inverseCayleyCartan hh.1
  let T := P.inverseCayleyComplexEquiv hh.1
  let E := R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)
  have hv {x : h} (hx : x.val ∈ R.pSpace) {β} (ha : IsNormalizedCoroot β (R.complexCartanOne x)) :
      R.complexCartanForm ν (R.complexCartanOne x) = 0 := by
    refine Complex.ext ?_ (hp.real ha)
    have he := LinearMap.congr_fun hz ⟨x.val,x.property,hx⟩
    change (R.cartanSliceForm h ν ((LieEquiv.lieSubalgebraMap H
      (LieEnvelopingEquiv.complex R.expChartLieEquiv)) (R.complexCartanOne x))).re = 0 at he
    rw [R.cartanSliceForm_apply_transport] at he
    exact he
  by_contra hn
  have hf := P.isThetaStableCartan_inverseCayleyCartan hh
  obtain ⟨γ,hγ⟩ := R.exists_realCartanRoot_of_not_compact ht hf hn
  obtain ⟨Q⟩ := R.nonempty_realCartanRootTriple hf hγ
  have hq : Q.coroot.val ∈ F.toSubmodule ⊓ R.pSpace :=
    ⟨Q.coroot.property,R.mem_pSpace.mpr (congrArg Subtype.val Q.daggerLie_coroot)⟩
  rw [P.inverseCayleyCartan_splitPart hh] at hq
  obtain ⟨Y,hy,hey⟩ := hq
  let x : h := R.splitCartanInclusion h Y
  have h0 : (α x).re = 0 := hy
  have he : T (R.complexCartanOne x) = R.complexCartanOne Q.coroot := by
    apply Subtype.ext
    refine (P.inverseCayleyComplexEquiv_one_tmul_of_root_zero hh.1 x h0).trans ?_
    rw [R.coe_complexCartanOne]
    exact congrArg (fun Z : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Z) hey
  have hE : ∀ z : R.complexCartanSubalgebra F, E.symm (z : L) = (T.symm z : L) := by
    intro z
    obtain ⟨y,rfl⟩ := T.surjective z
    exact (E.symm_apply_apply (y : L)).trans (congrArg (fun a : H => (a : L)) (T.symm_apply_apply y).symm)
  have hx := (Q.normalized_complexCartanOne hγ).map E.symm T.symm.toLinearEquiv hE
  erw [← he, show T.symm.toLinearEquiv (T (R.complexCartanOne x)) = R.complexCartanOne x from
    T.symm_apply_apply _] at hx
  obtain ⟨_,ha⟩ := P.exists_normalized_coroot
  have hu := hp.unique ha hx (hv (R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)) ha)
    (hv Y.property.2 hx)
  rcases hu with hu|hu <;> have hc := congrArg (R.complexCartanForm α) hu <;>
    simp only [map_neg,R.complexCartanForm_one] at hc <;>
    have hr := congrArg Complex.re hc <;> simp [P.coroot_value,h0] at hr

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
