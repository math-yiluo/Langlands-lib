import Langlands.Representation.RealReductive.BlattnerModelCoverKernel
import Langlands.Representation.RealReductive.ExponentialChartDifferential

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open Filter _root_.Topology Langlands.LinearLieGroup RealReductiveGroup Langlands.Archimedean
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "J" => hp.complexLieEquiv
local notation "q" => hp.compactProjection

include hp

theorem isQuotientMap_compactProjection : IsQuotientMap q := by
  have : CompactSpace S.maximalCompact := S.compactSpace_maximalCompact
  have : T2Space G := R.t2Space
  have hc : Continuous q := (hp.1.isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  exact hc.isClosedMap.isQuotientMap hc hp.surjective_compactProjection

/-- Lift an arbitrary tangent curve in the maximal compact group, locally at zero. -/
theorem lift_tangent {γ : ℝ → R.maximalCompact} {Z : R.complexLieAlgebra}
    (h : R.IsPairTangent γ Z) : ∃ δ : ℝ → S.maximalCompact,
      S.IsPairTangent δ ((J).symm Z) ∧ (q ∘ δ) =ᶠ[𝓝 0] γ := by
  classical
  obtain ⟨h0, Y, rfl, hd⟩ := h
  let g (t : ℝ) : G := γ t
  have hg : g 0 = 1 := congrArg Subtype.val h0
  let D := (hp.1.lieEquiv R S).symm
  let L : R.lieAlgebra →L[ℝ] B :=
    (S.lieAlgebra.toSubmodule.subtype.comp D.toLinearEquiv.toLinearMap).toContinuousLinearMap
  let v := R.expChart 1 ∘ g
  have hv : HasDerivAt v Y 0 := R.hasDerivAt_expChart_one hg hd
  have hv0 : v 0 = 0 := by
    rw [show v 0 = R.expChart 1 (g 0) from rfl, hg]
    exact R.isExpLieAlgebra.chart_self (R.rangeEquiv 1)
  let u (t : ℝ) := S.exp (D (v t))
  have hu : u 0 = 1 := by simp [u, hv0]
  have hdu : HasDerivAt (fun t => (S.toUnits (u t) : B)) (D Y : B) 0 := by
    have he := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)
    have ha : HasDerivAt (L ∘ v) (L Y) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hv
    rw [← show (L ∘ v) 0 = 0 by simp [hv0]] at he
    simp only [u, coe_toUnits_exp]
    exact he.comp_hasDerivAt 0 ha
  have hc : ContinuousAt g 0 :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuousAt_iff.2 hd.continuousAt
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), p (u t) = g t := by
    have hs : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ (R.expChart 1).source := by
      refine hc.eventually ((R.expChart 1).open_source.mem_nhds ?_)
      rw [hg]
      exact R.expChartedSpace.mem_chart_source 1
    filter_upwards [hs] with t ht
    rw [show u t = S.exp ((hp.1.lieEquiv R S).symm (v t)) from rfl, hp.1.map_exp R S,
      LieEquiv.apply_symm_apply]
    simpa only [v, Function.comp_apply, expChart_symm_apply, one_mul] using (R.expChart 1).left_inv ht
  let δ (t : ℝ) : S.maximalCompact := if h : u t ∈ S.maximalCompact then ⟨u t, h⟩ else 1
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), (δ t : H) = u t := by
    filter_upwards [hloc] with t ht
    have hm : u t ∈ S.maximalCompact := by
      rw [← hp.2.1, Subgroup.mem_comap, ht]
      exact (γ t).property
    simp only [δ, dite_eq_left hm]
  refine ⟨δ, ⟨Subtype.ext (Eq.trans heq.self_of_nhds hu), D Y, ?_, ?_⟩, ?_⟩
  · apply (J).injective
    exact ((J).apply_symm_apply _).trans (congrArg (fun U => (1 : ℂ) ⊗ₜ[ℝ] U)
      ((hp.1.lieEquiv R S).apply_symm_apply Y).symm)
  · exact hdu.congr_of_eventuallyEq (heq.mono fun t ht => congrArg (fun h => (S.toUnits h : B)) ht)
  · filter_upwards [hloc, heq] with t ht ht'
    exact Subtype.ext ((congrArg p ht').trans ht)

variable (X : GKModule.{u,v,w} S)

private theorem action_eq_of_projection_eq (hk : hp.compactProjection.ker ≤ X.compactAction.ker)
    {k l : S.maximalCompact} (h : q k = q l) :
    X.compactAction k = X.compactAction l := by
  have hm : k⁻¹ * l ∈ (q).ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hh := MonoidHom.mem_ker.mp (hk hm)
  calc
    X.compactAction k = X.compactAction k * X.compactAction (k⁻¹ * l) := by rw [hh, mul_one]
    _ = _ := by rw [← map_mul, mul_inv_cancel_left]

/-- Factor the compact action through the surjective compact projection. -/
def descendCompact (hk : (q).ker ≤ X.compactAction.ker) : Representation ℂ R.maximalCompact X.Space where
  toFun k := X.compactAction (Function.surjInv hp.surjective_compactProjection k)
  map_one' := by
    rw [← X.compactAction.map_one]
    exact hp.action_eq_of_projection_eq X hk ((Function.rightInverse_surjInv
      hp.surjective_compactProjection 1).trans (map_one q).symm)
  map_mul' k l := by
    rw [← map_mul]
    apply hp.action_eq_of_projection_eq X hk
    simp only [map_mul, Function.rightInverse_surjInv hp.surjective_compactProjection _]

@[simp] theorem descendCompact_apply (hk : hp.compactProjection.ker ≤ X.compactAction.ker)
    (k : S.maximalCompact) :
    hp.descendCompact X hk (q k) = X.compactAction k :=
  hp.action_eq_of_projection_eq X hk (Function.rightInverse_surjInv hp.surjective_compactProjection _)

/-- Pull the Lie action back by the inverse complexified differential. -/
def descendLie : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X.Space :=
  X.lieAction.comp (J).symm.toLieHom

@[simp] theorem descendLie_apply (Z : S.complexLieAlgebra) :
    hp.descendLie X (J Z) = X.lieAction Z := by
  change X.lieAction ((J).symm (J Z)) = _
  rw [LieEquiv.symm_apply_apply]

variable (hk : hp.compactProjection.ker ≤ X.compactAction.ker)

theorem compatible_descend : R.IsGKModule (hp.descendCompact X hk) (hp.descendLie X) := by
  refine ⟨fun x => ?_, fun x f => ?_, fun γ Z hγ x f => ?_, fun k Z x => ?_⟩
  · have hs : FiniteVectors.orbitSpan (hp.descendCompact X hk) x =
        FiniteVectors.orbitSpan X.compactAction x := by
      unfold FiniteVectors.orbitSpan
      congr 1
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨l, rfl⟩ := hp.surjective_compactProjection k
        exact ⟨l, by simp only [descendCompact_apply]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨q k, by simp only [descendCompact_apply]⟩
    rw [FiniteVectors.IsFiniteVector, hs]
    exact X.compatible.1 x
  · apply hp.isQuotientMap_compactProjection.continuous_iff.mpr
    simpa only [Function.comp_def, descendCompact_apply] using X.compatible.2.1 x f
  · obtain ⟨δ, hd, he⟩ := hp.lift_tangent hγ
    refine (X.compatible.2.2.1 _ _ hd x f).congr_of_eventuallyEq ?_
    filter_upwards [he] with t ht
    rw [← ht, Function.comp_apply, descendCompact_apply]
  · obtain ⟨l, rfl⟩ := hp.surjective_compactProjection k
    let W := (J).symm Z
    rw [← show J W = Z from (J).apply_symm_apply Z]
    have ha : R.harishChandraPair.ad (q l) (J W) = J (S.harishChandraPair.ad l W) :=
      (hp.complexLieEquiv_adjoint (l : H) W).symm
    rw [ha, descendCompact_apply, descendLie_apply, descendLie_apply]
    exact X.compatible.2.2.2 l W x

/-- The descended module uses the same complex vector space. -/
def descendModule (hk : hp.compactProjection.ker ≤ X.compactAction.ker) : GKModule.{u,v,w} R where
  Space := X.Space
  compactAction := hp.descendCompact X hk
  lieAction := hp.descendLie X
  compatible := hp.compatible_descend X hk

theorem irreducible_descend (hi : X.IsIrreducible) : (hp.descendModule X hk).IsIrreducible := by
  refine ⟨hi.1, fun W hK hL => hi.2 W (fun k x hx => ?_) (fun Z x hx => ?_)⟩
  · rw [← hp.descendCompact_apply X hk k]
    exact hK _ x hx
  · rw [← hp.descendLie_apply X Z]
    exact hL _ x hx

theorem admissible_descend (ha : X.IsAdmissible) : (hp.descendModule X hk).IsAdmissible := by
  intro d τ ht
  have h := ha d (τ.comp q) (ht.comp hp.isQuotientMap_compactProjection.continuous)
  have he : gkIntertwiners (hp.descendCompact X hk) d τ =
      gkIntertwiners X.compactAction d (τ.comp q) := by
    ext T
    constructor
    · intro hT k x
      have he := hT (q k) x
      rwa [descendCompact_apply] at he
    · intro hT k x
      obtain ⟨l, rfl⟩ := hp.surjective_compactProjection k
      change T _ = hp.descendCompact X hk (q l) (T x)
      rw [descendCompact_apply]
      exact hT l x
  rwa [← he] at h

theorem unitarizable_descend
    (hu : S.harishChandraPair.IsUnitarizable X.compactAction X.lieAction) :
    R.harishChandraPair.IsUnitarizable (hp.descendCompact X hk) (hp.descendLie X) := by
  obtain ⟨b, hb⟩ := hu
  refine ⟨⟨b.toInnerProductCore, ?_⟩, ?_⟩
  · intro k x y
    obtain ⟨l, rfl⟩ := hp.surjective_compactProjection k
    rw [descendCompact_apply]
    exact b.invariant l x y
  · rintro _ ⟨Z, rfl⟩ x y
    let W := (hp.1.lieEquiv R S).symm Z
    dsimp only
    rw [← show hp.1.lieEquiv R S W = Z from (hp.1.lieEquiv R S).apply_symm_apply Z]
    rw [← hp.complexLieEquiv_tmul, descendLie_apply]
    exact hb _ ⟨W, rfl⟩ x y

end Langlands.RealReductive.IsCompactCartanCover
