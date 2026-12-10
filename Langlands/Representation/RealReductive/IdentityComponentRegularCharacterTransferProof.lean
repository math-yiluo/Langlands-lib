import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement
import Langlands.Representation.RealReductive.ZeroGroupTestFunction
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular

/-!
# Regular character functions on the identity component of a connected `⁰G`

`identityComponentRegularCharacterTransfer` proves
`IdentityComponentRegularCharacterTransferStatement R`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory
open scoped ContDiff Manifold
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]

namespace RealReductiveGroup

section IdentityComponent

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 H)

/-- Every element of a connected topological group lies in its identity component. -/
theorem mem_connectedComponentOfOne_of_connectedSpace [ConnectedSpace H] (h : H) :
    h ∈ Subgroup.connectedComponentOfOne H := by
  show h ∈ connectedComponent (1 : H)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- **The identity component of a connected group is the group**: the inclusion
`H⁰ → H` is an isomorphism of topological groups. -/
def identityComponentContinuousMulEquiv [ConnectedSpace H] :
    Subgroup.connectedComponentOfOne H ≃ₜ* H where
  toFun := Subtype.val
  invFun h := ⟨h, mem_connectedComponentOfOne_of_connectedSpace h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The inclusion of a subgroup equal to `⊤` is an isomorphism of topological groups. -/
def topSubgroupContinuousMulEquiv {K : Type*} [Group K] [TopologicalSpace K] (S : Subgroup K)
    (hS : ∀ k, k ∈ S) : S ≃ₜ* K where
  toFun := Subtype.val
  invFun k := ⟨k, hS k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The Lie algebra of the identity component, as a real vector space, is that of `H`. -/
def identityComponentLieEquiv : R.identityComponent.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra where
  toFun X := ⟨X, R.identityComponent_lieAlgebra ▸ X.2⟩
  invFun X := ⟨X, R.identityComponent_lieAlgebra.symm ▸ X.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponential map of the identity component is that of `H`. -/
theorem coe_identityComponent_exp (Y : R.identityComponent.lieAlgebra) :
    (R.identityComponent.exp Y : H) = R.exp (R.identityComponentLieEquiv Y) := by
  let := moduleNormedRing 𝔸
  apply R.toUnits_injective
  apply Units.ext
  have h := R.identityComponent.coe_toUnits_exp Y
  rw [identityComponent_toUnits] at h
  rw [h, coe_toUnits_exp]
  rfl

/-- The Weyl discriminant coefficients of the identity component are those of `H`. -/
theorem weylDiscriminantCoefficients_identityComponent
    (y : Subgroup.connectedComponentOfOne H) (j : ℕ) :
    R.identityComponent.weylDiscriminantCoefficients y j = R.weylDiscriminantCoefficients y j := by
  unfold weylDiscriminantCoefficients
  rw [Bridge.charpoly_identityComponent_adjoint]

/-- **Regularity on the identity component**: `y ∈ H⁰` is regular for `R.identityComponent`
if and only if it is regular for `R`. -/
theorem isRegular_identityComponent_iff (y : Subgroup.connectedComponentOfOne H) :
    R.identityComponent.IsRegular y ↔ R.IsRegular (y : H) := by
  have hc : ConnectedSpace (Subgroup.connectedComponentOfOne H) :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))
  have hP : ∀ j, (∃ g ∈ connectedComponent (1 : Subgroup.connectedComponentOfOne H),
      R.identityComponent.weylDiscriminantCoefficients g j ≠ 0) ↔
      ∃ g ∈ connectedComponent (1 : H), R.weylDiscriminantCoefficients g j ≠ 0 := by
    intro j
    constructor
    · rintro ⟨g, -, hg⟩
      exact ⟨g, g.2, by rwa [weylDiscriminantCoefficients_identityComponent] at hg⟩
    · rintro ⟨g, hg, hg'⟩
      refine ⟨⟨g, hg⟩, ?_, ?_⟩
      · rw [PreconnectedSpace.connectedComponent_eq_univ]
        trivial
      · rwa [weylDiscriminantCoefficients_identityComponent]
  classical
  unfold IsRegular weylDiscriminant
  rw [weylDiscriminantCoefficients_identityComponent]
  rw [Nat.find_congr' (fun {j} => hP j)]

section Normed

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

/-- **Smoothness on a connected group from smoothness on its identity component**: if `H` is
connected and `f` is smooth on `H⁰` for the exponential charts of `R.identityComponent`, then
`h ↦ f h` is smooth on `H` for the exponential charts of `R`. -/
theorem contMDiff_of_identityComponent [ConnectedSpace H]
    {f : Subgroup.connectedComponentOfOne H → ℂ}
    (hf : letI := R.identityComponent.expChartedSpace
      ContMDiff 𝓘(ℝ, R.identityComponent.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) :
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun h : H => f ⟨h, mem_connectedComponentOfOne_of_connectedSpace h⟩) := by
  intro m
  rw [R.contMDiffAt_iff_contDiffAt_mul_exp]
  have hm := (R.identityComponent.contMDiffAt_iff_contDiffAt_mul_exp).mp
    (hf ⟨m, mem_connectedComponentOfOne_of_connectedSpace m⟩)
  have hι : ContDiff ℝ ∞ (fun Y : R.lieAlgebra => R.identityComponentLieEquiv.symm Y) :=
    (LinearMap.toContinuousLinearMap R.identityComponentLieEquiv.symm.toLinearMap).contDiff
  have h := ContDiffAt.comp (0 : R.lieAlgebra) (by simpa only [map_zero] using hm) hι.contDiffAt
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  simp only [Function.comp_apply]
  congr 1
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_identityComponent_exp, LinearEquiv.apply_symm_apply]

end Normed

end IdentityComponent

end RealReductiveGroup

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Regular character functions on the identity component of a connected `⁰G`**: the proof
of `IdentityComponentRegularCharacterTransferStatement`. With `G' = (⁰G)⁰` and `⁰G'` its
group `⁰(G')`, the inclusions `⁰G' → G' → ⁰G` are isomorphisms of topological groups
(`⁰G` is connected and `⁰(⁰G) = ⁰G`); the measure on `⁰G'` is the image of `μ`. A test
function `f'` on `G'` gives the test function `h ↦ f'(h)` on `⁰G`
(`contMDiff_of_identityComponent`), which extends to a test function `f` on `G` for `χ`
(`existsUnique_restrict_eq`); the integrals over `⁰G'` against the image measure are the
integrals over `⁰G` against `μ`, so the trace identity of `Θ` for `f` is that of the
restricted function for `f'`. -/
theorem identityComponentRegularCharacterTransfer (R : RealReductiveGroup 𝔸 G) :
    IdentityComponentRegularCharacterTransferStatement.{u, v, w} R := by
  intro hconn hR R₀ μ hμ hconn₀ δ χ Θ hχ _ hΘ
  have := hconn₀
  let G' := Subgroup.connectedComponentOfOne R.zeroGroup
  let R' := R₀.identityComponent
  -- `⁰G' = G'`
  have hz : ∀ g : G', g ∈ R'.zeroGroup := by
    intro g χ' hχ'
    let e₁ : G' ≃ₜ* R.zeroGroup := identityComponentContinuousMulEquiv
    have hm := R.mem_zeroGroup_zeroReductive hR (e₁ g)
    have h := hm (χ'.comp (e₁.symm : R.zeroGroup ≃* G').toMonoidHom)
      (hχ'.comp e₁.symm.continuous)
    exact h
  let e₁ : G' ≃ₜ* R.zeroGroup := identityComponentContinuousMulEquiv
  let e₂ : R'.zeroGroup ≃ₜ* G' := topSubgroupContinuousMulEquiv R'.zeroGroup hz
  let e : R'.zeroGroup ≃ₜ* R.zeroGroup := e₂.trans e₁
  let μ' : Measure R'.zeroGroup := μ.map e.symm
  have hemb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  -- integrals over `⁰G'` against `μ'` are integrals over `⁰G` against `μ`
  refine ⟨μ', 1, ?_, ?_⟩
  · exact e.symm.toMulEquiv.isHaarMeasure_map μ e.symm.continuous e.symm.symm.continuous
  -- the test functions
  have hχc : Continuous fun a : R.splitComponent => ((χ a : ℂˣ) : ℂ) :=
    Units.continuous_val.comp hχ
  have hext : ∀ f' ∈ TestFunction R' 1, ∃ f ∈ TestFunction R χ,
      ∀ h : R.zeroGroup, f (h : G) = f' (e₁.symm h) := by
    intro f' hf'
    obtain ⟨hs, hc, -⟩ := hf'
    let f₀ : R.zeroGroup → ℂ := fun h => f' (e₁.symm h)
    have hf₀ : f₀ ∈ TestFunction R₀ 1 := by
      refine ⟨R₀.contMDiff_of_identityComponent hs, ?_, ?_⟩
      · have hc' := hc.comp_homeomorph
          ((R.zeroGroupHomeomorph hR).trans e.symm.toHomeomorph)
        exact hc'
      · intro a g
        have ha : a = 1 := by
          have hb : (a : R.zeroGroup) ∈ (⊥ : Subgroup R.zeroGroup) := by
            rw [← R.zeroReductive_splitComponent hR]; exact a.2
          exact Subtype.ext (Subgroup.mem_bot.mp hb)
        subst ha
        simp
    obtain ⟨⟨f, hf⟩, hfr, -⟩ := R.existsUnique_restrict_eq hR χ hχc ⟨f₀, hf₀⟩
    exact ⟨f, hf, fun h => congrFun hfr h⟩
  refine ⟨?_, ?_, ?_⟩
  · -- continuity on the regular set
    refine hΘ.1.comp (continuous_subtype_val.comp (continuous_subtype_val)).continuousOn ?_
    intro g hg
    have h1 := (R₀.isRegular_identityComponent_iff (g : G')).1 hg
    exact (R.isRegular_zeroReductive_iff hR _).1 h1
  · intro f' hf'
    obtain ⟨f, hf, hff⟩ := hext f' hf'
    refine hemb.integrable_map_iff.2 ?_
    refine (hΘ.2.1 f hf).congr (Filter.Eventually.of_forall fun h => ?_)
    simp only [Function.comp_apply, hff]
    rfl
  · intro f' hf'
    obtain ⟨f, hf, hff⟩ := hext f' hf'
    have hT := hΘ.2.2 f hf
    have hI : ∫ g, f' (g : G') * Θ ((g : G') : R.zeroGroup) ∂μ' =
        ∫ h, f (h : G) * Θ h ∂μ := by
      rw [show μ' = μ.map e.symm from rfl, hemb.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      simp only [hff]
      rfl
    rw [hI]
    obtain ⟨T, hT1, hT2, hT3⟩ := hT
    refine ⟨T, hT1, hT2, fun x => ?_⟩
    obtain ⟨hx1, hx2⟩ := hT3 x
    have hfun : (fun h : R.zeroGroup => f' ((e.symm h : R'.zeroGroup) : G') •
        ((δ.restrict R.zeroGroup).restrict G').action ((e.symm h : R'.zeroGroup) : G') x) =
        fun h : R.zeroGroup => f (h : G) • δ.action (h : G) x := by
      funext h
      rw [hff]
      rfl
    refine ⟨?_, ?_⟩
    · refine hemb.integrable_map_iff.2 ?_
      rw [Function.comp_def, hfun]
      exact hx1
    · rw [show μ' = μ.map e.symm from rfl, hemb.integral_map, hfun]
      exact hx2

end Langlands.RealReductive
