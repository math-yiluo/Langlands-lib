import Langlands.Representation.RealReductive.IdentityComponentCharacterConjugation
import Langlands.Representation.RealReductive.CompactCartanSplitCenter

/-! # Discrete-series representations under ambient conjugation -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped ContDiff InnerProductSpace Manifold

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option allowUnsafeReducibility true in
attribute [local reducible] HilbertRepresentation.conjNormal

universe u v w

namespace HilbertRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [H.Normal]

theorem isIrreducible_conjNormal (τ : HilbertRepresentation.{v, w} H) (a : G)
    (hτ : τ.IsIrreducible) : (τ.conjNormal a).IsIrreducible := by
  refine ⟨hτ.1, fun W hClosed hinv => hτ.2 W hClosed ?_⟩
  intro g x hx
  obtain ⟨y, rfl⟩ := (MulAut.conjNormal a).surjective g
  exact hinv y x hx

end HilbertRepresentation

namespace RealReductiveGroup

attribute [local instance] connectedComponentNormal

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

private theorem conjNormal_action_identityComponentConj (τ : HilbertRepresentation.{v, w} H)
    (a : G) (g : H) :
    (τ.conjNormal a⁻¹).action (identityComponentConj a g) = τ.action g := by
  change τ.action (MulAut.conjNormal a⁻¹ ((MulAut.conjNormal a) g)) = τ.action g
  congr 1
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply, inv_inv]
  group

private theorem comp_identityComponentConj_mem_testFunction (a : G)
    (h₀ : (S).zeroGroup = ⊤) (hs : (S).lieSplitComponent = ⊥)
    {χ : (S).splitComponent →* ℂˣ} {f : H → ℂ} (hf : f ∈ TestFunction (S) χ) :
    f ∘ identityComponentConj a ∈ TestFunction (S) χ := by
  obtain ⟨hSmooth, hSupport⟩ := ((S).mem_testFunction_of_fullSlice h₀ hs).mp hf
  apply ((S).mem_testFunction_of_fullSlice h₀ hs).mpr
  refine ⟨?_, hSupport.comp_homeomorph (identityComponentConj a).toHomeomorph⟩
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := (S).expChartedSpace
  intro g
  rw [(S).contMDiffAt_iff_contDiffAt_mul_exp]
  have hg := (S).contMDiffAt_iff_contDiffAt_mul_exp.mp (hSmooth (identityComponentConj a g))
  let d := (R.identityComponentAdjoint a).toLinearMap.toContinuousLinearMap
  have hd := d.contDiff (n := ∞)
  have h := ContDiffAt.comp (0 : (S).lieAlgebra)
    (by simpa only [map_zero] using hg) hd.contDiffAt
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, map_mul]
  change f (identityComponentConj a g * MulAut.conjNormal a ((S).exp X)) =
    f (identityComponentConj a g * (S).exp (R.identityComponentAdjoint a X))
  rw [R.exp_identityComponentAdjoint]

/-- Pull back a function on the full norm-one slice of the identity component
along inverse ambient conjugation. -/
def identityComponentConjRegularCharacter (a : G) (h₀ : (S).zeroGroup = ⊤)
    (Θ : (S).zeroGroup → ℂ) : (S).zeroGroup → ℂ :=
  Θ ∘ (R.identityComponentConjZeroGroup a h₀).symm

section Measure

variable [MeasurableSpace R.identityComponent.zeroGroup] [BorelSpace R.identityComponent.zeroGroup]

/-- Inverse ambient conjugation of the Hilbert action transports a regular
character function by inverse conjugation and its measure by forward conjugation. -/
theorem isRegularCharacterFunction_identityComponentConj (a : G)
    (h₀ : (S).zeroGroup = ⊤) (hs : (S).lieSplitComponent = ⊥)
    {τ : HilbertRepresentation.{v, w} H} {χ : (S).splitComponent →* ℂˣ}
    {μ : Measure (S).zeroGroup} {Θ : (S).zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction τ χ μ Θ) :
    IsRegularCharacterFunction (τ.conjNormal a⁻¹) χ
      (μ.map (R.identityComponentConjZeroGroup a h₀))
      (R.identityComponentConjRegularCharacter a h₀ Θ) := by
  let e := R.identityComponentConjZeroGroup a h₀
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hcoe (g : (S).zeroGroup) : (e g : H) = identityComponentConj a (g : H) := rfl
  have hact (g : (S).zeroGroup) : (τ.conjNormal a⁻¹).action (e g : H) = τ.action (g : H) :=
    conjNormal_action_identityComponentConj τ a g
  refine ⟨hΘ.1.comp e.symm.continuous.continuousOn ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g₀, rfl⟩ := e.surjective g
    change (S).IsRegular (identityComponentConj a (g₀ : H)) at hg
    change (S).IsRegular (e.symm (e g₀) : H)
    rw [e.symm_apply_apply]
    exact (R.isRegular_identityComponentConj_iff a g₀).mp hg
  · intro f hf
    have hf' := R.comp_identityComponentConj_mem_testFunction a h₀ hs hf
    refine hemb.integrable_map_iff.2 ?_
    change Integrable (fun g : (S).zeroGroup => f (e g : H) * Θ (e.symm (e g))) μ
    simpa only [e.symm_apply_apply, hcoe, Function.comp_apply] using
      hΘ.2.1 (f ∘ identityComponentConj a) hf'
  · intro f hf
    let f' := f ∘ identityComponentConj a
    have hf' := R.comp_identityComponentConj_mem_testFunction a h₀ hs hf
    have hI : (∫ g : (S).zeroGroup, f (g : H) * Θ (e.symm g) ∂μ.map e) =
        ∫ g : (S).zeroGroup, f' (g : H) * Θ g ∂μ := by
      rw [hemb.integral_map]
      simp only [e.symm_apply_apply, hcoe, f', Function.comp_apply]
    change HasTraceOn (τ.conjNormal a⁻¹).action (S).zeroGroup (μ.map e) f
      (∫ g : (S).zeroGroup, f (g : H) * Θ (e.symm g) ∂μ.map e)
    rw [hI]
    obtain ⟨T, hT, htrace, hint⟩ := hΘ.2.2 f' hf'
    refine ⟨T, hT, htrace, fun x => ?_⟩
    obtain ⟨hx, hxI⟩ := hint x
    have hfun : (fun g : (S).zeroGroup => f (e g : H) • (τ.conjNormal a⁻¹).action (e g : H) x) =
        fun g : (S).zeroGroup => f' (g : H) • τ.action (g : H) x := by
      funext g
      rw [hact]
      rfl
    refine ⟨hemb.integrable_map_iff.2 ?_, ?_⟩
    · change Integrable (fun g : (S).zeroGroup =>
        f (e g : H) • (τ.conjNormal a⁻¹).action (e g : H) x) μ
      rw [hfun]
      exact hx
    · rw [hemb.integral_map, hfun]
      exact hxI

omit [MeasurableSpace R.identityComponent.zeroGroup] [BorelSpace R.identityComponent.zeroGroup] in
private theorem mem_kFiniteVectors_identityComponentConj_iff (τ : HilbertRepresentation.{v, w} H)
    (k : R.maximalCompact) (x : τ.Space) :
    x ∈ kFiniteVectors (linearRepresentation (τ.conjNormal (k : G)).action) (S).maximalCompact ↔
      x ∈ kFiniteVectors (linearRepresentation τ.action) (S).maximalCompact := by
  rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
  have hrange :
      (Set.range fun j : (S).maximalCompact =>
        linearRepresentation (τ.conjNormal (k : G)).action (j : H) x) =
      (Set.range fun j : (S).maximalCompact => linearRepresentation τ.action (j : H) x) :=
    (R.identityComponentCompactConj k).surjective.range_comp
      (fun j : (S).maximalCompact => linearRepresentation τ.action (j : H) x)
  rw [hrange]

private theorem isDiscreteSeries_identityComponentConj (k : R.maximalCompact)
    (h₀ : (S).zeroGroup = ⊤)
    {τ : HilbertRepresentation.{v, w} H} {μ : Measure (S).zeroGroup}
    (hτ : IsDiscreteSeries (S) τ μ) :
    IsDiscreteSeries (S) (τ.conjNormal (k : G)⁻¹)
      (μ.map (R.identityComponentConjZeroGroup (k : G) h₀)) := by
  let e := R.identityComponentConjZeroGroup (k : G) h₀
  have hact (g : (S).zeroGroup) : (τ.conjNormal (k : G)⁻¹).action (e g : H) = τ.action (g : H) :=
    conjNormal_action_identityComponentConj τ (k : G) g
  refine ⟨?_, ?_⟩
  · intro g x y
    obtain ⟨g₀, rfl⟩ := e.surjective g
    change ⟪(τ.conjNormal (k : G)⁻¹).action (e g₀ : H) x,
      (τ.conjNormal (k : G)⁻¹).action (e g₀ : H) y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hact]
    exact hτ.1 g₀ x y
  · intro x hx y hy
    have hx₀ := (R.mem_kFiniteVectors_identityComponentConj_iff τ k⁻¹ x).mp hx
    have hy₀ := (R.mem_kFiniteVectors_identityComponentConj_iff τ k⁻¹ y).mp hy
    refine e.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.2 ?_
    change MemLp (fun g : (S).zeroGroup => ⟪x, (τ.conjNormal (k : G)⁻¹).action (e g : H) y⟫_ℂ) 2 μ
    simpa only [hact] using hτ.2 x hx₀ y hy₀

/-- Pulling a discrete-series representation of the identity component back
by inverse compact conjugation gives the discrete series of the conjugate parameter. -/
theorem isDiscreteSeriesOfParameter_identityComponentConj (k : R.maximalCompact)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (h₀ : (S).zeroGroup = ⊤)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {τ : HilbertRepresentation.{v, w} H}
    {μ : Measure (S).zeroGroup} (hτ : (S).IsDiscreteSeriesOfParameter 𝔱 lam μ τ) :
    (S).IsDiscreteSeriesOfParameter (R.identityComponentConjCartan (k : G) 𝔱)
      (R.identityComponentCartanConjForms (k : G) 𝔱 lam)
      (μ.map (R.identityComponentConjZeroGroup (k : G) h₀)) (τ.conjNormal (k : G)⁻¹) := by
  obtain ⟨ht, hHC, hReg, hμ, hIrr, hDS, χ, Θ, hΘ, hForm⟩ := hτ
  let e := R.identityComponentConjZeroGroup (k : G) h₀
  let := hμ
  refine ⟨R.isCompactCartan_identityComponentConjCartan (k : G) 𝔱 k.property ht,
    R.isHarishChandraParameter_identityComponentCartanConjForms (k : G) 𝔱 k.property ht hHC,
    R.isRegularParameter_identityComponentCartanConjForms (k : G) 𝔱 k.property ht hReg,
    e.toMulEquiv.isHaarMeasure_map μ e.continuous e.symm.continuous,
    τ.isIrreducible_conjNormal (k : G)⁻¹ hIrr, R.isDiscreteSeries_identityComponentConj k h₀ hDS,
    χ, R.identityComponentConjRegularCharacter (k : G) h₀ Θ, ?_, ?_⟩
  · exact R.isRegularCharacterFunction_identityComponentConj (k : G) h₀
      ((S).lieSplitComponent_eq_bot_of_isCompactCartan ht) hΘ
  · exact R.isDiscreteSeriesCharacterFormula_identityComponentConj (k : G) 𝔱 k.property ht h₀ hForm

end Measure

end RealReductiveGroup

end Langlands.RealReductive
