import Langlands.Representation.RealReductive.ReductiveRealizationDiscreteSeriesFormula

/-! # Discrete-series parameter witnesses under equivalences of linear realizations -/

noncomputable section

open MeasureTheory
open Langlands.LinearLieGroup
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (π : HilbertRepresentation.{v, z} G)

local notation "eZ" => R.zeroGroupEquivOfToUnitsEquiv S e
local notation "π'" => π.comapEquiv e.symm

private theorem comapEquiv_symm_action_zeroGroupEquiv (g : R.zeroGroup) (x : π.Space) :
    (π').action (eZ g : H) x = π.action (g : G) x := by
  change π.action (e.symm (e (g : G))) x = _
  rw [e.symm_apply_apply]

/-- Unitarity on the norm-one group is preserved on the same Hilbert space. -/
theorem isUnitaryOnZeroGroup_comapEquiv_symm (hU : IsUnitaryOnZeroGroup R π) :
    IsUnitaryOnZeroGroup S π' := by
  intro h x y
  obtain ⟨g, rfl⟩ := (eZ).surjective h
  rw [R.comapEquiv_symm_action_zeroGroupEquiv S e π, R.comapEquiv_symm_action_zeroGroupEquiv S e π]
  exact hU g x y

/-- Pull back slice test functions when the norm-one groups are the full groups and the
split Lie subspaces vanish. -/
def fullSliceTestFunctionOfToUnitsEquiv
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (h₀' : S.zeroGroup = ⊤) (hs' : S.lieSplitComponent = ⊥)
    {η : R.splitComponent →* ℂˣ} {η' : S.splitComponent →* ℂˣ}
    (f : TestFunction S η') : TestFunction R η := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  let := S.expChartedSpace
  obtain ⟨hsm, hc⟩ := (S.mem_testFunction_of_fullSlice h₀' hs').mp f.property
  exact ⟨(f : H → ℂ) ∘ e, (R.mem_testFunction_of_fullSlice h₀ hs).mpr
    ⟨hsm.comp (R.contMDiff_toUnitsEquiv S e he), hc.comp_homeomorph e.toHomeomorph⟩⟩

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]

include he in
/-- Pullback along the inverse isomorphism preserves the \(L^p\) condition with the
pushforward measure on the norm-one group. -/
theorem hasLpCoefficients_comapEquiv_symm (hD : R.dagger = S.dagger)
    {μ : Measure R.zeroGroup} {p : ℝ≥0∞}
    (hπ : HasLpCoefficients R π μ p) : HasLpCoefficients S π' (μ.map eZ) p := by
  have he' (h : H) : R.toUnits (e.symm h) = S.toUnits h := by
    rw [← he (e.symm h), e.apply_symm_apply]
  have hK := S.kFiniteVectors_comap R e.symm he' π hD.symm
  change Archimedean.kFiniteVectors (Archimedean.linearRepresentation (π').action) S.maximalCompact =
    Archimedean.kFiniteVectors (Archimedean.linearRepresentation π.action) R.maximalCompact at hK
  intro x hx y hy
  let em := (eZ).toHomeomorph.toMeasurableEquiv
  refine (em.memLp_map_measure_iff).mpr ?_
  have hf : (fun g : S.zeroGroup => inner ℂ x ((π').action (g : H) y)) ∘ em =
      fun g : R.zeroGroup => inner ℂ x (π.action (g : G) y) := by
    funext g
    exact congrArg (inner ℂ x) (R.comapEquiv_symm_action_zeroGroupEquiv S e π g y)
  rw [hf]
  exact hπ x (hK ▸ hx) y (hK ▸ hy)

include he in
/-- When the norm-one groups are the full groups and the split Lie subspaces vanish,
pushforward of the measure and pullback of a regular character preserve its trace identity. -/
theorem isRegularCharacterFunction_toUnitsEquiv_of_fullSlice
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (h₀' : S.zeroGroup = ⊤) (hs' : S.lieSplitComponent = ⊥)
    {η : R.splitComponent →* ℂˣ} {μ : Measure R.zeroGroup} {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction π η μ Θ) :
    IsRegularCharacterFunction π' 1 (μ.map eZ) (Θ ∘ (eZ).symm) := by
  let em := (eZ).toHomeomorph.toMeasurableEquiv
  have hreg : ContinuousOn (Θ ∘ (eZ).symm) {g : S.zeroGroup | S.IsRegular (g : H)} := by
    refine hΘ.1.comp (eZ).symm.continuous.continuousOn ?_
    intro h hh
    have hval : e ((eZ).symm h : G) = (h : H) :=
      congrArg Subtype.val ((eZ).apply_symm_apply h)
    change S.IsRegular (h : H) at hh
    rw [← hval] at hh
    exact (R.isRegular_toUnitsEquiv_iff S e he ((eZ).symm h : G)).mp hh
  have htest (f : H → ℂ) (hf : f ∈ TestFunction S 1) :
      Integrable (fun h : S.zeroGroup => f h * Θ ((eZ).symm h)) (μ.map eZ) ∧
      HasTraceOn (π').action S.zeroGroup (μ.map eZ) f
        (∫ h : S.zeroGroup, f h * Θ ((eZ).symm h) ∂(μ.map eZ)) := by
    let F := f ∘ e
    have hF : F ∈ TestFunction R η :=
      (R.fullSliceTestFunctionOfToUnitsEquiv S e he h₀ hs h₀' hs' ⟨f, hf⟩).property
    let fΘ : S.zeroGroup → ℂ := fun h => f h * Θ ((eZ).symm h)
    have hcomp : fΘ ∘ em = fun g : R.zeroGroup => F g * Θ g := by
      funext g
      change f (e (g : G)) * Θ ((eZ).symm (eZ g)) = f (e (g : G)) * Θ g
      rw [(eZ).symm_apply_apply]
    refine ⟨(integrable_map_equiv em fΘ).mpr (hcomp.symm ▸ hΘ.2.1 F hF), ?_⟩
    obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 F hF
    refine ⟨T, hT, ht.trans ?_, fun x => ?_⟩
    · exact ((integral_map_equiv em fΘ).trans (congrArg (fun q => ∫ g, q g ∂μ) hcomp)).symm
    · let q : S.zeroGroup → π.Space := fun h => f h • (π').action h x
      have hq : q ∘ em = fun g : R.zeroGroup => F g • π.action g x := by
        funext g
        change f (e (g : G)) • (π').action (eZ g : H) x = f (e (g : G)) • π.action g x
        rw [R.comapEquiv_symm_action_zeroGroupEquiv S e π]
      refine ⟨(integrable_map_equiv em q).mpr (hq.symm ▸ (hI x).1), (hI x).2.trans ?_⟩
      exact ((integral_map_equiv em q).trans (congrArg (fun p => ∫ g, p g ∂μ) hq)).symm
  exact ⟨hreg, fun _ hf => (htest _ hf).1, fun _ hf => (htest _ hf).2⟩

/-- For connected groups, the parameterized discrete-series predicate is preserved by
an equivalence identifying the linear realizations and daggers. -/
theorem isDiscreteSeriesOfParameter_toUnitsEquiv [ConnectedSpace G] [ConnectedSpace H]
    (hD : R.dagger = S.dagger) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
    {μ : Measure R.zeroGroup} (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π) :
    S.IsDiscreteSeriesOfParameter (R.subalgebraOfToUnitsEquiv S e he 𝔱)
      (R.cartanFormEquivOfToUnitsEquiv S e he 𝔱 lam) (μ.map eZ) π' := by
  obtain ⟨h𝔱, hparam, hregular, hμ, hirr, hds, η, Θ, hΘ, hformula⟩ := hπ
  let : μ.IsHaarMeasure := hμ
  have h𝔱' := R.isCompactCartan_subalgebraOfToUnitsEquiv S e he 𝔱 hD h𝔱
  refine ⟨h𝔱', R.isHarishChandraParameter_cartanFormEquivOfToUnitsEquiv S e he 𝔱 h𝔱.1 hparam,
    R.isRegularParameter_cartanFormEquivOfToUnitsEquiv S e he 𝔱 h𝔱.1 hregular,
    (eZ).isHaarMeasure_map μ,
    (π.isIrreducible_comap_iff e.symm.toMonoidHom e.symm.continuous e.symm.surjective).mpr hirr,
    ⟨R.isUnitaryOnZeroGroup_comapEquiv_symm S e π hds.1,
      R.hasLpCoefficients_comapEquiv_symm S e he π hD hds.2⟩,
    1, Θ ∘ (eZ).symm, ?_, R.isDiscreteSeriesCharacterFormula_toUnitsEquiv S e he 𝔱 hD h𝔱 hformula⟩
  exact R.isRegularCharacterFunction_toUnitsEquiv_of_fullSlice S e he π
    (R.zeroGroup_eq_top_of_isCompactCartan h𝔱) (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱)
    (S.zeroGroup_eq_top_of_isCompactCartan h𝔱') (S.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱') hΘ

end Langlands.RealReductive.RealReductiveGroup
