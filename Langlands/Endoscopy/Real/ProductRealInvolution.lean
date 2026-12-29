import Langlands.Endoscopy.Real.ProductRealComponentModel
import Langlands.Representation.RealReductive.ReductiveRealizationHarishChandraSpace
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar

/-! # Pullback of discrete series characters along involutions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean LinearLieGroup
open scoped RealReductive ContDiff Manifold
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (hz : R.zeroGroup = ⊤)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G}
  {Θ : R.zeroGroup → ℂ} (σ : G ≃ₜ* G) (hinv : Function.Involutive σ)

/-- An automorphism of the full norm-one slice, expressed in its own coordinates. -/
def sliceAction (hz : R.zeroGroup = ⊤) (σ : G ≃ₜ* G) : R.zeroGroup ≃ₜ* R.zeroGroup :=
  (R.fullSliceEquiv hz).trans (σ.trans (R.fullSliceEquiv hz).symm)

@[simp] theorem coe_sliceAction (g : R.zeroGroup) : (sliceAction hz σ g : G) = σ (g : G) := rfl

include hinv in
theorem measurePreserving_sliceAction : MeasurePreserving (sliceAction hz σ) μ μ := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  exact RankinSelberg.measurePreserving_involutive_automorphism _
    (fun g => Subtype.ext (hinv (g : G))) μ

local notation "πσ" => π.comap σ.toMulEquiv.toMonoidHom σ.continuous

include hz hinv in
theorem DiscreteTerm.discrete_pullback (hπ : DiscreteTerm R μ π Θ) :
    IsDiscreteSeries R (πσ) μ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let e := R.fullSliceEquiv hz
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have hm : ν.comap (Subtype.val : R.zeroGroup → G) = μ :=
    e.toHomeomorph.isOpenEmbedding.measurableEmbedding.comap_map μ
  have hd := hπ.discrete
  rw [← hm] at hd ⊢
  obtain ⟨hu,hL⟩ := (discreteSeriesHilbertCoefficients R inferInstance hz ν inferInstance π
    hπ.irreducible).mp hd
  have hi : (πσ).IsIrreducible := (π.isIrreducible_comap_iff _ σ.continuous σ.surjective).mpr
    hπ.irreducible
  refine (discreteSeriesHilbertCoefficients R inferInstance hz ν inferInstance _ hi).mpr
    ⟨fun g => hu (σ g),fun x y => ?_⟩
  exact (hL x y).comp_measurePreserving
    (RankinSelberg.measurePreserving_involutive_automorphism σ hinv ν)

/-- Smoothness is for the exponential atlas of the given real group. -/
def SmoothMap (R : RealReductiveGroup A G) (σ : G → G) : Prop :=
  letI := moduleNormedRing A
  letI := moduleNormedAlgebra A
  letI := R.expChartedSpace
  ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ σ

variable (hs : R.lieSplitComponent = ⊥) (hsm : SmoothMap R σ)
  (hr : ∀ g : G, R.IsRegular g → R.IsRegular (σ g))

include hz hs hsm in
theorem test_comp {f : G → ℂ} (hf : f ∈ TestFunction R 1) :
    f ∘ σ ∈ TestFunction R 1 := by
  rw [R.mem_testFunction_of_fullSlice hz hs] at hf ⊢
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  exact ⟨ContMDiff.comp hf.1 hsm,hf.2.comp_homeomorph σ.toHomeomorph⟩

include hinv hs hsm hr in
set_option maxHeartbeats 800000 in
theorem DiscreteTerm.pullback (hπ : DiscreteTerm R μ π Θ) :
    DiscreteTerm R μ (πσ) (Θ ∘ sliceAction hz σ) := by
  let e := sliceAction hz σ
  have he : Function.Involutive e := fun g => Subtype.ext (hinv (g : G))
  let em := e.toHomeomorph.toMeasurableEquiv
  have hm : μ.map em = μ := (measurePreserving_sliceAction hz σ hinv).map_eq
  have hcont : ContinuousOn (Θ ∘ e) {g : R.zeroGroup | R.IsRegular (g : G)} :=
    hπ.character.1.comp e.continuous.continuousOn (fun g hg => hr (g : G) hg)
  refine ⟨(π.isIrreducible_comap_iff _ σ.continuous σ.surjective).mpr hπ.irreducible,
    hπ.discrete_pullback hz σ hinv,hcont,?_⟩
  have htest (f : G → ℂ) (hf : f ∈ TestFunction R 1) :
      Integrable (fun g : R.zeroGroup => f g * Θ (e g)) μ ∧
      HasTraceOn (πσ).action R.zeroGroup μ f (∫ g : R.zeroGroup, f g * Θ (e g) ∂μ) := by
    let F := f ∘ σ
    have hF : F ∈ TestFunction R 1 := test_comp hz σ hs hsm hf
    let q : R.zeroGroup → ℂ := fun g => f g * Θ (e g)
    have hq : q ∘ em = fun g : R.zeroGroup => F g * Θ g := by
      funext g
      change F g * Θ (e (e g)) = _
      rw [he g]
    have hI := integrable_map_equiv (μ := μ) em q
    have hT := integral_map_equiv (μ := μ) em q
    rw [hm,hq] at hI
    rw [hm] at hT
    have hTq := hT.trans (congrArg (fun q => ∫ g, q g ∂μ) hq)
    obtain ⟨T,hT',ht,hx⟩ := hπ.character.2.2 F hF
    refine ⟨hI.mpr (hπ.character.2.1 F hF),T,hT',ht.trans hTq.symm,fun x => ?_⟩
    let Q : R.zeroGroup → π.Space := fun g => f g • (πσ).action g x
    have hQ : Q ∘ em = fun g : R.zeroGroup => F g • π.action g x := by
      funext g
      change F g • π.action (σ (σ (g : G))) x = _
      rw [hinv (g : G)]
    have hJ := integrable_map_equiv (μ := μ) em Q
    have hS := integral_map_equiv (μ := μ) em Q
    rw [hm,hQ] at hJ
    rw [hm] at hS
    have hSQ := hS.trans (congrArg (fun Q => ∫ g, Q g ∂μ) hQ)
    exact ⟨hJ.mpr (hx x).1,(hx x).2.trans hSQ.symm⟩
  exact ⟨fun _ hf => (htest _ hf).1,fun _ hf => (htest _ hf).2⟩

attribute [local instance] connectedComponentNormal
variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hc : R.IsConnectedRealPoints)
  (ht : R.IsCompactCartan 𝔥) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
local notation "H" => Subgroup.connectedComponentOfOne G

include hinv hsm hr hc ht in
/-- Invariance on one compact Cartan gives a unitary intertwiner on the original space. -/
theorem DiscreteTerm.intertwiner (hπ : DiscreteTerm R μ π Θ)
    (he : ∀ t : R.cartanSubgroup 𝔥, R.IsRegular (t : G) →
      Θ (sliceAction (Frame.compact_zeroGroup hc ht) σ t.val) = Θ t.val) :
    ∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (σ g) (U x) := by
  let h₀ := Frame.compact_zeroGroup hc ht
  have hσ := hπ.pullback h₀ σ hinv (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) hsm hr
  obtain ⟨ρ,hp,hq⟩ := hπ.common_summand h₀ ht hσ 1
    (fun t ht => by rw [one_mul,Function.comp_apply,he t ht])
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨e,he'⟩ := hp.model hc ht hπ.irreducible (hπ.unitary h₀)
  obtain ⟨f,hf⟩ := hq.model hc ht hσ.irreducible (hσ.unitary h₀)
  refine ⟨e.trans f.symm,fun g x => ?_⟩
  apply f.injective
  change f (f.symm (e (π.action g x))) = f ((πσ).action g (f.symm (e x)))
  rw [hf,he',f.apply_symm_apply,f.apply_symm_apply]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
