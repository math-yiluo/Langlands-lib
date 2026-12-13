import Langlands.Representation.RealReductive.CartanPrimaryRoundTrip
import Langlands.Representation.RealReductive.LimitLocalTraceDensity
import Langlands.Representation.RealReductive.TensorKTypeMultiplicityBound

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {π F δ : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
  {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
  {ζ : R.envelopingCenter →ₐ[ℂ] ℂ}
  {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- Replace the central element by the primary polynomial while retaining the
same operator on Harish-Chandra vectors and the same comparison values. -/
def TensoringCharacterProjector.primary
    (p : TensoringCharacterProjector (R := R) (π := π) (δ := δ) (F := F) ρδ dδ ζ ψ)
    (n : ℕ) (hn : n ≠ 0) :
    TensoringCharacterProjector (R := R) (π := π) (δ := δ) (F := F) ρδ dδ ζ ψ := by
  let T := harishChandraCenterAction R (F.tensorFiniteDimensional π).toFrechet
  have he : T (cartanPrimaryProjector n p.centerElement) = T p.centerElement := by
    rw [map_cartanPrimaryProjector T n, cartanPrimaryProjector_of_idempotent p.idempotent hn]
  refine { p with
    centerElement := cartanPrimaryProjector n p.centerElement
    idempotent := he.symm ▸ p.idempotent
    range_eq := p.range_eq.trans (congrArg LinearMap.range he.symm)
    character_eq_one := ?_
    comparison_eq_zero := ?_ }
  · rw [map_cartanPrimaryProjector ζ n, p.character_eq_one]
    simp [cartanPrimaryProjector, hn]
  · intro j hj
    rw [map_cartanPrimaryProjector (ψ j) n, p.comparison_eq_zero j hj]
    simp [cartanPrimaryProjector, hn]

end Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

variable (R) in
/-- The character density near each regular point is represented by a smooth compact test. -/
def HasSmoothLocalCharacterGerms (Θ : G → ℂ) : Prop :=
  ∀ x ∈ R.regularSet, ∃ U : Opens G, x ∈ U ∧
    (U : Set G) ⊆ R.regularSet ∧ ∃ q : Test, EqOn q.val Θ U

variable {π F δ : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {ζ : R.envelopingCenter →ₐ[ℂ] ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- Finite generation passes from an admissible seed to its full translation. -/
theorem IsAdmissibleHilbertTensoringImage.isFinitelyGenerated
    (h : R.IsAdmissibleHilbertTensoringImage π F δ ζ)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated) :
    (hilbertGKModule R δ).IsFinitelyGenerated := by
  obtain ⟨_, f, hfinj, _, hfLie, _⟩ := h
  let X := hilbertGKModule R π
  let E := hilbertGKModule R F
  let : FiniteDimensional ℂ F.toFrechet.Space := (inferInstance : FiniteDimensional ℂ F.Space)
  let : FiniteDimensional ℂ E.Space :=
    FiniteDimensional.of_injective (harishChandraSpace R F.toFrechet).subtype Subtype.val_injective
  have hTensor : (X.tensor E).IsFinitelyGenerated := moduleFinite_tensorLieAction
    X.lieAction E.lieAction hgen
  exact GKModule.isFinitelyGenerated_of_injective (X := hilbertGKModule R δ)
    (Y := X.tensor E) f hfLie hfinj hTensor

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}

set_option backward.isDefEq.respectTransparency false in
/-- A primary polynomial of any positive order in the separating central element
gives a local trace density of the translation by central differentiation. -/
theorem IsAdmissibleHilbertTensoringImage.exists_primaryLocalRegularTraceDensity
    [ConnectedSpace G] (h : R.IsAdmissibleHilbertTensoringImage π F δ ζ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    {Θ : G → ℂ} (hΘ : IsLocalRegularTraceDensity π χ μ Θ)
    (hgerm : R.HasSmoothLocalCharacterGerms Θ)
    {J : Type i} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ) (n : ℕ) (hn : n ≠ 0) :
    ∃ (z : R.envelopingCenter) (Θ' : G → ℂ), ζ z = 1 ∧
      (∀ j, ψ j ≠ ζ → ψ j z = 0) ∧ IsLocalRegularTraceDensity δ χ μ Θ' ∧
      IsLocalTensorCharacterDerivative F (fun g : R.zeroGroup => Θ g) (cartanPrimaryProjector n z) Θ' := by
  let hπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let hF := isHarishChandraModuleOf_harishChandra R F.toFrechet
  let hδ := isHarishChandraModuleOf_harishChandra R δ.toFrechet
  obtain ⟨p⟩ := nonempty_tensoringCharacterProjector_of_moduleFinite
    hadm hgen hδ hπ hF ζ ψ h.2
  have hTensorGerm (x : G) (hx : x ∈ R.regularSet) :
      ∃ U : Opens G, x ∈ U ∧ (U : Set G) ⊆ R.regularSet ∧ ∃ q : Test,
        ∀ g : R.zeroGroup, (g : G) ∈ U →
          q.val g = Θ g * Matrix.trace (F.finiteDimensionalMatrix g) := by
    obtain ⟨U, hxU, hU, q, hq⟩ := hgerm x hx
    let b : G → ℂ := fun g => q.val g * Matrix.trace (F.finiteDimensionalMatrix g)
    have hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b := contDiff_mul.comp_contMDiff
      (q.property.1.prodMk_space (R.contMDiff_trace_finiteDimensionalMatrix F))
    exact ⟨U, hxU, hU, ⟨b, hb, q.property.2.mul_right⟩,
      fun g hg => congrArg (fun c => c * Matrix.trace (F.finiteDimensionalMatrix g)) (hq hg)⟩
  obtain ⟨Θ', hΘ', hderivative⟩ := (p.primary n hn).exists_isLocalRegularTraceDensity_of_localCharacter
    hR h₀ hs hδ
    (fun x hx => let ⟨U, hxU, _, hU⟩ := hΘ.2 x hx; ⟨U, hxU, hU⟩) hTensorGerm
    (fun f => isTraceClass_integrated_sliceTest R hR δ (h.hasKTypeMultiplicityBound hadm hC) μ f)
  exact ⟨p.centerElement, Θ', p.character_eq_one, p.comparison_eq_zero, hΘ', hderivative⟩

set_option backward.isDefEq.respectTransparency false in
/-- A translation of a seed with a locally smooth trace density has a local
trace density given by the derivative of the tensor character germ. -/
theorem IsAdmissibleHilbertTensoringImage.exists_localRegularTraceDensity
    [ConnectedSpace G] (h : R.IsAdmissibleHilbertTensoringImage π F δ ζ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    {Θ : G → ℂ} (hΘ : IsLocalRegularTraceDensity π χ μ Θ)
    (hgerm : R.HasSmoothLocalCharacterGerms Θ)
    {J : Type i} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ) :
    ∃ (z : R.envelopingCenter) (Θ' : G → ℂ), ζ z = 1 ∧
      (∀ j, ψ j ≠ ζ → ψ j z = 0) ∧ IsLocalRegularTraceDensity δ χ μ Θ' ∧
      IsLocalTensorCharacterDerivative F (fun g : R.zeroGroup => Θ g) z Θ' := by
  simpa only [cartanPrimaryProjector, pow_one, sub_sub_cancel] using
    h.exists_primaryLocalRegularTraceDensity hR h₀ hs hadm hgen hC hΘ hgerm ψ 1 one_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- A density produced by central differentiation can be used as the seed
density for a further finite-dimensional translation. -/
theorem IsAdmissibleHilbertTensoringImage.exists_localRegularTraceDensity_of_derivative
    [ConnectedSpace G] (h : R.IsAdmissibleHilbertTensoringImage π F δ ζ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    {Θ : G → ℂ} (hΘ : IsLocalRegularTraceDensity π χ μ Θ)
    {E : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ E.Space]
    {θ : R.zeroGroup → ℂ} {a : R.envelopingCenter}
    (hderivative : IsLocalTensorCharacterDerivative E θ a Θ)
    {J : Type i} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ) :
    ∃ (z : R.envelopingCenter) (Θ' : G → ℂ), ζ z = 1 ∧
      (∀ j, ψ j ≠ ζ → ψ j z = 0) ∧ IsLocalRegularTraceDensity δ χ μ Θ' ∧
      IsLocalTensorCharacterDerivative F (fun g : R.zeroGroup => Θ g) z Θ' := by
  refine h.exists_localRegularTraceDensity hR h₀ hs hadm hgen hC hΘ ?_ ψ
  intro x hx
  obtain ⟨U, hxU, hU, q, _, hEq⟩ := hderivative x hx
  exact ⟨U, hxU, hU, rightRegularTestEnvelopingAction (R.chartEnvelopingHom a.val) q, hEq.symm⟩

/-- On a full slice the local trace density of a fixed representation is
unique on the regular set. -/
theorem eqOn_regularSet_of_isLocalRegularTraceDensity
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {Θ Θ' : G → ℂ} (hΘ : IsLocalRegularTraceDensity π χ μ Θ)
    (hΘ' : IsLocalRegularTraceDensity π χ μ Θ') : EqOn Θ Θ' R.regularSet := by
  intro x hx
  obtain ⟨U, hxU, hU, hu⟩ := hΘ.2 x hx
  obtain ⟨V, hxV, _, hv⟩ := hΘ'.2 x hx
  have hsub : (U : Set G) ∩ V ⊆ R.regularSet := inter_subset_left.trans hU
  refine R.eqOn_of_fullSlice_test_integrals (χ := χ) (μ := μ) h₀ hs (U.isOpen.inter V.isOpen)
    (hΘ.1.mono hsub) (hΘ'.1.mono hsub) ?_ (show x ∈ (U : Set G) ∩ V from ⟨hxU, hxV⟩)
  intro f hf
  obtain ⟨hi, T, _, ht, hT⟩ := hu f (hf.trans inter_subset_left)
  obtain ⟨hi', T', _, ht', hT'⟩ := hv f (hf.trans inter_subset_right)
  have he : T = T' := ContinuousLinearMap.ext fun y => (hT y).2.trans (hT' y).2.symm
  exact ⟨hi, hi', ht.symm.trans ((congrArg operatorTrace he).trans ht')⟩

set_option backward.isDefEq.respectTransparency false in
/-- The primary derivative may be computed against a fixed density of the
translated module even when the comparison characters vary. -/
theorem IsAdmissibleHilbertTensoringImage.exists_primaryDerivative
    [ConnectedSpace G] (h : R.IsAdmissibleHilbertTensoringImage π F δ ζ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    {Θ Θ' : G → ℂ} (hΘ : IsLocalRegularTraceDensity π χ μ Θ)
    (hgerm : R.HasSmoothLocalCharacterGerms Θ) (hΘ' : IsLocalRegularTraceDensity δ χ μ Θ')
    {J : Type i} [Finite J] (ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ) (n : ℕ) (hn : n ≠ 0) :
    ∃ z : R.envelopingCenter, ζ z = 1 ∧ (∀ j, ψ j ≠ ζ → ψ j z = 0) ∧
      IsLocalTensorCharacterDerivative F (fun g : R.zeroGroup => Θ g) (cartanPrimaryProjector n z) Θ' := by
  obtain ⟨z, Φ, hz, hψ, hΦ, hder⟩ :=
    h.exists_primaryLocalRegularTraceDensity hR h₀ hs hadm hgen hC hΘ hgerm ψ n hn
  have he := eqOn_regularSet_of_isLocalRegularTraceDensity h₀ hs hΘ' hΦ
  refine ⟨z, hz, hψ, fun x hx => ?_⟩
  obtain ⟨U, hxU, hU, q, hq, heq⟩ := hder x hx
  exact ⟨U, hxU, hU, q, hq, (he.mono hU).trans heq⟩

end Langlands.RealReductive.RealReductiveGroup
