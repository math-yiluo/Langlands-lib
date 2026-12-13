import Langlands.Representation.RealReductive.RegularCartanCharacterRoundTrip
import Langlands.Representation.RealReductive.LocalTraceTranslation
import Langlands.Representation.RealReductive.FullSliceLocalTraceCovariance

/-! # The translation round trip on local regular trace densities -/

open MeasureTheory

noncomputable section

open Filter Set Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators Classical ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "N" => Fintype.card W

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {ν : Measure R.zeroGroup} [ν.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {π D F δ σ : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ D.Space]
  [FiniteDimensional ℂ F.Space] {Θ Θ' Θ'' : G → ℂ}

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
/-- The eigenfunction germs give smooth local tests inside the regular set. -/
theorem hasSmoothLocalCharacterGerms_of_regularEigenfunctionGerms
    (hR : R.IsInnerType) {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hΘ : HasRegularEigenfunctionGerms Θ (R.expChartCentralCharacter ξ)) :
    R.HasSmoothLocalCharacterGerms Θ := by
  let := R.t2Space
  intro x hx
  obtain ⟨f, hf, _, _⟩ := hΘ x (R.isHarishChandraRegular_of_isRegular hR hx)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hf
  exact ⟨⟨V ∩ R.regularSet, hVo.inter R.isOpen_regularSet⟩, ⟨hxV, hx⟩,
    inter_subset_right, f, fun _ hy => hV hy.1⟩

/-- Comparison characters at the shifts of every Weyl translate of `Λ`. -/
def cartanShiftCharacters (h𝔱 : R.IsCartanSubalgebra 𝔱) (Λ : H →ₗ[ℂ] ℂ)
    {J : Type j} (shift : (H →ₗ[ℂ] ℂ) → J → H →ₗ[ℂ] ℂ)
    (k : W × J) : R.envelopingCenter →ₐ[ℂ] ℂ :=
  R.cartanSliceParameterCharacter h𝔱 (shift (k.1.val Λ) k.2)

set_option maxHeartbeats 1000000 in
/-- One primary derivative can test the Weyl orbit of the target on a finite
family of shifts at every point of the initial parameter orbit. -/
theorem exists_primaryDerivative_of_cartanShifts [ConnectedSpace G] [Fintype W]
    (h₀ : R.zeroGroup = ⊤) (hR : R.IsInnerType) (hs : R.lieSplitComponent = ⊥)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) (Λ Λ' : H →ₗ[ℂ] ℂ)
    {J : Type j} [Finite J] (shift : (H →ₗ[ℂ] ℂ) → J → H →ₗ[ℂ] ℂ)
    (him : R.IsAdmissibleHilbertTensoringImage π F δ (R.cartanSliceParameterCharacter h𝔱 Λ'))
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {b : ℝ} (hb : HasKTypeMultiplicityBound R π b)
    (hΘ : IsLocalRegularTraceDensity π χ ν Θ) (hgerm : R.HasSmoothLocalCharacterGerms Θ)
    (hΘ' : IsLocalRegularTraceDensity δ χ ν Θ') :
    ∃ p : R.envelopingCenter, (∀ α : H →ₗ[ℂ] ℂ, (∃ t : W, t.val α = Λ) →
      ∀ i, R.cartanSliceParameterCharacter h𝔱 (shift α i) p =
        if ∃ s : W, s.val (shift α i) = Λ' then 1 else 0) ∧
      IsLocalTensorCharacterDerivative F (fun y : R.zeroGroup => Θ y)
        (cartanPrimaryProjector N p) Θ' := by
  let ψ := R.cartanShiftCharacters h𝔱 Λ shift
  obtain ⟨p, hp, hψ, hd⟩ := him.exists_primaryDerivative hR h₀ hs hadm hgen hb hΘ hgerm hΘ'
    ψ N (Fintype.card_ne_zero)
  refine ⟨p, ?_, hd⟩
  rintro α ⟨t, ht⟩ i
  have he : (t⁻¹ : W).val Λ = α := t.val.symm_apply_eq.mpr ht.symm
  split
  · rename_i h
    rw [(R.cartanSliceParameterCharacter_eq_iff h𝔱 _ _).mpr h, hp]
  · rename_i h
    have hz := hψ (t⁻¹, i)
    simp only [ψ, cartanShiftCharacters, he] at hz
    exact hz (mt (R.cartanSliceParameterCharacter_eq_iff h𝔱 _ _).mp h)

variable {K : Type i} [Fintype K]

set_option maxHeartbeats 2000000 in
/-- The local trace density of an admissible translation to a regular parameter
and back is the stabilizer multiple at a regular point fixing the Cartan. -/
theorem localRegularTraceDensity_roundTrip [ConnectedSpace G] [Fintype W]
    (h₀ : R.zeroGroup = ⊤) (hR : R.IsInnerType) (hs : R.lieSplitComponent = ⊥) (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {X : H} (hX : IsRealRegular H X) (B : SortedWeightBasis H X) (C : WeightBasis H)
    {g : G} (hg : R.IsRegular g) (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (μ : K → H →ₗ[ℂ] ℂ)
    (hreg : Function.Injective fun w : W => w.val Λ₁) (h : IsUniqueWallShift W Λ₀ Λ₁ μ)
    (c d : K → ℂ) (hcd : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → c i * d i = 1)
    (htD : R.HasCartanSliceTraceSum D g (-μ) c) (htF : R.HasCartanSliceTraceSum F g μ d)
    (hup : R.IsAdmissibleHilbertTensoringImage π D δ (R.cartanSliceParameterCharacter h𝔱 Λ₁))
    (hdown : R.IsAdmissibleHilbertTensoringImage δ F σ (R.cartanSliceParameterCharacter h𝔱 Λ₀))
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {b : ℝ} (hb : HasKTypeMultiplicityBound R π b)
    (hΘ : IsLocalRegularTraceDensity π χ ν Θ) (hΘ' : IsLocalRegularTraceDensity δ χ ν Θ')
    (hΘ'' : IsLocalRegularTraceDensity σ χ ν Θ'')
    (heig : HasRegularEigenfunctionGerms Θ
      (R.expChartCentralCharacter (R.cartanSliceParameterCharacter h𝔱 Λ₀))) :
    Θ'' g = ((Finset.univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) * Θ g := by
  obtain ⟨p, hp, hu⟩ := R.exists_primaryDerivative_of_cartanShifts h₀ hR hs h𝔱 Λ₀ Λ₁
    (fun α i => α - μ i) hup hadm hgen hb hΘ
    (R.hasSmoothLocalCharacterGerms_of_regularEigenfunctionGerms hR heig) hΘ'
  have hgerm : R.HasSmoothLocalCharacterGerms Θ' := by
    intro x hx
    obtain ⟨U, hxU, hU, f, _, he⟩ := hu x hx
    exact ⟨U, hxU, hU, rightRegularTestEnvelopingAction
      (R.chartEnvelopingHom (cartanPrimaryProjector N p).val) f, he.symm⟩
  obtain ⟨q, hq, hd⟩ := R.exists_primaryDerivative_of_cartanShifts h₀ hR hs h𝔱 Λ₀ Λ₀
    (fun α (k : K × K) => α - μ k.1 + μ k.2) hdown hup.1 (hup.isFinitelyGenerated hgen)
    (hup.hasKTypeMultiplicityBound hadm hb) hΘ' hgerm hΘ''
  let := R.t2Space
  refine R.localTensorCharacterDerivative_roundTrip h₀ hR h𝔱 hX B C hg hfix Λ₀ Λ₁ μ hreg h
    c d hcd htD htF p q hp (fun α ha i j => hq α ha (i, j)) heig ?_ hu hd
  exact fun _ hy => ⟨R.regularSet, R.isOpen_regularSet, hy,
    fun _ a hx _ => R.localRegularTraceDensity_conj h₀ hs hΘ' a hx⟩

end Langlands.RealReductive.RealReductiveGroup
