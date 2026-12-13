import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationReductionStatement
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesLowestKTypeReductionProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentreAction
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.TraceSubquotient

/-! # Parametrization from Blattner models and elliptic moments -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private map_envelopingAction_of_intertwines from
  Langlands.Representation.RealReductive.TensorHarishChandraCenter

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- On a full inner-type group, equivalent Hilbert representations have the same
regular character on the regular locus, even for separately chosen split characters. -/
theorem HilbertRepresentation.IsEquivalent.eqOn_regularCharacter
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} {π σ : HilbertRepresentation.{v, w} G}
    {η ψ : R.splitComponent →* ℂˣ} {Θ Ψ : R.zeroGroup → ℂ}
    (he : π.IsEquivalent σ) (hR : R.IsInnerType) (hz : R.zeroGroup = ⊤)
    (hμ : μ.IsHaarMeasure) (hΘ : IsRegularCharacterFunction (R := R) π η μ Θ)
    (hΨ : IsRegularCharacterFunction (R := R) σ ψ μ Ψ) :
    Set.EqOn Θ Ψ {g : R.zeroGroup | R.IsRegular (g : G)} := by
  have hη : η = ψ := by
    apply MonoidHom.ext
    intro a
    have ha : a = 1 := Subtype.ext (R.splitComponent_coe_eq_one hz hR a)
    rw [ha, map_one, map_one]
  subst η
  obtain ⟨e, he⟩ := he
  refine (normOneRegularCharacter hz hR μ hμ σ ψ).1 Θ Ψ ⟨hΘ.1, hΘ.2.1, ?_⟩ hΨ
  intro f hf
  exact hasTraceOn_of_continuousLinearEquiv π.action σ.action R.zeroGroup μ f _ e
    (fun g x => (he g x).symm) (hΘ.2.2 f hf)

/-- The compact Cartan orbit criterion recovers conjugacy from equivalence. -/
theorem isWeylConjugate_of_isEquivalent_ofParameter
    [ConnectedSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    {lam ν : 𝔱 →ₗ[ℝ] ℂ} {π σ : HilbertRepresentation.{v, w} G}
    (horbit : CompactCartanFormulaOrbitStatement R)
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    (hσ : R.IsDiscreteSeriesOfParameter 𝔱 ν μ σ) (he : π.IsEquivalent σ) :
    R.IsWeylConjugate 𝔱 lam ν := by
  obtain ⟨ht, hl, hr, hμ, _, _, η, Θ, hΘ, hf⟩ := hπ
  obtain ⟨_, hl', hr', _, _, _, ψ, Ψ, hΨ, hf'⟩ := hσ
  have heq := he.eqOn_regularCharacter R.isInnerType_of_connectedSpace
    (R.zeroGroup_eq_top_of_isCompactCartan ht) hμ hΘ hΨ
  exact (horbit 𝔱 ht lam hl hr ν hl' hr' Θ Ψ hf hf').mp (fun _ _ hg => heq hg)

/-- Realization, exhaustion, equivalence and both central actions from the
construction, trace and moment hypotheses. -/
theorem semisimpleDiscreteSeriesParametrizationReduction (R : RealReductiveGroup A G) :
    SemisimpleDiscreteSeriesParametrizationReductionStatement.{u, v, w} R := by
  intro hbuild hcover hdesc hcrit htrace horbit hcusp hmoment horth hchar
    hG _ _ _ _ μ hμ 𝔱 ht
  have hreg : DiscreteSeriesRegularCharacterStatement.{u, v, w} R := hchar
  have hreal : R.HasDiscreteSeriesParameterRealization.{u, v, w} 𝔱 μ := by
    intro lam hl hr
    obtain ⟨X, hx⟩ := exists_blattnerModel_of_cover hbuild hcover hdesc hG ht hl hr
    obtain ⟨π, hπ, _⟩ := hx.exists_ofParameter hcrit htrace hreg hG ht hl hr hμ
    exact ⟨π, hπ⟩
  have hZ := R.center_le_compactCartanSubgroup 𝔱
  refine ⟨?_, fun lam hl => hreal lam hl.1 hl.2, ?_, ?_, hZ, ?_⟩
  · intro π hi hd
    obtain ⟨lam, hπ⟩ := R.hasDiscreteSeriesParameterExhaustion_of_cartanMoments ht hμ
      hreal hcusp hmoment horth π hi hd
    exact ⟨lam, ⟨hπ.2.1, hπ.2.2.1⟩, hπ⟩
  · intro lam ν π σ hπ hσ
    exact ⟨isWeylConjugate_of_isEquivalent_ofParameter horbit hπ hσ,
      isEquivalent_of_weylConjugate_ofParameter horbit horth hG hπ hσ⟩
  · intro lam π hπ
    have h := isHarishChandraModuleOf_harishChandra R π.toFrechet
    obtain ⟨X, hx, e, _, he⟩ := exists_equivalent_blattnerModel_ofParameter hbuild hcover
      hdesc hcrit htrace horbit horth hreg hG hπ h
    obtain ⟨χ, hχ, hz⟩ := hx.2.2.2.2.2
    refine ⟨_, _, χ, h, hχ, ?_⟩
    intro z
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hxz := DFunLike.congr_fun (hz z) x
    change UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x = χ z • x at hxz
    have hez := map_envelopingAction_of_intertwines X.lieAction
      (harishChandraLieAction R π.toFrechet) e.toLinearMap he z.val x
    rw [hxz] at hez
    exact hez.symm.trans (map_smul e.toLinearMap (χ z) x)
  · intro lam π hπ
    exact discreteSeriesParameterCentreAction R (R.zeroGroup_eq_top_of_isCompactCartan ht)
      R.isInnerType_of_connectedSpace (compactCartanExponential R) hZ hπ

end Langlands.RealReductive
