import Langlands.Representation.RealReductive.BlattnerModelGlobalization
import Langlands.Representation.RealReductive.BlattnerCartanTraceStatement
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitStatement
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityStatement
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalReductionProof

/-! # Identifying discrete series by their elliptic moments -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {lam ν : 𝔱 →ₗ[ℝ] ℂ} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} {π σ : HilbertRepresentation.{v,w} G}

/-- In a full norm-one group a discrete series has a regular character for the trivial
split character, assuming the discrete-series regular character theorem. -/
theorem exists_regularCharacter_of_full_discreteSeries
    (hchar : DiscreteSeriesRegularCharacterStatement.{u,v,w} R)
    (hR : R.IsInnerType) (hz : R.zeroGroup = ⊤) (hμ : μ.IsHaarMeasure)
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ) :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) π 1 μ Θ := by
  have hu : π.IsUnitary := fun a => hd.1 ⟨a, hz.symm ▸ Subgroup.mem_top a⟩
  have ha := R.isAdmissible_of_isIrreducible_isUnitary π hi hu
  obtain ⟨ω, _, hω⟩ := (irreducibleAdmissibleCharacters A G R π.toFrechet hi ha).1
  have hs (a : R.splitComponent) (x : π.Space) :
      π.action (a : G) x = (↑(((1 : R.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • x := by
    simp [R.splitComponent_coe_eq_one hz hR a]
  obtain ⟨Θ, hΘ, _⟩ := hchar hR μ hμ π 1 ω hi hd hs hω
  exact ⟨Θ, hΘ⟩

/-- The trace hypothesis labels the globalization with the prescribed regular parameter. -/
theorem RealReductiveGroup.IsBlattnerModel.exists_ofParameter
    {X : GKModule.{u,v,w} R} (hx : R.IsBlattnerModel 𝔱 lam X)
    (hcrit : StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R)
    (htrace : BlattnerCartanTraceStatement.{u,v,w} R)
    (hchar : DiscreteSeriesRegularCharacterStatement.{u,v,w} R)
    (hG : ConnectedSpace G) (ht : R.IsCompactCartan 𝔱)
    (hl : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam)
    (hμ : μ.IsHaarMeasure) :
    ∃ π : HilbertRepresentation.{v,w} G, R.IsDiscreteSeriesOfParameter 𝔱 lam μ π ∧
      X.IsEquivalent (GKModule.ofRepresentation π.toFrechet _ _
        (isHarishChandraModuleOf_harishChandra R π.toFrechet)) := by
  have hR := R.isInnerType_of_connectedSpace
  have hz := R.zeroGroup_eq_top_of_isCompactCartan ht
  obtain ⟨π, hi, hu, hd, he⟩ := hx.exists_discreteSeries hcrit hR hz μ hμ
  obtain ⟨Θ, hΘ⟩ := exists_regularCharacter_of_full_discreteSeries hchar hR hz hμ hi hd
  have hs := he.hasBlattnerSpectrum ht hx.2.2.2.2.1
  exact ⟨π, ⟨ht, hl, hr, hμ, hi, hd, 1, Θ, hΘ,
    htrace hG 𝔱 ht lam hl hr μ hμ π hi hu _ _ (isHarishChandraModuleOf_harishChandra R π.toFrechet)
      hs Θ hΘ⟩, he⟩

omit [BorelSpace R.zeroGroup] in
/-- The elliptic moment only uses values on regular elements of the compact Cartan. -/
theorem RealReductiveGroup.cartanMoment_congr (hz : R.zeroGroup = ⊤)
    [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    (μ : Measure R.zeroGroup) (τ : Measure (R.compactCartanSubgroup 𝔱)) (f : G → ℂ)
    {Θ Ψ : R.zeroGroup → ℂ}
    (he : ∀ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup 𝔱 →
      R.IsRegular (g : G) → Θ g = Ψ g) :
    R.cartanMoment hz 𝔱 μ τ f Θ = R.cartanMoment hz 𝔱 μ τ f Ψ := by
  apply setIntegral_congr_fun ((R.isOpen_regularSet.preimage continuous_subtype_val).measurableSet)
  intro t ht
  dsimp only
  rw [he ((R.fullSliceEquiv hz).symm (t : G)) t.property ht]

/-- By elliptic orthogonality, agreeing on the regular compact Cartan forces equivalence
of discrete series. -/
theorem isEquivalent_of_cartan_eq (horth : DiscreteEllipticOrthogonalityStatement.{u,v,w} R)
    (hG : ConnectedSpace G) (ht : R.IsCompactCartan 𝔱) (hμ : μ.IsHaarMeasure)
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    (hi' : σ.IsIrreducible) (hd' : IsDiscreteSeries R σ μ)
    {Θ Ψ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (hΨ : IsRegularCharacterFunction (R := R) σ 1 μ Ψ)
    (he : ∀ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup 𝔱 →
      R.IsRegular (g : G) → Θ g = Ψ g) : π.IsEquivalent σ := by
  let B := R.compactCartanSubgroup 𝔱
  let : T2Space G := R.t2Space
  let : CompactSpace B := R.compactSpace_compactCartanSubgroup ht
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let τ : Measure B := Measure.haarMeasure ⊤
  have htau : τ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hprob : IsProbabilityMeasure τ := ⟨Measure.haarMeasure_self⟩
  have hz := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hopen : IsOpen {x : π.toFrechet.Space | x ≠ 0} := isOpen_ne
  let : Nontrivial π.Space := hi.1
  obtain ⟨y, hy⟩ := exists_ne (0 : π.Space)
  obtain ⟨x, hx, hx0⟩ := (dense_harishChandraSpace R π.toFrechet).exists_mem_open hopen ⟨y, hy⟩
  have hk := HarishChandraSpace.kFinite hx
  have hself : π.IsEquivalent π := ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  have hm := (horth hG hz 𝔱 ht μ hμ τ htau hprob π π hi hd hi hd x hk hx0 Θ hΘ).mpr hself
  apply (horth hG hz 𝔱 ht μ hμ τ htau hprob π σ hi hd hi' hd' x hk hx0 Ψ hΨ).mp
  rwa [← RealReductiveGroup.cartanMoment_congr hz μ τ _ he]

/-- The orbit and orthogonality hypotheses identify two discrete series whose regular
parameters are conjugate. -/
theorem isEquivalent_of_weylConjugate_ofParameter
    (horbit : CompactCartanFormulaOrbitStatement R)
    (horth : DiscreteEllipticOrthogonalityStatement.{u,v,w} R)
    (hG : ConnectedSpace G) (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    (hσ : R.IsDiscreteSeriesOfParameter 𝔱 ν μ σ) (hc : R.IsWeylConjugate 𝔱 lam ν) :
    π.IsEquivalent σ := by
  obtain ⟨ht, hl, hr, hμ, hi, hd, χ, Θ, hΘ, hf⟩ := hπ
  obtain ⟨_, hl', hr', _, hi', hd', ψ, Ψ, hΨ, hf'⟩ := hσ
  have hz := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hone (ξ : R.splitComponent →* ℂˣ) : ξ = 1 := by
    ext a
    have ha : a = 1 := Subtype.ext (R.splitComponent_coe_eq_one hz R.isInnerType_of_connectedSpace a)
    simp [ha]
  rw [hone χ] at hΘ
  rw [hone ψ] at hΨ
  exact isEquivalent_of_cartan_eq horth hG ht hμ hi hd hi' hd' hΘ hΨ
    ((horbit 𝔱 ht lam hl hr ν hl' hr' Θ Ψ hf hf').mpr hc)

end Langlands.RealReductive
