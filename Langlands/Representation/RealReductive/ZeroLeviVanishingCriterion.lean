import Langlands.Representation.RealReductive.CuspidalVanishingStatement
import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing
import Langlands.Representation.RealReductive.ZeroLeviRegularCriterion

/-! # Discrete series from the regular model and cusp space vanishing -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Analysis Langlands.Archimedean
open scoped InnerProductSpace

universe u v w

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A nonzero diagonal coefficient at the identity suffices to rule out vanishing. -/
theorem hasCompactCartan_of_discreteSeries_of_vanishing
    (hR : R.IsInnerType) (htop : R.zeroGroup = ⊤)
    (hc : DiscreteCoefficientCuspidalityStatement.{u,v,w} R)
    (hv : CuspidalVanishingStatement R)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v,w} G) (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ) :
    R.HasCompactCartan := by
  by_contra hn
  let _ : Nontrivial π.Space := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have hopen : IsOpen ({x : π.toFrechet.Space | x ≠ 0}) := isOpen_ne
  obtain ⟨y, hy, hne⟩ := (dense_harishChandraSpace R π.toFrechet).exists_mem_open
    hopen ⟨x, hx⟩
  have hk := HarishChandraSpace.kFinite hy
  have hf := hc hR htop μ hμ π hi hd y hk y hk
  have h := congrFun (hv hR htop hn _ hf) 1
  change @inner ℂ π.Space _ y (π.action (1 : G)⁻¹ y) = 0 at h
  rw [inv_one, map_one] at h
  exact (inner_self_ne_zero (𝕜 := ℂ) (x := (show π.Space from y))).mpr hne h

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "M" => P.zeroLevi
local notation "K" => P.zeroLevi.maximalCompact

local instance vanishingNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance vanishingNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance vanishingCharts : ChartedSpace (M).lieAlgebra P.zeroLeviSubgroup :=
  (M).expChartedSpace

/-- Any nontrivial admissible unitary subrepresentation of the right regular representation
of a zero Levi supplies an irreducible discrete series in every carrier universe. -/
theorem exists_discreteSeries_of_admissible_regular_subrepresentation
    [SecondCountableTopology P.zeroLeviSubgroup]
    [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
    (μ : Measure P.zeroLeviSubgroup) [μ.IsHaarMeasure] [SFinite μ]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (σ : HilbertRepresentation.{v,v} P.zeroLeviSubgroup) [Nontrivial σ.Space]
    (hu : σ.IsUnitary) (ha : IsAdmissibleLC σ.action K)
    (J : σ.Space →ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hJ : ∀ g x, J (σ.action g x) = compactRightRegular μ g (J x))
    [MeasurableSpace (M).zeroGroup] [BorelSpace (M).zeroGroup]
    (ν : Measure (M).zeroGroup) (hν : ν.IsHaarMeasure) :
    ∃ δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup,
      δ.IsIrreducible ∧ IsDiscreteSeries M δ ν := by
  obtain ⟨x, hx⟩ := exists_ne (0 : σ.Space)
  have hopen : IsOpen ({x : σ.toFrechet.Space | x ≠ 0}) := isOpen_ne
  obtain ⟨y, hy, hne⟩ := (dense_harishChandraSpace M σ.toFrechet).exists_mem_open hopen ⟨x, hx⟩
  obtain ⟨τ, j, _, hi, ht, _, hj, _⟩ :=
    admissibleUnitaryFiniteVectorProjection σ K hu ha y hne (HarishChandraSpace.kFinite hy)
  let T := J.comp j
  have hτ : IsDiscreteSeries M τ ν := by
    have hT : T.toContinuousLinearMap ≠ 0 := by
      let _ := hi.1
      obtain ⟨a, ha'⟩ := exists_ne (0 : τ.Space)
      intro h
      apply ha'
      apply T.injective
      change T.toContinuousLinearMap a = T 0
      rw [h, zero_apply, map_zero]
    have he (g : P.zeroLeviSubgroup) (a : τ.Space) :
        T (τ.action g a) = compactRightRegular μ g (T a) := by
      change J (j (τ.action g a)) = _
      rw [hj, hJ]
      rfl
    refine ⟨fun g => ht (g : P.zeroLeviSubgroup), fun a _ b _ => ?_⟩
    let _ := (M).locallyCompactSpace_zeroGroup
    let _ := (M).secondCountableTopology_zeroGroup
    let i := P.zeroLeviZeroGroupEquiv.symm
    let _ := i.isHaarMeasure_map μ
    rw [Measure.isMulLeftInvariant_eq_smul ν (μ.map i)]
    refine MemLp.smul_measure ?_ ENNReal.coe_ne_top
    exact i.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff.mpr
      (rightRegularSquareIntegrability μ τ T.toContinuousLinearMap hi ht hT he a b)
  let : TopologicalSpace.SeparableSpace τ.Space := τ.separableSpace_of_isIrreducible hi
  obtain ⟨δ, e, he⟩ := HilbertRepresentation.exists_lift.{v,v,w} τ
  refine ⟨δ, IsTopologicallyIrreducible.of_linearIsometryEquiv e he hi,
    isDiscreteSeries_of_linearIsometryEquiv hτ ?_ e (fun g => he g)⟩
  intro g a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [← he, ← he, e.inner_map_map, ht, e.inner_map_map]

/-- A nonzero regular model gives the discrete-series criterion using only vanishing
of the cusp space in the absence of compact Cartans and cuspidality of discrete coefficients. -/
def ZeroLeviVanishingCriterionStatement : Prop :=
  ∀ (hM : (M).IsInnerType),
    DiscreteCoefficientCuspidalityStatement.{u,v,w} ((M).zeroReductive hM) →
    CuspidalVanishingStatement ((M).zeroReductive hM) →
    ∀ [R1Space P.zeroLeviSubgroup] [SecondCountableTopology P.zeroLeviSubgroup]
      [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
      (μ : Measure P.zeroLeviSubgroup) [μ.IsHaarMeasure] [SigmaFinite μ]
      [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.InnerRegularCompactLTTop]
      [IsLocallyFiniteMeasure μ] (Q : ParabolicPair M), Q.IsMinimal →
      ∀ (A : Ideal (M).envelopingCenter), Module.Finite ℂ ((M).envelopingCenter ⧸ A) →
      ∀ {n : ℕ} (k : Fin n → K) (c : K → Fin n → ℂ),
        (∃ f : (M).centralRegularSmoothSpace μ A k c, f ≠ 0) →
        ∀ [MeasurableSpace (M).zeroGroup] [BorelSpace (M).zeroGroup],
          DiscreteSeriesExistenceStatement.{u,v,w} M

set_option maxHeartbeats 1500000 in
theorem zeroLeviVanishingCriterion : ZeroLeviVanishingCriterionStatement.{u,v,w} P := by
  rintro hM hc hv _ _ _ _ μ _ _ _ _ _ _ Q hQ A hA n k c ⟨f, hf⟩ _ _ hM' ν hν
  let σ := (M).centralRegularRepresentation μ A k c hM
  have ha := (M).centralRegularAdmissibility μ Q A k c hQ hA hM
  obtain ⟨hu, J, hJ, _⟩ := (M).centralRegularSubspace_isUnitary μ A k c hM
  have hs : Nontrivial σ.Space := by
    let v : σ.Space := ⟨(M).centralRegularSmoothToLp μ A k c f,
      Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩
    refine nontrivial_of_ne v 0 fun h => hf ?_
    have hp := (((M).mem_centralRegularSmoothSpace μ A k c _).mp f.property).1
    have hz : hp.toLp _ = 0 := congrArg Subtype.val h
    have hae := hp.coeFn_toLp
    rw [hz] at hae
    have he := Measure.eq_of_ae_eq (hae.symm.trans (Lp.coeFn_zero ℂ 2 μ))
      f.val.property.continuous continuous_const
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨δ, hi, hd⟩ := P.exists_discreteSeries_of_admissible_regular_subrepresentation.{u,v,w}
    μ σ hu ha J hJ ν hν
  refine ⟨?_, discreteSeriesInfinitesimalCharacterReduction M irreducibleAdmissibleCharacters hM' ν hν⟩
  have htriv (a : (M).splitComponent) : (a : P.zeroLeviSubgroup) = 1 :=
    (M).eq_one_of_mem_zeroGroup_of_mem_splitComponent hM
      (P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _) a.property
  have hex : ∃ ρ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup, ρ.IsIrreducible ∧
      IsDiscreteSeries M ρ ν ∧ ∃ χ : (M).splitComponent →* ℂˣ, Continuous χ ∧
        ∀ (a : (M).splitComponent) (x : ρ.Space), ρ.action (a : P.zeroLeviSubgroup) x = (χ a : ℂ) • x :=
    ⟨δ, hi, hd, 1, continuous_const, fun a x => by simp [htriv a]⟩
  refine iff_of_true hex ?_
  let S := (M).zeroReductive hM'
  let _ : MeasurableSpace S.zeroGroup := borel _
  let _ : BorelSpace S.zeroGroup := ⟨rfl⟩
  obtain ⟨ν₀, hν₀, _, hiff⟩ := discreteSeriesSliceReduction.{u,v,w} M compactCentreTempered hM' ν hν
  obtain ⟨τ, hτ, hdτ⟩ := hiff.mp hex
  exact hasCompactCartan_of_discreteSeries_of_vanishing ((M).zeroReductive_isInnerType hM')
    (zeroReductive_zeroGroup_eq_top_of_split M hM') hc hv ν₀ hν₀ τ hτ hdτ

end ParabolicPair
end Langlands.RealReductive
