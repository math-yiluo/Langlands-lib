import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CuspidalRegularMomentStatement
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityStatement
import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionFromModels
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint

/-! # Recognition of discrete series by compact Cartan moments -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- Realization of each regular parameter for one compact Cartan and one Haar measure. -/
def HasDiscreteSeriesParameterRealization [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (𝔟 : LieSubalgebra ℝ R.lieAlgebra) (μ : Measure R.zeroGroup) : Prop :=
  ∀ lam : 𝔟 →ₗ[ℝ] ℂ, R.IsHarishChandraParameter 𝔟 lam → R.IsRegularParameter 𝔟 lam →
    ∃ σ : HilbertRepresentation.{v,w} G, R.IsDiscreteSeriesOfParameter 𝔟 lam μ σ

/-- The compact Cartan formula at a single parameter determines the function on the
regular torus, even when the two presentations use different character witnesses. -/
theorem eq_on_compactCartan_of_same_characterFormula (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Θ Ψ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (hΨ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Ψ)
    (g : R.zeroGroup) (hg : (g : G) ∈ R.compactCartanSubgroup 𝔱) (hr : R.IsRegular (g : G)) :
    Θ g = Ψ g := by
  classical
  obtain ⟨ξ, d, ζ, _, hξ, hζ, hf⟩ := hΘ
  obtain ⟨ξ', d', ζ', _, hξ', hζ', hf'⟩ := hΨ
  let b : R.compactCartanSubgroup 𝔱 := ⟨g, hg⟩
  obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 h𝔱 b
  have hn := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  have he (w : R.compactWeylGroup 𝔱) : d w * (ξ w b : ℂ) = d' w * (ξ' w b : ℂ) := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    have h := hξ n (hn _ n.property) (hn _ (n⁻¹).property)
    have h' := hξ' n (hn _ n.property) (hn _ (n⁻¹).property)
    rw [h.2, h'.2, h.1 X b hX.symm, h'.1 X b hX.symm]
  obtain ⟨P, hP⟩ := exists_isCartanPositiveSystem h𝔱.isThetaStableCartan
  let Δ := R.positiveRootsOfForm 𝔱 lam
  have hfin : Δ.Finite := (finite_cartanRoots h𝔱.isThetaStableCartan.1).subset fun _ h => h.1
  let : Fintype Δ := hfin.fintype
  let c := R.compactCartanToCartan h𝔱 b
  have hz (α : Δ) : (ζ α b : ℂ) = (ζ' α b : ℂ) ∧ (ζ α b : ℂ) ≠ 1 := by
    have hα : R.IsCartanRoot 𝔱 (-α.val) := by
      refine (hP.1 _).2 ?_
      rw [neg_neg]
      exact ((hP.1 _).1 α.property.1).symm
    obtain ⟨Y, hY, hY₀⟩ := (R.cartanRootSpace 𝔱 _).ne_bot_iff.mp hα.2
    have hinj := smul_left_injective ℂ (m := Y) hY₀
    have hy := hζ α α.property b Y hY
    refine ⟨hinj (hy.symm.trans (hζ' α α.property b Y hY)), ?_⟩
    rw [hinj (hy.symm.trans (R.complexAdjoint_eq_cartanRootCharacter_smul
      h𝔱.isThetaStableCartan hα c hY))]
    exact R.cartanRootCharacter_ne_one_at_regular h𝔱.isThetaStableCartan hα c hr
  have h := hf g hg hr
  have h' := hf' g hg hr
  rw [funext he, ← h'] at h
  rw [← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype] at h
  have hprod : (∏ α : Δ, (1 - (ζ α b : ℂ))) = ∏ α : Δ, (1 - (ζ' α b : ℂ)) :=
    Finset.prod_congr rfl fun α _ => congrArg (1 - ·) (hz α).1
  rw [← hprod] at h
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun α _ =>
    sub_ne_zero.mpr (hz α).2.symm) h

/-- Functions given by the same compact Cartan formula give the same elliptic moment. -/
theorem cartanMoment_eq_of_same_characterFormula (h : R.zeroGroup = ⊤)
    (h𝔱 : R.IsCompactCartan 𝔱) [MeasurableSpace R.zeroGroup]
    [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    (μ : Measure R.zeroGroup) (τ : Measure (R.compactCartanSubgroup 𝔱)) (f : G → ℂ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Θ Ψ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (hΨ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Ψ) :
    R.cartanMoment h 𝔱 μ τ f Θ = R.cartanMoment h 𝔱 μ τ f Ψ := by
  have hm : MeasurableSet {t : R.compactCartanSubgroup 𝔱 | R.IsRegular (t : G)} :=
    (R.isOpen_regularSet.preimage continuous_subtype_val).measurableSet
  apply setIntegral_congr_fun hm
  intro t ht
  dsimp only
  rw [R.eq_on_compactCartan_of_same_characterFormula h𝔱 hΘ hΨ
    ((R.fullSliceEquiv h).symm t) t.property ht]

open Langlands.Archimedean in
/-- An irreducible Hilbert action has a nonzero compact-finite vector. -/
theorem exists_nonzero_kFiniteVector {π : HilbertRepresentation.{v,w} G}
    (hirr : π.IsIrreducible) :
    ∃ x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact, x ≠ 0 := by
  have : Nontrivial π.toFrechet.Space := hirr.1
  have hd := topologicalClosure_inf_kFiniteVectors R π.toFrechet ⊤ isClosed_univ
    (fun _ _ _ => Submodule.mem_top)
  rw [top_inf_eq] at hd
  have hne : kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact ≠ ⊥ := by
    intro hbot
    have hc : IsClosed ((⊥ : Submodule ℂ π.toFrechet.Space) : Set π.toFrechet.Space) := by
      simpa only [Submodule.bot_coe] using isClosed_singleton (X := π.toFrechet.Space) (x := 0)
    rw [hbot, hc.submodule_topologicalClosure_eq] at hd
    exact bot_ne_top hd
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

variable [ConnectedSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Realizing every regular parameter suffices for exhaustion in the presence of
coefficient cuspidality, regular moment detection and elliptic orthogonality. -/
theorem hasDiscreteSeriesParameterExhaustion_of_cartanMoments (h𝔱 : R.IsCompactCartan 𝔱)
    {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure)
    (hreal : R.HasDiscreteSeriesParameterRealization.{u,v,w} 𝔱 μ)
    (hcusp : DiscreteCoefficientCuspidalityStatement.{u,v,w} R)
    (hmoment : CuspidalRegularMomentStatement R)
    (horth : DiscreteEllipticOrthogonalityStatement.{u,v,w} R) :
    R.HasDiscreteSeriesParameterExhaustion.{u,v,w} 𝔱 μ := by
  intro π hirr hπ
  have hI := R.isInnerType_of_connectedSpace
  have h := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  obtain ⟨x, hx, hx₀⟩ := R.exists_nonzero_kFiniteVector hirr
  let f (g : G) := ⟪x, π.action g⁻¹ x⟫_ℂ
  have hf : R.IsFullGroupCuspForm f := hcusp hI h μ hμ π hirr hπ x hx x hx
  have hf₁ : f 1 ≠ 0 := by simp [f, hx₀]
  let : T2Space G := R.t2Space
  let : CompactSpace (R.compactCartanSubgroup 𝔱) := R.compactSpace_compactCartanSubgroup h𝔱
  let : MeasurableSpace (R.compactCartanSubgroup 𝔱) := borel _
  let : BorelSpace (R.compactCartanSubgroup 𝔱) := ⟨rfl⟩
  let τ : Measure (R.compactCartanSubgroup 𝔱) := Measure.haarMeasure ⊤
  have hτ : τ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hp : IsProbabilityMeasure τ := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (R.compactCartanSubgroup 𝔱)))⟩
  obtain ⟨lam, Θ, hlam, hr, hΘ, hn⟩ := (hmoment hI h f hf hf₁).2 inferInstance 𝔱 h𝔱 μ hμ τ hτ hp
  obtain ⟨σ, _, _, _, _, hirrσ, hσ, χ, Ψ, hchar, hΨ⟩ := hreal lam hlam hr
  have hχ : χ = 1 := by
    ext a
    have ha : a = 1 := Subtype.ext (R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hI
      (h.symm ▸ Subgroup.mem_top _) a.property)
    simp [ha]
  subst χ
  rw [R.cartanMoment_eq_of_same_characterFormula h h𝔱 μ τ f hΘ hΨ] at hn
  obtain ⟨e, he⟩ := (horth inferInstance h 𝔱 h𝔱 μ hμ τ hτ hp π σ hirr hπ hirrσ hσ x hx hx₀
    Ψ hchar).mp hn
  refine ⟨lam, h𝔱, hlam, hr, hμ, hirr, hπ, 1, Ψ, ⟨hchar.1, hchar.2.1, ?_⟩, hΨ⟩
  intro φ hφ
  apply hasTraceOn_of_continuousLinearEquiv σ.action π.action R.zeroGroup μ φ _ e.symm _
    (hchar.2.2 φ hφ)
  intro g y
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The alternating Weyl expansion from a central product, realization and the three
cuspidal moment inputs on its connected semisimple factors. -/
theorem discreteSeriesCartanExpansion_of_cartanMoments
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
    (hProduct : ∀ hI : R.IsInnerType,
      CompactCentreDerivedProductStatement (R.zeroReductive hI).identityComponent)
    (hInputs : ∀ {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      (S : RealReductiveGroup A D), ConnectedSpace D →
      LieAlgebra.HasTrivialRadical ℝ S.lieAlgebra → (Subgroup.center D : Set D).Finite →
      ∀ (𝔱 : LieSubalgebra ℝ S.lieAlgebra), S.IsCompactCartan 𝔱 →
      ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
        (ν : Measure S.zeroGroup), ν.IsHaarMeasure →
        S.HasDiscreteSeriesParameterRealization.{u,v,w} 𝔱 ν ∧
        DiscreteCoefficientCuspidalityStatement.{u,v,w} S ∧
        CuspidalRegularMomentStatement S ∧ DiscreteEllipticOrthogonalityStatement.{u,v,w} S) :
    DiscreteSeriesCartanExpansionStatement.{u,v,w} R := by
  apply discreteSeriesCartanExpansion_of_derived_models.{u,v,w,w} R hProduct
  intro D _ _ _ S hc hs hf ht m b ν hν
  obtain ⟨𝔱, h𝔱⟩ := ht
  obtain ⟨hreal, hcusp, hmoment, horth⟩ := hInputs S hc hs hf 𝔱 h𝔱 ν hν
  exact (S.hasDiscreteSeriesParameterExhaustion_iff_models S.isInnerType_of_connectedSpace
    hν h𝔱).mp (S.hasDiscreteSeriesParameterExhaustion_of_cartanMoments h𝔱 hν hreal
      hcusp hmoment horth)

end Langlands.RealReductive
