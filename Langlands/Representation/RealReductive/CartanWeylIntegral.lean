import Langlands.Representation.RealReductive.CartanWeylPushforward

/-! # Integrals over regular Cartan conjugacy images -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
  Topology
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

section CartanIntegral

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

set_option maxHeartbeats 600000 in
private theorem cartanIntegral {h : LieSubalgebra ℝ R.lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hc : IsCompatible (R.cartanSubgroup h) μ μH ν) (f : R.zeroGroup → ℂ) (hf : Integrable f μ) :
    ((∀ᵐ s : R.cartanSubgroup h ∂μH,
        Integrable (centralizingOrbitFunction (R.cartanSubgroup h) (s : R.zeroGroup) f) ν) ∧
      Integrable (fun s : R.cartanSubgroup h =>
        |R.weylDiscriminant (s : G)| *
          ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup h) (s : R.zeroGroup) f q‖ ∂ν) μH) ∧
    (∫ x in R.cartanRegularConjugates h, f x ∂μ) =
      (Nat.card (R.cartanWeylGroup h) : ℂ)⁻¹ *
        ∫ s : R.cartanSubgroup h,
          ((|R.weylDiscriminant (s : G)| : ℝ) : ℂ) *
            cartanOrbitalIntegral h ν (s : R.zeroGroup) f ∂μH := by
  let H := R.cartanSubgroup h
  let ψ := R.cartanConjOrbit hR hh.1
  let orbit (s : H) := centralizingOrbitFunction H (s : R.zeroGroup) f
  let D (s : H) := |R.weylDiscriminant (s : G)|
  let ρ := R.cartanWeylDensity h
  let η := μH.withDensity ρ
  let m := Nat.card (R.cartanWeylGroup h)
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : SecondCountableTopology R.zeroGroup := by
    have := secondCountableTopology_subgroup R.zeroGroupToUnits.range
    exact R.zeroGroupUnitsEquiv.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : ν.Regular := hc.regular
  have : SFinite ν := inferInstance
  have : SFinite η := inferInstanceAs (SFinite (μH.withDensity ρ))
  have hψ : Measurable ψ := (R.continuous_cartanConjOrbit hR hh.1).measurable
  have hD : Continuous D := by
    have hden := R.isExpLieAlgebra_zeroGroupUnits.continuous_weylDenominator
      (R.isAbelianLieSubgroup_cartanRange hR hh.1)
    have hcont := hden.abs.comp (R.cartanRangeEquiv h).continuous
    change Continuous (fun s : H => |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator
      (R.cartanLieSubmoduleInZeroGroup h) (R.cartanRangeEquiv h s)|) at hcont
    simpa only [D, R.weylDenominator_cartanRangeEquiv hR hh.1] using hcont
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp hD.measurable
  have hρfin : ∀ᵐ s ∂μH, ρ s < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρreal (s : H) : (ρ s).toReal = D s := ENNReal.toReal_ofReal (abs_nonneg _)
  have hmap : (ν.prod η).map ψ = (m : ℝ≥0∞) • μ.restrict (R.cartanRegularConjugates h) :=
    R.map_cartanConjOrbit_eq_smul hR hh μ μH ν hc
  have hmapInt : Integrable f ((ν.prod η).map ψ) := by
    rw [hmap]
    exact hf.integrableOn.smul_measure (by simp)
  have hprod := (integrable_map_measure hmapInt.aestronglyMeasurable hψ.aemeasurable).mp hmapInt
  have horbit (q : LeftQuotient H) (s : H) : orbit s q = (f ∘ ψ) (q, s) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hcentral : H ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
      fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
        (R.commute_of_mem_cartanSubgroup hR hh.1 hx s.property).eq
    exact (centralizingOrbitFunction_mk hcentral f x).trans
      (congrArg f (R.cartanConjOrbit_mk hR hh.1 x s)).symm
  obtain ⟨hAe, hNorm⟩ := (integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod
  simp_rw [← horbit] at hAe hNorm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · filter_upwards [(ae_withDensity_iff hρ).mp hAe, R.ae_isRegular_cartanSubgroup hR hh.1 μH]
      with s hs hreg
    exact hs (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr hreg)))
  · simpa only [hρreal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hρ hρfin).mp hNorm
  have heq : (∫ s : H, (D s : ℂ) * cartanOrbitalIntegral h ν (s : R.zeroGroup) f ∂μH) =
      (m : ℂ) * ∫ x in R.cartanRegularConjugates h, f x ∂μ := by
    calc
      _ = ∫ s, (∫ q, orbit s q ∂ν) ∂η := by
        simpa only [hρreal, Complex.real_smul, orbit, cartanOrbitalIntegral] using
          (integral_withDensity_eq_integral_toReal_smul hρ hρfin (fun s => ∫ q, orbit s q ∂ν)).symm
      _ = ∫ z, (f ∘ ψ) z ∂ν.prod η := by
        rw [integral_prod_symm _ hprod]
        simp only [← horbit]
      _ = _ := by
        change (∫ z, f (ψ z) ∂ν.prod η) = _
        rw [← integral_map hψ.aemeasurable hmapInt.aestronglyMeasurable, hmap, integral_smul_measure]
        simp only [ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_natCast]
  have : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hR) hh
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  change _ = (m : ℂ)⁻¹ * _
  rw [heq, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]


/-- The Weyl formula from a full-measure regular locus and a family of Cartan representatives. -/
theorem weylIntegration_of_ae_isRegular (hR : R.IsConnectedRealPoints)
    {r : ℕ} (h : Fin r → LieSubalgebra ℝ R.lieAlgebra)
    (hθ : ∀ j, R.IsThetaStableCartan (h j))
    (hd : ∀ (i j : Fin r) (g : R.zeroGroup),
      (R.cartanSubgroup (h i)).map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (h j) → i = j)
    (hc : ∀ k : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra k →
      ∃ (j : Fin r) (g : R.zeroGroup),
        (R.cartanSubgroup k).map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (h j))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : ∀ j, Measure (R.cartanSubgroup (h j))) [∀ j, (μH j).IsHaarMeasure]
    [∀ j, IsMulRightInvariant (μH j)]
    (ν : ∀ j, Measure (LeftQuotient (R.cartanSubgroup (h j))))
    (hν : ∀ j, IsCompatible (R.cartanSubgroup (h j)) μ (μH j) (ν j))
    (f : R.zeroGroup → ℂ) (hf : Integrable f μ)
    (hregular : ∀ᵐ x : R.zeroGroup ∂μ, R.IsRegular (x : G)) :
    (∀ j, (∀ᵐ s : R.cartanSubgroup (h j) ∂(μH j),
        Integrable (centralizingOrbitFunction (R.cartanSubgroup (h j)) (s : R.zeroGroup) f)
          (ν j)) ∧
      Integrable (fun s : R.cartanSubgroup (h j) =>
        |R.weylDiscriminant (s : G)| *
          ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup (h j)) (s : R.zeroGroup) f q‖
            ∂(ν j)) (μH j)) ∧
    ∫ x, f x ∂μ =
      ∑ j : Fin r, ((Nat.card (R.cartanWeylGroup (h j)) : ℂ)⁻¹ *
        ∫ s : R.cartanSubgroup (h j),
          ((|R.weylDiscriminant (s : G)| : ℝ) : ℂ) *
            cartanOrbitalIntegral (h j) (ν j) (s : R.zeroGroup) f ∂(μH j)) := by
  have hterm (j : Fin r) := cartanIntegral R hR (hθ j) μ (μH j) (ν j) (hν j) f hf
  refine ⟨fun j => (hterm j).1, ?_⟩
  have hdis : Pairwise (fun i j => Disjoint (R.cartanRegularConjugates (h i))
      (R.cartanRegularConjugates (h j))) := fun i j hij =>
    R.disjoint_cartanRegularConjugates hR (hθ i).1 (hθ j).1 fun g hg => hij (hd i j g hg)
  calc
    (∫ x, f x ∂μ) = ∫ x in ⋃ j, R.cartanRegularConjugates (h j), f x ∂μ := by
      rw [R.iUnion_cartanRegularConjugates hR h hc]
      exact integral_eq_setIntegral (hregular) f
    _ = ∑ j : Fin r, ∫ x in R.cartanRegularConjugates (h j), f x ∂μ :=
      integral_iUnion_fintype (fun j => R.measurableSet_cartanRegularConjugates (h j)) hdis
        (fun _ => hf.integrableOn)
    _ = _ := Finset.sum_congr rfl fun j _ => (hterm j).2

end CartanIntegral

end Langlands.RealReductive
