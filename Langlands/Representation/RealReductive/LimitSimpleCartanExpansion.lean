import Langlands.Representation.RealReductive.ConnectedLimitCharacterBoundProof
import Langlands.Representation.RealReductive.SingularCartanSupport

/-! # Simple exponential numerators for limits of discrete series -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter TopologicalSpace Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.Analysis Langlands.Algebra.HarishChandra Langlands.Algebra LieModule
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔟 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔟 →ₗ[ℝ] ℂ)}

/-- Simple exponential Cartan germs at a fixed infinitesimal character
together with polynomial growth of the Weyl numerator on the regular set. -/
def HasPolynomialCartanExpansions (θ : G → ℂ) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  R.HasSimpleCartanExpansions θ ξ ∧ R.HasPolynomialWeylBound θ

variable {R} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ} {φ ψ : G → ℂ}

theorem HasPolynomialCartanExpansions.sub (ha : R.HasPolynomialCartanExpansions φ ξ)
    (hb : R.HasPolynomialCartanExpansions ψ ξ) : R.HasPolynomialCartanExpansions (φ - ψ) ξ := by
  obtain ⟨M,m,hm,hu⟩ := ha.2
  obtain ⟨N,n,hn,hv⟩ := hb.2
  refine ⟨ha.1.sub hb.1,M+N,m+n,add_nonneg hm hn,fun g hg => ?_⟩
  have hl : 1 ≤ 1 + R.cartanLength g := le_add_of_nonneg_right (R.cartanLength_nonneg g)
  rw [Pi.sub_apply,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add ((hu g hg).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (Nat.le_add_right m n)) hm)) ((hv g hg).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.le_add_left n m)) hn))

variable (R)

variable [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {δ π F : HilbertRepresentation.{v, w} G} {Θ : G → ℂ} {θ : R.zeroGroup → ℂ}
  {lam mu : 𝔟 →ₗ[ℝ] ℂ}

set_option maxHeartbeats 3200000
/-- Project the translated regular seed on an arbitrary regular Cartan chart.
Weyl indices may repeat the same exponent at the target parameter. -/
theorem hasSimpleCartanExpansions_of_limit (hlim : R.IsLimitOfDiscreteSeries 𝔟 lam Δ δ)
    (hΘ : IsLocalRegularTraceDensity δ χ μ Θ) :
    R.HasSimpleCartanExpansions Θ (R.compactCartanCentralCharacter hlim.1 hlim.2.2.1 lam) := by
  have hb := hlim.1
  have hΔ := hlim.2.2.1
  have hd := hlim.2.2.2.1
  have hi := IsHarishChandraParameter.re_eq_zero R hb hlim.2.1
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hb
  obtain ⟨mu, π, F, hfin, θ, ρ, D, _, hmu, hr, hpar, hirr, hunit, hθ, hformula,
    hgrowth, hcas, hF, hHC, ⟨f, hf, hw, hkill⟩, hproj⟩ := R.exists_limitSeedProjectors μ χ hlim h₀
  let := hfin
  have hw' : f ∈ R.compactCartanWeightSpace D (-mu) := R.mem_compactCartanWeightSpace.mpr hw
  have hpos := R.positiveRootsOfForm_add_eq_of_dominant 𝔟 hb hΔ hd hmu hr
  have hloc := R.hasRegularOrbitNumerators_of_discreteSeriesFormula h₀ hb hΔ hr hpos
    hirr hunit hθ hformula
  let : FiniteDimensional ℂ F.toFrechet.Space := hfin
  let : FiniteDimensional ℂ (harishChandraSpace R F.toFrechet) :=
    FiniteDimensional.of_injective (harishChandraSpace R F.toFrechet).subtype Subtype.val_injective
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hb
  intro t ht ν hν X hX B C fin g hg hfix
  obtain ⟨τ, hτ, hp⟩ := R.exists_cartanWeightTransport_with_coroots
    R.isInnerType_of_connectedSpace hb hΔ ht D
  have hshift := R.hasCartanWallShiftBasis_of_transport hb hΔ ht.1 hτ hi hd hF hHC hf hw' hkill
  let W := rootReflectionGroup (R.cartanSliceSubalgebra t)
  let Λ := R.cartanSliceForm t (τ lam)
  let Λ' := R.cartanSliceForm t (τ (lam + mu))
  obtain ⟨c,hc⟩ := hloc t ht.1 X hX B C Λ' (hτ.1 _) (hp.injective hb ht.1 hr
    (IsHarishChandraParameter.re_eq_zero R hb hpar)) g hg hfix
  have hc' : R.HasCartanSliceNumerator B (C.rho X) g (θ ∘ (R.fullSliceEquiv h₀).symm)
      (fun w : W => w.val.symm Λ') (fun w => c w⁻¹) := by
    filter_upwards [hc] with x hx
    exact hx.trans (Equiv.sum_comp (Equiv.inv W) (fun w : W => c w *
      Complex.exp (R.cartanSliceRestrictForm t (w.val Λ') x))).symm
  rw [← hτ.1 lam] at hproj
  obtain ⟨a,ha,_⟩ := R.exists_nonpos_cartanSliceNumerator_of_wallShiftBasis h₀ hs ht.1 hX B C hg
    hfix hθ hΘ Λ Λ' _ hc' hshift hproj 0 (by simp)
  obtain ⟨s,he⟩ := (R.cartanSliceParameterCharacter_eq_iff ht.1 Λ ν).mp ((hτ.1 lam).trans hν.symm)
  let e := (Equiv.mulRight s).trans (Equiv.inv W)
  refine ⟨fun w => a (e w),?_⟩
  filter_upwards [ha] with x hx
  refine hx.trans ((Equiv.sum_comp e (fun w : W => a w *
    Complex.exp (R.cartanSliceRestrictForm t (w.val.symm Λ) x))).symm.trans ?_)
  apply Finset.sum_congr rfl
  intro w _
  rw [← he]
  rfl

/-- For irreducible limits the simple expansions have a uniform Weyl bound. -/
theorem hasPolynomialCartanExpansions_of_limit (hlim : R.IsLimitOfDiscreteSeries 𝔟 lam Δ δ)
    (hirr : δ.IsIrreducible) (hΘ : IsLocalRegularTraceDensity δ 1 μ Θ) :
    R.HasPolynomialCartanExpansions Θ (R.compactCartanCentralCharacter hlim.1 hlim.2.2.1 lam) := by
  obtain ⟨θ,M,hθ,hm,hu⟩ := connectedLimitCharacterBound A G R μ 𝔟 lam Δ δ hlim hirr
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1
  let e := R.fullSliceEquiv h₀
  have hθ' : IsLocalRegularTraceDensity δ 1 μ (θ ∘ e.symm) := by
    refine ⟨hθ.1.comp e.symm.continuous.continuousOn (fun _ h => h), fun x hx => ?_⟩
    refine ⟨⟨R.regularSet, R.isOpen_regularSet⟩,hx,Set.Subset.rfl,fun f _ => ?_⟩
    exact ⟨hθ.2.1 f.val f.property, hθ.2.2 f.val f.property⟩
  have he := eqOn_regularSet_of_isLocalRegularTraceDensity h₀ hs hΘ hθ'
  refine ⟨R.hasSimpleCartanExpansions_of_limit hlim hΘ,M,0,hm,fun g hg => ?_⟩
  rw [he hg,pow_zero,mul_one]
  exact hu (e.symm g) hg

end Langlands.RealReductive.RealReductiveGroup
