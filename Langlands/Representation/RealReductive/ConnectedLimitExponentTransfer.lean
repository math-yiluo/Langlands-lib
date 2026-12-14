import Langlands.Representation.RealReductive.ConnectedLimitSeedProjectors
import Langlands.Representation.RealReductive.DiscreteSeriesSeedNumerators
import Langlands.Representation.RealReductive.ConnectedLimitCartanBound
import Langlands.Representation.RealReductive.RealCartanWallAction
import Langlands.Representation.RealReductive.ConnectedCompactCartan

/-! # Transfer of exponent signs to connected limits of discrete series -/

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

/-- The nonzero terms of the numerator for the regular parameter `lam₁`
have nonpositive split rates when evaluated at the new parameter `lam₀`.
The two parameters are transported by the same map. -/
def HasSignedSeedNumerators (θ : G → ℂ) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (lam₁ lam₀ : 𝔟 →ₗ[ℝ] ℂ) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (ht : R.IsThetaStableCartan 𝔱)
    (τ : (𝔟 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)),
    (R.IsCompactCorootTransport fun lam' => R.complexCartanForm (τ lam')) →
    R.cartanSliceParameterCharacter ht.1 (R.cartanSliceForm 𝔱 (τ lam₁)) = ξ →
    ∀ {X : R.cartanSliceSubalgebra 𝔱}, IsRealRegular (R.cartanSliceSubalgebra 𝔱) X →
      ∀ (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X)
        (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
        [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra 𝔱))]
        (k : R.cartanSubgroup 𝔱) (d : ↥(𝔱.toSubmodule ⊓ R.pSpace)),
        ((k : R.zeroGroup) : G) ∈ R.maximalCompact →
        R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val) →
        ∃ c, R.HasCartanSliceNumerator B (C.rho X) (((k : R.zeroGroup) : G) * R.exp d.val) θ
          (fun w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔱) =>
            w.val.symm (R.cartanSliceForm 𝔱 (τ lam₁))) c ∧
          ∀ w, c w ≠ 0 → R.sliceSplitRate (w.val.symm (R.cartanSliceForm 𝔱 (τ lam₀))) d ≤ 0


variable [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {δ π F : HilbertRepresentation.{v, w} G} {Θ : G → ℂ} {θ : R.zeroGroup → ℂ}
  {lam mu : 𝔟 →ₗ[ℝ] ℂ}

omit [T2Space G] [SecondCountableTopology G] in
set_option maxHeartbeats 2400000 in
/-- A central projector with a unique tensor weight shift preserves the sign
bound on the surviving indices. -/
theorem hasNonpositiveCartanExponents_of_signedSeed [FiniteDimensional ℂ F.Space]
    (h₀ : R.zeroGroup = ⊤) (hb : R.IsCompactCartan 𝔟) (hΔ : R.IsPositiveSystem 𝔟 Δ)
    (hi : ∀ X, (lam X).re = 0) (hd : R.IsDominant 𝔟 Δ lam)
    (hθ : IsRegularCharacterFunction π χ μ θ) (hΘ : IsLocalRegularTraceDensity δ χ μ Θ)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
    {D : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}
    (hF : F.IsIrreducible) (hHC : IsHarishChandraModuleOf R F.toFrechet ρ D)
    {f : harishChandraSpace R F.toFrechet} (hf : f ≠ 0)
    (hw : f ∈ R.compactCartanWeightSpace D (-mu))
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔟 (-α), D Y f = 0)
    (hproj : R.HasSeedProjectors δ F χ μ θ (R.compactCartanCentralCharacter hb hΔ lam))
    (hsign : R.HasSignedSeedNumerators (θ ∘ (R.fullSliceEquiv h₀).symm)
      (R.compactCartanCentralCharacter hb hΔ (lam + mu)) (lam + mu) lam) :
    R.HasNonpositiveCartanExponents.{u,v,u} Θ := by
  let : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  let : FiniteDimensional ℂ (harishChandraSpace R F.toFrechet) :=
    FiniteDimensional.of_injective (harishChandraSpace R F.toFrechet).subtype Subtype.val_injective
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hb
  intro t ht
  obtain ⟨τ, hτ, hp⟩ := R.exists_cartanWeightTransport_with_coroots
    R.isInnerType_of_connectedSpace hb hΔ ht D
  have hshift := R.hasCartanWallShiftBasis_of_transport hb hΔ ht.1 hτ hi hd hF hHC hf hw hkill
  have hS := R.isSplitCartan_cartanSliceSubalgebra t ht.1
  obtain ⟨C⟩ := hS.nonempty_weightBasis
  obtain ⟨X, hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hS.nonempty_sortedWeightBasis hX
  let W := rootReflectionGroup (R.cartanSliceSubalgebra t)
  let : Finite W := hS.finite_rootReflectionGroup
  let : Fintype W := Fintype.ofFinite W
  refine ⟨X, B, C, W, inferInstance, fun w : W => w.val.symm (R.cartanSliceForm t (τ lam)), ?_⟩
  intro b d hd' g hg
  let k : R.cartanSubgroup t := ⟨b.val, b.property.1⟩
  let Y : ↥(t.toSubmodule ⊓ R.pSpace) := ⟨d.val, d.property, hd'⟩
  obtain ⟨c, hc, hsc⟩ := hsign t ht τ hp (hτ.1 (lam + mu)) hX B C k Y b.property.2 hg
  have hfix := R.adjoint_mul_cartanSlice_fixes ht.1 (R.mem_cartanSubgroup.mp k.property) d
  rw [← hτ.1 lam] at hproj
  exact R.exists_nonpos_cartanSliceNumerator_of_wallShiftBasis h₀ hs ht.1 hX B C hg hfix
    hθ hΘ _ _ c hc hshift hproj d hsc

set_option maxHeartbeats 2000000 in
/-- Reduction to the sign comparison for regular discrete-series parameters. -/
theorem hasNonpositiveCartanExponents_of_seedComparison
    (hlim : R.IsLimitOfDiscreteSeries 𝔟 lam Δ δ) (hΘ : IsLocalRegularTraceDensity δ χ μ Θ)
    (hcomp : ∀ lam₁ : 𝔟 →ₗ[ℝ] ℂ, R.IsRegularParameter 𝔟 lam₁ →
      R.IsDominant 𝔟 Δ lam₁ → R.IsDominant 𝔟 Δ lam →
      (∀ X, (lam₁ X).re = 0) → (∀ X, (lam X).re = 0) →
      ∀ θ' : G → ℂ, R.HasPolynomialWeylBound θ' → R.HasRegularCasimirRepresentative θ' →
      R.HasRegularOrbitNumerators θ' (R.compactCartanCentralCharacter hlim.1 hlim.2.2.1 lam₁) →
      R.HasSignedSeedNumerators θ' (R.compactCartanCentralCharacter hlim.1 hlim.2.2.1 lam₁) lam₁ lam) :
    R.HasNonpositiveCartanExponents.{u,v,u} Θ := by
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
  have hd' : R.IsDominant 𝔟 Δ (lam + mu) := by
    intro α hα
    simpa only [rootPairing, LinearMap.add_apply, Complex.add_im] using add_nonneg (hd α hα) (hmu α hα)
  exact R.hasNonpositiveCartanExponents_of_signedSeed h₀ hb hΔ hi hd hθ hΘ hF hHC hf hw' hkill hproj
    (hcomp _ hr hd' hd (IsHarishChandraParameter.re_eq_zero R hb hpar) hi _ hgrowth hcas hloc)

end Langlands.RealReductive.RealReductiveGroup
