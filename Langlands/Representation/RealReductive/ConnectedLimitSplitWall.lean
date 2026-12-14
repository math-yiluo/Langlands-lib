import Langlands.Representation.RealReductive.WallShiftReflection
import Langlands.Representation.RealReductive.ConnectedLimitSeedProjectors
import Langlands.Representation.RealReductive.InnerCartanTransport

/-! # Split wall expansion of the local trace of a connected limit -/

open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
open scoped TensorProduct
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "K" => R.cartanSliceSubalgebra k
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)

variable [MeasurableSpace G] [BorelSpace G] [mS : MeasurableSpace R.zeroGroup]
  [bS : BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ : R.splitComponent →* ℂˣ} {δ π F : HilbertRepresentation.{v,w} G}
  {θ : R.zeroGroup → ℂ} {Θ : G → ℂ}

include hb in
set_option maxHeartbeats 3000000 in
theorem translatedSplitWall_of_seedProjectors [FiniteDimensional ℂ F.Space]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (C' : WeightBasis K)
    (Λ : h →ₗ[ℝ] ℂ) (Λ₀ : H →ₗ[ℂ] ℂ) (hr : IsRealCorootRegular (R.cartanSliceForm h Λ))
    {c : W → ℂ}
    (hc : P.HasMatchedWallCoefficients hh hα Λ b (θ ∘ (R.fullSliceEquiv h₀).symm) B C B' C' c)
    (hθ : IsRegularCharacterFunction π χ μ θ) (hΘ : IsLocalRegularTraceDensity δ χ μ Θ)
    (hp : R.HasSeedProjectors δ F χ μ θ (R.cartanSliceParameterCharacter hh.1 Λ₀))
    {n : ℕ} (e : Module.Basis (Fin n) ℂ F.Space) (wt : Fin n → h →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : h) i, F.action (R.cartanSlice h y) (e i) = Complex.exp (wt i y) • e i)
    (hu : IsUniqueWallShift W Λ₀ (R.cartanSliceForm h Λ) (fun i => R.cartanSliceForm h (wt i))) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm Λ₀) (P.splitWallChart (z,t))
        (P.splitWallCoefficient hh hα Λ B C B' C' b
          (fun w => c w * R.wallShiftFactor (F := F) b e wt hu w)) := by
  obtain ⟨a, Φ, ha, hsel, hΦ, hder⟩ := hp (fun p : W × Fin n =>
    R.cartanSliceParameterCharacter hh.1
      (p.1.val.symm (R.cartanSliceForm h Λ) + R.cartanSliceForm h (wt p.2)))
  have hder' : IsLocalTensorCharacterDerivative F θ a Θ := by
    have he := eqOn_regularSet_of_isLocalRegularTraceDensity h₀ hs hΘ hΦ
    intro x hx
    obtain ⟨U, hxU, hU, q, hq, heq⟩ := hder x hx
    exact ⟨U, hxU, hU, q, hq, (he.mono hU).trans heq⟩
  have hclass : ∀ g, R.IsRegular g → IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g :=
    fun _ hg => ⟨R.regularSet, R.isOpen_regularSet, hg, fun x y hx _ =>
      R.fullSliceCharacter_mul_mul_inv h₀ hs hθ y x hx⟩
  have hreal (i : ReflectionRoot H) : (R.cartanSliceForm h Λ i.coroot).im = 0 := by
    obtain ⟨u,v,hu,hv,huv⟩ := i.bracket
    obtain ⟨r,_,he⟩ := hr _ _ ⟨u,v,hu,hv,huv,i.two⟩
    rw [he,Complex.ofReal_im]
  have he := P.translatedSplitWallExpansion hh hα hb Λ B C B' C' e wt h₀ hk hX hreal hc hder'
    hclass hwt hu ha (fun w i => hsel (w,i))
  simp_rw [P.splitWallCoefficient_mul_wallShiftFactor e wt hh hα hb hk hwt hu Λ B C B' C' c] at he
  exact he

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  {Δ : Set ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}

/-- The singular numerator on a split tube, with the regular shift, the
compact chamber and the tensor weight basis retained as witnesses. -/
def HasLimitSplitWallFormula (ht : R.IsCompactCartan k) (lam : k →ₗ[ℝ] ℂ)
    (Δ : Set (k →ₗ[ℝ] ℂ)) (b : R.cartanSubgroup h) (Θ : G → ℂ)
    {X : H} (B : SortedWeightBasis H X) (C : WeightBasis H) : Prop :=
  ∃ (mu : k →ₗ[ℝ] ℂ) (x Y : k) (D : R.CompactCartanSliceBasis k Y)
    (F : HilbertRepresentation.{v,w} G) (n : ℕ) (e : Module.Basis (Fin n) ℂ F.Space)
    (wt : Fin n → h →ₗ[ℝ] ℂ)
    (hu : IsUniqueWallShift W ν(lam) ν(lam + mu) (fun i => R.cartanSliceForm h (wt i))),
    R.IsAnalyticallyIntegral k mu ∧ R.IsDominant k Δ mu ∧ R.IsRegularParameter k (lam + mu) ∧
    R.exp (x : R.lieAlgebra) = (b : G) ∧ R.positiveRootsOf k Y = Δ ∧
    F.IsIrreducible ∧ (∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
      (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
      IsHarishChandraModuleOf R F.toFrechet ρ d) ∧
    (∀ (y : h) i, F.action (R.cartanSlice h y) (e i) = Complex.exp (wt i y) • e i) ∧
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm ν(lam)) (P.splitWallChart (z,t))
        (P.splitWallCoefficient hh hα (P.splitWallParameter hh (lam + mu)) B C D.basis D.toWeightBasis b
          (fun w => P.discreteSeriesWallCoefficient hh (P.splitWallParameter hh (lam + mu)) ht
            (lam + mu) x w * R.wallShiftFactor (F := F) b e wt hu w))

omit [MeasurableSpace G] [BorelSpace G] in
private theorem change_seed_measure {m : Measure R.zeroGroup} [m.IsHaarMeasure]
    (hθ : IsRegularCharacterFunction π 1 m θ) : IsRegularCharacterFunction π 1 μ θ := by
  have hspace : mS = borel R.zeroGroup := bS.measurable_eq
  subst mS
  exact hθ.of_isHaarMeasure (μ' := μ) π

include hb in
set_option maxHeartbeats 2600000 in
/-- The actual local trace of a limit admits the translated split formula.
The tensor factor and regular shift are taken from the definition of the limit. -/
theorem hasLimitSplitWallFormula [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hlim : R.IsLimitOfDiscreteSeries k lam Δ δ)
    (hΘ : IsLocalRegularTraceDensity δ χ μ Θ)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H) :
    P.HasLimitSplitWallFormula.{u,v,w} hh hα hlim.1 lam Δ b Θ B C := by
  have hTrace := hlim.traceClass (χ := χ) μ
  have hI := R.isInnerType_of_connectedSpace
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hlim.1
  have hi := IsHarishChandraParameter.re_eq_zero R hlim.1 hlim.2.1
  obtain ⟨ht, _, hΔ, hd, mu, hint, hdom, hreg, seedMeas, seedBorel, m, π, hseed,
    F, hfin, hFirr, χ₀, hχ₀, ρδ, dδ, ρπ, dπ, ρF, dF, hδ, hπ, hF, ⟨f,hf,hw,hkill⟩, himage⟩ := hlim
  have hmeas : seedMeas = mS := seedBorel.measurable_eq.trans bS.measurable_eq.symm
  subst seedMeas
  let := hfin
  let : m.IsHaarMeasure := hseed.2.2.2.1
  have hirr := hseed.2.2.2.2.1
  have hdisc := hseed.2.2.2.2.2.1
  have hunit : π.IsUnitary := fun g => hdisc.1 ⟨g, h₀.ge trivial⟩
  obtain ⟨θ,x,Y,D,hθ,_,hx,hY,hc⟩ := P.exists_discreteSeriesCayleyWall hh hα hb ht
    (lam + mu) hR hseed B hX C
  have hk : (b : G) ∈ R.maximalCompact := by
    rw [← hx]
    exact R.exp_mem_maximalCompact (ht.2 x.property)
  have hμ := change_seed_measure (μ := μ) hθ
  have htest {q : G → ℂ} (hq : q ∈ TestFunction R χ) : q ∈ TestFunction R 1 :=
    (R.mem_testFunction_of_fullSlice h₀ hs).mpr ((R.mem_testFunction_of_fullSlice h₀ hs).mp hq)
  have hθμ : IsRegularCharacterFunction π χ μ θ :=
    ⟨hμ.1, fun q hq => hμ.2.1 q (htest hq), fun q hq => hμ.2.2 q (htest hq)⟩
  have hproj : R.HasSeedProjectors δ F χ μ θ (R.cartanSliceParameterCharacter hh.1 ν(lam)) := by
    rw [P.splitWallParameter_character hh ht lam hΔ]
    rw [(R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
      ht hΔ lam χ₀).mp hχ₀] at himage
    intro J _ ψ
    obtain ⟨p⟩ := nonempty_tensoringCharacterProjector (F := F) hseed hδ hπ hF
      (R.compactCartanCentralCharacter ht hΔ lam) ψ himage
    obtain ⟨Φ, hΦ, hder⟩ := p.exists_isLocalRegularTraceDensity hI h₀ hs hδ hirr hunit hθμ hTrace
    exact ⟨p.centerElement, Φ, p.character_eq_one, p.comparison_eq_zero, hΦ, hder⟩
  let : FiniteDimensional ℂ F.toFrechet.Space := hfin
  let : FiniteDimensional ℂ (harishChandraSpace R F.toFrechet) :=
    FiniteDimensional.of_injective (harishChandraSpace R F.toFrechet).subtype Subtype.val_injective
  have hτ : R.IsCartanWeightTransport ht hΔ hh.1 dF (P.splitWallParameter hh) :=
    by simpa only [LinearMap.comp_id, splitWallParameter] using
      R.isCartanWeightTransport_inverseCayley ht hΔ hh.1 P (d := dF) (τ := LinearMap.id)
        (R.isCartanWeightTransport_id ht hΔ dF)
  have hw' : f ∈ R.compactCartanWeightSpace dF (-mu) := R.mem_compactCartanWeightSpace.mpr hw
  obtain ⟨n,e,wt,hwt,hu⟩ := R.hasCartanWallShiftBasis_of_transport (F := F) (mu := mu)
    ht hΔ hh.1 hτ hi hd hFirr hF
    hf hw' hkill
  have hpos := R.positiveRootsOfForm_add_eq_of_dominant k ht hΔ hd hdom hreg
  refine ⟨mu,x,Y,D,F,n,e,wt,hu,hint,hdom,hreg,hx,hY.symm.trans hpos,
    hFirr,⟨ρF,dF,hF⟩,hwt,?_⟩
  exact P.translatedSplitWall_of_seedProjectors hh hα hb h₀ hs hk B hX C D.basis D.toWeightBasis
    (P.splitWallParameter hh (lam + mu)) ν(lam)
    (P.splitWallParameter_regular hh ht (lam + mu) hseed.2.1 hreg) hc hθμ hΘ hproj e wt hwt hu

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
