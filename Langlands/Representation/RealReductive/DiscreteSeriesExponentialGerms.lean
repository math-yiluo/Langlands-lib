import Langlands.Representation.RealReductive.CartanExponentialGerm
import Langlands.Representation.RealReductive.DiscreteSeriesSeedNumerators
import Langlands.Representation.RealReductive.CompactCorootTransport
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof

/-! # Cartan germs of a connected discrete-series character -/

noncomputable section
open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped Classical ContDiff Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

/-- A function, typically an already normalized character, has exponential germs
with the given central character on every theta-stable Cartan. -/
def HasCartanExponentialGerms (Φ : G → ℂ) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (t : LieSubalgebra ℝ R.lieAlgebra) (ht : R.IsThetaStableCartan t) (g : G),
    R.IsRegular g → (∀ Y ∈ t, R.adjoint g Y = Y) →
      HasExponentialGerm (R.RepresentsCartanCharacter ht.1 ξ) (fun x : t => Φ (g * R.cartanSlice t x))

variable {R} {Φ : G → ℂ} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}

theorem HasCartanExponentialGerms.pullback (hf : R.HasCartanExponentialGerms Φ ξ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {p : (E →ₗ[ℝ] ℂ) → Prop}
    {t : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsThetaStableCartan t)
    {g : G} (hg : R.IsRegular g) (hfix : ∀ Y ∈ t, R.adjoint g Y = Y)
    (L : E →ₗ[ℝ] t) (hL : Continuous L)
    (hp : ∀ l, R.RepresentsCartanCharacter ht.1 ξ l → p (l.comp L)) :
    HasExponentialGerm p (fun x => Φ (g * R.cartanSlice t (L x))) :=
  (hf t ht g hg hfix).comp L hL hp

variable (R) [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v,w} G} {Θ : R.zeroGroup → ℂ}
  {𝔟 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔟 →ₗ[ℝ] ℂ}

set_option maxHeartbeats 1200000 in
/-- The compact discrete-series formula determines all the exponential germs,
including at regular points on noncompact Cartans. -/
theorem hasCartanExponentialGerms_of_discreteSeries (h₀ : R.zeroGroup = ⊤)
    (hd : R.IsDiscreteSeriesOfParameter 𝔟 lam μ π)
    (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    (hf : R.IsDiscreteSeriesCharacterFormula 𝔟 lam Θ) :
    R.HasCartanExponentialGerms (fun g => (Real.sqrt |R.weylDiscriminant g| : ℂ) *
      Θ ((R.fullSliceEquiv h₀).symm g)) (R.compactCartanCentralCharacter hd.1
        ((compactCartanCharacterData R 𝔟 hd.1).2.2.2.1 lam hd.2.2.1) lam) := by
  have hΔ := (compactCartanCharacterData R 𝔟 hd.1).2.2.2.1 lam hd.2.2.1
  let : μ.IsHaarMeasure := hd.2.2.2.1
  have hu : π.IsUnitary := fun g => hd.2.2.2.2.2.1.1 ((R.fullSliceEquiv h₀).symm g)
  have hloc := R.hasRegularOrbitNumerators_of_discreteSeriesFormula h₀ hd.1 hΔ hd.2.2.1 rfl
    hd.2.2.2.2.1 hu hΘ hf
  intro t ht g hg hfix
  let b : R.cartanSubgroup t := ⟨(R.fullSliceEquiv h₀).symm g, R.mem_cartanSubgroup.mpr hfix⟩
  let D₀ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0
  obtain ⟨τ,hτ,hp⟩ := R.exists_cartanWeightTransport_with_coroots R.isInnerType_of_connectedSpace
    hd.1 hΔ ht D₀
  have hS := R.isSplitCartan_cartanSliceSubalgebra t ht.1
  let W := rootReflectionGroup (R.cartanSliceSubalgebra t)
  let : Finite W := hS.finite_rootReflectionGroup
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨C⟩ := hS.nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hS.nonempty_sortedWeightBasis hX
  have hi := IsHarishChandraParameter.re_eq_zero R hd.1 hd.2.1
  exact (hasExponentialGerm_iff_numerator B C b h₀ ht hg (hτ.1 lam)
    (Θ ∘ (R.fullSliceEquiv h₀).symm)).mpr
    (hloc t ht.1 X hX B C _ (hτ.1 lam) (hp.injective hd.1 ht.1 hd.2.2.1 hi) g hg hfix)

end Langlands.RealReductive.RealReductiveGroup
