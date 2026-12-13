import Langlands.Representation.RealReductive.CartanSlicePolynomialBound
import Langlands.Representation.RealReductive.CartanSliceTestBound
import Langlands.Representation.RealReductive.FullSliceCharacterAnalyticSpace
import Langlands.Representation.RealReductive.FullSliceRegularCharacterConjugation
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityStatement
import Langlands.Representation.RealReductive.TemperedCharacterLocalBound
import Langlands.Representation.RealReductive.ThetaStableCartanPolynomialBound
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-! # The basic inequality for tempered characters on the full norm-one group -/

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.Archimedean MeasureTheory Set
open scoped Classical ContDiff Manifold Topology
set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

set_option maxHeartbeats 1500000 in
/-- The square root of the absolute Weyl discriminant times the absolute
character has polynomial growth in Cartan length on the regular set. -/
theorem temperedCharacterBasicInequality : TemperedCharacterBasicInequalityStatement.{u,v,w} R := by
  intro hR h₀ μ hμ π Θ hirr ht hΘ
  have hu : π.IsUnitary := fun g => ht.1 ⟨g,by rw [h₀]; trivial⟩
  have hs : R.lieSplitComponent = ⊥ := by
    apply eq_bot_iff.mpr
    intro Y hY
    exact R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hR hY (by rw [h₀]; trivial)
  let θ := Θ ∘ (R.fullSliceEquiv h₀).symm
  have hconj (g : G) (hg : R.IsRegular g) (k : G) : θ (k * g * k⁻¹) = θ g := by
    let : MeasurableSpace G := borel G
    let : BorelSpace G := ⟨rfl⟩
    exact R.fullSliceCharacter_conj h₀ hs hΘ k (fun x => (R.isRegular_mul_mul_inv_iff k x).mpr) hg
  obtain ⟨d⟩ := R.nonempty_iwasawaCoordinates
  have htest := ht.hasSphericalTestBound_full hR d h₀ hΘ
  let F := fun g => Real.sqrt |R.weylDiscriminant g| * ‖θ g‖
  have hc (k g : G) (hg : R.IsRegular g) : F (k * g * k⁻¹) = F g := by
    unfold F
    rw [R.weylDiscriminant_mul_mul_inv, hconj g hg k]
  suffices ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ ∀ g : G, R.IsRegular g →
      F g ≤ C * (1 + R.cartanLength g) ^ m by
    obtain ⟨C,m,hC,hm,h⟩ := this
    refine ⟨C,m,hC,hm,fun x hx => ?_⟩
    have he : θ (x : G) = Θ x := congrArg Θ ((R.fullSliceEquiv h₀).symm_apply_apply x)
    simpa only [F, he] using h (x : G) hx
  apply R.exists_polynomialBound_of_thetaStableCartan hR h₀ F hc
  intro 𝔱 h𝔱
  have hsplit := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1
  obtain ⟨C⟩ := hsplit.nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hsplit.nonempty_sortedWeightBasis hX
  have htB : R.HasCartanSliceTestBound B (sphericalXi d) θ := fun _ hδ _ hW =>
    R.exists_cartanSlice_testBound B htest hconj h𝔱.1 hδ hW
  obtain ⟨S,hfd,han,hexp⟩ := R.exists_analyticSpace_fullSliceCharacter hR h₀ hirr hu hΘ h𝔱.1 hX B C
  exact R.polynomialBound_of_cartanSlice_test B h₀ h𝔱 htB d.sphericalXi_discriminant
    (R.cartanSliceRestrictForm 𝔱 (C.rho X)) han hexp

end Langlands.RealReductive
