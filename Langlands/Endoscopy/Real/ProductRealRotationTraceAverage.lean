import Langlands.Endoscopy.Real.ProductRealRotationTraceKernel
import Langlands.Endoscopy.Real.RealSchurAverage
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof

/-! # Computing the trace product by an ordinary conjugation integral -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup MeasureTheory HilbertSchur
open scoped RealReductive _root_.InnerProductSpace ComplexConjugate
open EllipticPlanes EllipticCohomology CM Parameter Weil.Archimedean

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  (ha : Continuous (α (-1) : G → G)) (X : F.OrientedClasses.{u,v,w} μ φ)
  (V : UnitaryLift α X.out.val) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  [μ.IsHaarMeasure]

/-- The scaled ordinary trace average for the involution, with no extension as input. -/
def traceAverage (ha : Continuous (α (-1) : G → G)) (X : F.OrientedClasses.{u,v,w} μ φ)
    (x : X.out.val.Space) (f k : TestFunction R 1) : ℂ :=
  (∫ g : R.zeroGroup, traceKernel ha X f k g ∂μ) / diagonalSchurFactor R μ X.out.val x

include hc ht in
theorem traceKernel_integral {x : X.out.val.Space} (hx : x ≠ 0) (f k : TestFunction R 1) :
    diagonalSchurFactor R μ X.out.val x ≠ 0 ∧
    Integrable (fun g : R.zeroGroup => traceKernel ha X f k g) μ ∧
    (∫ g : R.zeroGroup, traceKernel ha X f k g ∂μ) =
      diagonalSchurFactor R μ X.out.val x * traceProduct X V f k := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let e := R.fullSliceEquiv (compact_zeroGroup hc ht)
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let : ν.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure ν
  let : ν.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant ν
  have he := e.toHomeomorph.measurableEmbedding
  let π := X.out.val
  have hd := oriented_discreteTerm X
  have hμ : ν.comap (Subtype.val : R.zeroGroup → G) = μ := he.comap_map μ
  have hπ := discreteSeriesHilbertCoefficients R inferInstance (compact_zeroGroup hc ht)
    ν inferInstance π hd.irreducible
  rw [hμ] at hπ
  obtain ⟨hu,hm⟩ := hπ.mp hd.discrete
  have hf : schurFactor π.action ν hm x = diagonalSchurFactor R μ π x := by
    rw [schurFactor,diagonalSchurFactor,coefficientMap_inner]
    congr 1
    refine (he.integral_map (μ := μ) (fun g => conj ⟪x,π.action g x⟫_ℂ * ⟪x,π.action g x⟫_ℂ)).trans ?_
    apply integral_congr_ae
    filter_upwards with g
    rw [inner_conj_symm,mul_comm]
    rfl
  have hne : coefficientMap π.action ν hm x x ≠ 0 := by
    intro hz
    have hae := coefficientMap_ae π.action ν hm x x
    rw [hz] at hae
    have hcont : Continuous (fun g => ⟪x,π.action g x⟫_ℂ) :=
      continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))
    have h₀ := congrFun (Measure.eq_of_ae_eq (hae.symm.trans (Lp.coeFn_zero ℂ 2 ν))
      hcont continuous_const) 1
    change ⟪x,π.action 1 x⟫_ℂ = 0 at h₀
    rw [map_one] at h₀
    change ⟪x,x⟫_ℂ = 0 at h₀
    exact hx (inner_self_eq_zero.mp h₀)
  have h₀ : diagonalSchurFactor R μ π x ≠ 0 := by
    rw [← hf,schurFactor]
    exact div_ne_zero (by simp [hne]) (pow_ne_zero _ (by simp [hx]))
  obtain ⟨ha₁,ha₂⟩ := negativeOperator_trace X V f
  obtain ⟨hb₁,hb₂⟩ := negativeOperator_trace X V k
  have hav := conjugateTrace_integral π.action ν hm hu hd.irreducible hx ha₁ hb₁
  have hker : traceKernel ha X f k = conjugateTrace π.action (V.negativeOperator μ f)
      (V.negativeOperator μ k) := by
    funext g
    rw [traceKernel_eq ha X V]
    rfl
  rw [hker]
  refine ⟨h₀,he.integrable_map_iff.mp hav.1,?_⟩
  have hav' := hav.2
  rw [hf,ha₂,hb₂,mul_assoc] at hav'
  exact (he.integral_map (μ := μ) _).symm.trans hav'

include hc ht in
theorem traceAverage_eq {x : X.out.val.Space} (hx : x ≠ 0) :
    traceAverage ha X x = traceProduct X V := by
  funext f k
  obtain ⟨hne,_,h⟩ := traceKernel_integral ha X V hc ht hx f k
  rw [traceAverage,h,mul_div_cancel_left₀ _ hne]

include hc ht V in
theorem existsUnique_traceAverage_iff {x : X.out.val.Space} (hx : x ≠ 0) (b : TestFunction R 1 → ℂ) :
    (∃! W : UnitaryLift α X.out.val, ∀ f, orientedTrace X W (-1) f = b f) ↔
      ∀ f k, traceAverage ha X x f k = b f * b k := by
  rw [traceAverage_eq ha X V hc ht hx]
  exact existsUnique_orientedTrace_iff X V hc ht b

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
