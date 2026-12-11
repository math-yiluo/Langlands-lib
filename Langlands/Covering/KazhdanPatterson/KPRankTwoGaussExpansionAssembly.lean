import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionRange
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionSums

/-! # The sum of the rank-two Whittaker terms as a series of Gauss sums -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
    (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (KTheory.placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)
  [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  (A : ArithData (D₀) P) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
  (hHaar : ∀ v : FinitePlace K,
    letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
    (μ v).IsAddHaarMeasure)
  (hμO : ∀ v ∉ S, vol μ v 0 = 1) (e : FinitePlace K → ℤ)
  (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
    jacquetFactor (D₀) P ψ μ y t γ v =
      kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
        ∫ x in (FML.lattice (KTheory.placeCompletion K (.inl v)) (e v + lElt t v) : Set _),
          localAddChar ψ v (-x) ∂μ v)
  (hψS : ∀ v ∈ S, ∀ x ∈ FML.lattice (KTheory.placeCompletion K (.inl v)) (e v + lElt t v),
    localAddChar ψ v (-x) = 1)
  (hX : ∀ v ∉ S, v.valuation K ((t 0 : K) / (t 1 : K)) ≤ 1)
  (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
  {s' : (D₀).RestrictedLocalCovers}
  (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
  (hω : letI := (D₀).adelicTopology; Continuous P.ωStar)
  (hω' : ∀ (t : Fin 2 → Kˣ) (h : kpRankTwoWhittakerAdelicTorus (D₀) S),
    (h : (D₀).cocycle.Extension) = σ₀ (diagonalMatrixUnits K t) → P.ωStar h = 1)
  (hS : IsPrincipalIdealRing R[K, S])

include hcoeff hTor A hψ hHaar hμO hjac hy hs' hω hω' hS in
/-- Every term of the rank-two Whittaker expression has multipliable local factors. -/
theorem multipliable_jacquetFactor (γ : Fin 2 → Kˣ) :
    Multipliable (jacquetFactor (D₀) P ψ μ y t γ) := by
  rcases mem_range_or_exists_jacquetFactor_eq_zero hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t e hjac hy
    hS γ with ⟨C, hC⟩ | ⟨v, hv⟩
  · have hq : (translate t C.out.val)⁻¹ * γ ∈ rationalTorus (D₀) S σ₀ :=
      QuotientGroup.eq.mp hC.symm
    obtain ⟨S₀, -, -, hprod⟩ := hasProd_jacquetFactor_translate hζ hc ρ hJ s hs hcoeff hTor P ψ μ
      y t A hψ hHaar hμO hy hs' C.out
    have h := theta_mul (D₀) P ψ μ y t hy hω hω'
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
      hq (translate t C.out.val) hprod.multipliable
    rw [mul_inv_cancel_left] at h
    exact h.1
  · exact (hasProd_zero_of_exists_eq_zero ⟨v, hv⟩).multipliable

include hcoeff hTor A hψ hHaar hμO hjac hy hs' hω hω' hS in
/-- **Invariance of the terms.** The terms are invariant under right translation by `Q`. -/
theorem theta_mul_eq (γ : Fin 2 → Kˣ) {q : Fin 2 → Kˣ} (hq : q ∈ rationalTorus (D₀) S σ₀) :
    theta (D₀) P ψ μ y t (γ * q) = theta (D₀) P ψ μ y t γ :=
  (theta_mul (D₀) P ψ μ y t hy hω hω'
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
    hq γ (multipliable_jacquetFactor hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO e hjac
      hy hs' hω hω' hS γ)).2

include hcoeff hTor A hψ hHaar hμO hjac hy hs' hω hω' hS in
/-- **The sum of the terms.** The sum over `(Fin 2 → Kˣ) ⧸ P'` of the terms of the rank-two
Whittaker expression, for a subgroup `P'` of finite index in the rational torus `Q`, is the index
`[Q : P']` times the series of `κ` times the Gauss sum terms. -/
theorem tsum_theta_eq (hψS : ∀ v ∈ S, ∀ x ∈ FML.lattice (KTheory.placeCompletion K (.inl v))
      (e v + lElt t v), localAddChar ψ v (-x) = 1)
    (hX : ∀ v ∉ S, v.valuation K ((t 0 : K) / (t 1 : K)) ≤ 1)
    (wInf : ∀ w : InfinitePlace K, ((D₀).localCocycle (.inr w)).Extension)
    (hwInf : ∀ w, projection ((D₀).localCocycle (.inr w)) (wInf w) =
      GeneralLinear.permutation 2 (KTheory.placeCompletion K (.inr w)) Fin.revPerm)
    (W : ℂˣ) (hW : (W : ℂ) = ∏ w : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
          (wInf w * y t (.inr w) * (wInf w)⁻¹) *
        ((w ((t 0 : K) / (t 1 : K)) ^ w.mult : ℝ) : ℂ))
    (X : R[K, S]) (hXdef : (X : K) = (t 0 : K) / (t 1 : K)) (hX0 : X ≠ 0)
    (T : KPGaussRepresentativeFamily ψ S n X) (h32 : (3 : ℝ) / 2 < A.σφ)
    {P' : Subgroup (Fin 2 → Kˣ)} (hPQ : P' ≤ rationalTorus (D₀) S σ₀)
    [Finite (rationalTorus (D₀) S σ₀ ⧸ P'.subgroupOf (rationalTorus (D₀) S σ₀))] :
    ∑' x : (Fin 2 → Kˣ) ⧸ P', theta (D₀) P ψ μ y t x.out =
      (P'.relIndex (rationalTorus (D₀) S σ₀) : ℂ) *
        ∑' C, expansionConstant (S := S) μ e W * kpGaussDirichletTerm hζ P.ε⁻¹ ψ X A.φ T C := by
  refine tsum_quotient_eq_relIndex_mul_tsum hPQ (theta (D₀) P ψ μ y t)
    (fun g q hq => theta_mul_eq hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO e hjac hy hs'
      hω hω' hS g hq)
    (fun C => expansionConstant (S := S) μ e W * kpGaussDirichletTerm hζ P.ε⁻¹ ψ X A.φ T C) ?_
    (fibreMap hζ hc ρ hJ s hs hcoeff hTor t) ?_ ?_
  · refine ((KPRankTwoGaussSummability.summable_norm_kpGaussDirichletTerm hζ
      (fun v hv => P.L.tameAway v hv) P.ε⁻¹ hψ X hX0 A.φ T A.hσ h32).mul_left
        ‖expansionConstant (S := S) μ e W‖).congr fun C => ?_
    rw [norm_mul]
  · intro x hx
    rcases mem_range_or_exists_jacquetFactor_eq_zero hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t e hjac
      hy hS x.out with ⟨C, hC⟩ | ⟨v, hv⟩
    · exact absurd ⟨C, by rw [← hC, QuotientGroup.out_eq']⟩ hx
    · unfold theta
      rw [(hasProd_zero_of_exists_eq_zero ⟨v, hv⟩).tprod_eq, mul_zero]
  · intro C
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (rationalTorus (D₀) S σ₀) (translate t C.out.val)
    have hθ : theta (D₀) P ψ μ y t (fibreMap hζ hc ρ hJ s hs hcoeff hTor t C).out =
        theta (D₀) P ψ μ y t (translate t C.out.val) := by
      unfold fibreMap
      rw [hh]
      exact theta_mul_eq hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO e hjac hy hs' hω hω'
        hS _ h.2
    rw [hθ]
    exact hasSum_fibre hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO e hjac hψS hX hy hs'
      wInf hwInf W hW hω hω' hS X hXdef T C

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
