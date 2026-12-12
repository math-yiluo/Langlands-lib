import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPlaceData
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSelfDualHaar

/-! # The rank-two Gauss expansion with the finite Haar masses -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

/-- The finite scalar in the Gauss expansion, before the infinite Weyl weight. -/
def finiteGaussExpansionConstant {K : Type u} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) (𝔄 : Ideal (𝓞 K))
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _)) : ℂ :=
  ((kpGaussModulusUnits (K := K) S n).index : ℂ) * (Ideal.absNorm 𝔄 : ℂ)⁻¹ *
    (kpGaussFiniteIntegerMass S μ : ℂ)

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
set_option hygiene false in
local notation "σ" => (⟨σ₀,
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor⟩ :
  {lift : RationalGL K 2 →* (D₀).cocycle.Extension //
    ∀ γ, kpNumberFieldAdelicProjection (D₀) (lift γ) = AdelicGL.rational K 2 γ})
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)
  [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]

omit [NumberField.IsTotallyComplex K] in
private theorem expansionConstant_eq_mass {𝔄 : Ideal (𝓞 K)}
    (h𝔄 : 𝔄 ≠ ⊥) (hS𝔄 : ∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal) (W : ℂˣ) :
    expansionConstant (S := S) μ (fun v => (idealOrder 𝔄 v : ℤ)) W =
      (Ideal.absNorm 𝔄 : ℂ)⁻¹ * (kpGaussFiniteIntegerMass S μ : ℂ) * (W : ℂ)⁻¹ := by
  have hmass : ∏ v ∈ S, vol μ v 0 = kpGaussFiniteIntegerMass S μ := by
    unfold kpGaussFiniteIntegerMass
    refine Finset.prod_congr rfl fun v _ => ?_
    let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
    have hlat : (FML.lattice (placeCompletion K (.inl v)) 0 : Set (placeCompletion K (.inl v))) =
        (kpNumberFieldIntegralRings (K := K) (.inl v) : Set (placeCompletion K (.inl v))) := by
      ext x
      exact (mem_integralRing_iff_mem_lattice' v x).symm
    rw [vol, measureReal_def, hlat]
  have hnorm : ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-((idealOrder 𝔄 v : ℕ) : ℤ)) =
      ((Ideal.absNorm 𝔄 : ℕ) : ℝ)⁻¹ := by
    rw [absNorm_eq_prod_idealOrder h𝔄 hS𝔄, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [zpow_neg, zpow_natCast, Nat.cast_pow]
  unfold expansionConstant
  rw [Finset.prod_mul_distrib, hnorm, hmass]
  push_cast
  rfl

/-- For an argument satisfying the finite conductor condition, the scalar in the
rank-two expansion uses the product of the actual integer-ring masses at `S`. -/
theorem finiteWhittakerCoefficient_eq_gaussSeries_of_gaussArgument
    (A : ArithData (D₀) P) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (hS𝔄 : ∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal)
    (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (placeCompletion K (.inl v))
            ((idealOrder 𝔄 v : ℤ) + lElt t v) : Set _), localAddChar ψ v (-x) ∂μ v)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    (hω : letI := (D₀).adelicTopology; Continuous P.ωStar)
    (hω' : ∀ (γ : Fin 2 → Kˣ) (h : kpRankTwoWhittakerAdelicTorus (D₀) S),
      (h : (D₀).cocycle.Extension) = σ₀ (diagonalMatrixUnits K γ) → P.ωStar h = 1)
    (hS : IsPrincipalIdealRing R[K, S])
    (wInf : ∀ w : InfinitePlace K, ((D₀).localCocycle (.inr w)).Extension)
    (hwInf : ∀ w, projection ((D₀).localCocycle (.inr w)) (wInf w) =
      GeneralLinear.permutation 2 (placeCompletion K (.inr w)) Fin.revPerm)
    (W : ℂˣ) (hW : (W : ℂ) = ∏ w : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
          (wInf w * y t (.inr w) * (wInf w)⁻¹) *
        ((w ((t 0 : K) / (t 1 : K)) ^ w.mult : ℝ) : ℂ))
    (X : R[K, S]) (hX : (X : K) = (t 0 : K) / (t 1 : K))
    (hArg : IsKPRankTwoGaussArgument ψ 𝔄 (X : K))
    (T : KPGaussRepresentativeFamily ψ S n X) (h32 : (3 : ℝ) / 2 < A.σφ)
    (χφ : {χ' : HeckeCharacter K // A.φ.IsHeckeExtension χ'}) :
    kpRankTwoFiniteWhittakerCoefficient (D₀) σ A.χ (infWeight (D₀) P y)
        (jacquetFactor (D₀) P ψ μ y t) =
      finiteGaussExpansionConstant S n 𝔄 μ * (W : ℂ)⁻¹ *
        kpGaussDirichletSeries hζ P.ε⁻¹ ψ X A.φ T χφ := by
  classical
  have hX0 : ((t 0 : K) / (t 1 : K)) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  have hXne : X ≠ 0 := fun h => hX0 (hX.symm.trans (congrArg Subtype.val h))
  have hargRatio : IsKPRankTwoGaussArgument ψ 𝔄 ((t 0 : K) / (t 1 : K)) := hX ▸ hArg
  have hHaar : ∀ v : FinitePlace K, letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      (μ v).IsAddHaarMeasure := fun v => (hμ v).1
  have hμO : ∀ v ∉ S, vol μ v 0 = 1 := fun v hv => vol_zero_eq_one ψ hψ μ hv (hμ v)
  have hlX (v : FinitePlace K) :
      FML.ord (placeCompletion K (.inl v))
        (algebraMap K (placeCompletion K (.inl v)) ((t 0 : K) / (t 1 : K))) =
        ((lElt t v : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap' v hX0, valuation_ratio_eq, WithZero.log_exp, neg_neg]
  have hψS (v : FinitePlace K) (_ : v ∈ S) (x : placeCompletion K (.inl v))
      (hx : x ∈ FML.lattice (placeCompletion K (.inl v)) ((idealOrder 𝔄 v : ℤ) + lElt t v)) :
      localAddChar ψ v (-x) = 1 := localAddChar_eq_one_of_argument ψ h𝔄 hargRatio v (hlX v) x hx
  have : Nonempty (KTheory.NumberFieldPlace K) := ⟨Sum.inr (Classical.arbitrary _)⟩
  obtain ⟨s', hs'⟩ := (D₀).coverMap_surjective (σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
  obtain ⟨hidx, hidx0⟩ := relIndex_rationalPowerCenter hζ hc ρ hJ s hs hcoeff hTor hS
    (fun v hv => P.L.tameAway v hv) A.hle
  let Q := rationalTorus (D₀) S σ₀
  let P' := kpRationalPowerCenterTorus (D₀) 0 σ₀
  have : (P'.subgroupOf Q).FiniteIndex := ⟨hidx0⟩
  have hsum := tsum_theta_eq hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO
    (fun v => (idealOrder 𝔄 v : ℤ)) hjac hy hs' hω hω' hS hψS
    (fun v hv => valuation_le_one_of_argument ψ hψ h𝔄 hS𝔄 hargRatio hv)
    wInf hwInf W hW X hX hXne T h32 (P' := P') (fun q hq => A.hle hq)
  change (HeckeEulerProduct.inverseEulerProduct A.χ 1)⁻¹ *
    (∑' q : (Fin 2 → Kˣ) ⧸ P', theta (D₀) P ψ μ y t q.out) = _
  rw [hsum, hidx]
  unfold finiteGaussExpansionConstant kpGaussDirichletSeries
  rw [kpGaussFiniteHeckeLFunction_heckeExtension hζ hc ρ hJ s hs hcoeff P A hS χφ,
    tsum_mul_left, expansionConstant_eq_mass μ h𝔄 hS𝔄 W]
  ring

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
