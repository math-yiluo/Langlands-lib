import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerComplexWeights
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Global.AdelicLocalApproximation

/-! # The product of complex Jacquet integrals in rank two -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Archimedean Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open _root_.MeasureTheory
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "P[" p "]" => ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex p)
local notation "E[" p "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
local notation "pr[" p "]" => projection (D.localCocycle (Sum.inr p))
local notation "ec[" p "]" => InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex p)

include hj in
theorem IsKPComplexPlaceSplitting.rankTwo_projection (p : NumberField.InfinitePlace K)
    (g : Langlands.GeneralLinear 2 ℂ) :
    kpNumberFieldAdelicProjection D (D.localEmbedding (.inr p) (j p g)) = P[p].inclusion 2 g := by
  apply kpAdelicGL_ext
  rintro (v | v)
  · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (by simp)]
    symm
    apply Matrix.GeneralLinearGroup.ext
    intro i l
    change (finitePlaceCompletionRingEquiv v).symm
      ((AdelicGL.finite K 2 (P[p].inclusion 2 g)) i l v) = _
    rw [ArchimedeanPlaceModel.finite_inclusion]
    by_cases h : i = l <;> simp [h] <;> rfl
  · by_cases hv : v = p
    · subst v
      rw [kpAdelicGLEval_projection_localEmbedding_self]
      apply E[p].injective
      exact ((hj p).2 g).trans (P[p].component_inclusion g).symm
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hv (Sum.inr_injective h))]
      exact (P[p].completionComponent_inclusion_of_ne g hv).symm

local notation "emb[" p ", " a "]" => Units.mapEquiv (RingEquiv.toMulEquiv ec[p]) (Units.map
  (RingHom.toMonoidHom (algebraMap K (Langlands.Global.InfiniteCompletion K p))) a)

include hj in
theorem exists_kpRankTwoComplexDiagonalLift
    (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
    (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))
    (p : NumberField.InfinitePlace K) (γ : Fin 2 → Kˣ) :
    ∃ a : rootsOfUnity n K, y γ (.inr p) = inl _ a * j p (diagonalUnits (fun i => emb[p, γ i])) := by
  have hy' := kpAdelicGLEval_projection_coverMap (D := D) (y γ) (.inr p)
  rw [hy, hσ, kpAdelicGLEval_rational_diagonalMatrixUnits] at hy'
  have he : E[p] (pr[p] (y γ (.inr p))) = diagonalUnits (fun i => emb[p, γ i]) := by
    change E[p] (y γ (.inr p)).right = _
    rw [← hy']
    apply Units.ext
    apply Matrix.ext
    intro i l
    change ec[p] (Matrix.diagonal (fun k => algebraMap K p.Completion (γ k : K)) i l) =
      Matrix.diagonal (fun k => ec[p] (algebraMap K p.Completion (γ k : K))) i l
    by_cases h : i = l
    · subst l
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
  have h := eq_inl_mul_splitting (j := j p) (L := E[p]) (hj p).2 (y γ (.inr p))
  rw [he] at h
  exact ⟨_, h⟩

omit [IsTotallyComplex K] in
theorem kpRankTwoScaledCharacter_inr (ψ : AddChar (Adeles K) Circle) (a : Kˣ)
    (p : NumberField.InfinitePlace K) :
    (ψ.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K (Adeles K) (a : K)))).compAddMonoidHom
      (kpAdeleSingle (.inr p)) =
    (ψ.compAddMonoidHom (kpAdeleSingle (.inr p))).compAddMonoidHom
      (AddMonoidHom.mulLeft (algebraMap K (placeCompletion K (.inr p)) (a : K))) := by
  apply AddChar.ext
  intro x
  change ψ (algebraMap K (Adeles K) (a : K) * kpAdeleSingle (.inr p) x) =
    ψ (kpAdeleSingle (.inr p) (algebraMap K (placeCompletion K (.inr p)) (a : K) * x))
  exact (congrArg (fun t => ψ (algebraMap K (Adeles K) (a : K) * t))
    (kpAdeleSingle_inr_eq_infiniteAdditiveInclusion p x)).trans
      ((congrArg ψ (AdelicLocalApproximation.mul_infiniteAdditiveInclusion K _ p x)).trans
        (congrArg ψ (kpAdeleSingle_inr_eq_infiniteAdditiveInclusion p _)).symm)

local notation "Place" => NumberField.InfinitePlace K
local notation "Parameters" => Fin 2 → ℂ
local notation "G" => Langlands.GeneralLinear 2 ℂ

set_option maxHeartbeats 1600000 in
/-- For a rational change of additive character and the compensating right translate,
the product of the complex integrals separates into a nowhere-zero entire scalar,
the coordinate Jacquet product, and the weights of the rational diagonal. -/
theorem exists_kpRankTwoWhittakerArchimedeanProduct
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
    (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))
    (S : Finset (Langlands.Global.FinitePlace K))
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (ε : rootsOfUnity n K →* ℂˣ)
    (hε : ∀ (a : rootsOfUnity n K) (ha : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S),
      ωStar ⟨_, ha⟩ = ε a)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = ω m)
    (k : Place → Fin 2 → ℤ) (s : Place → Parameters)
    (hdiag : ∀ (p : Place) (d : Fin 2 → ℂˣ),
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
        ((D.localEmbedding (.inr p)).comp (j p)) (hj.rankTwo_projection D p) d) : ℂ) =
        ∏ i, kpComplexCharacter (k p i) (s p i) (d i))
    (ψ : AddChar (Adeles K) Circle)
    (hψ : ∀ (p : Place) (x : Langlands.Global.InfiniteCompletion K p),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K p x) =
        Langlands.LocalFactor.Archimedean.complexStandardCharacter (ec[p] x))
    (a : Kˣ) (F : Place → Parameters → G → ℂ)
    (hF : ∀ p, IsKPComplexFlatFamily (k p) (F p)) :
    let ψa := ψ.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K (Adeles K) (a : K)))
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ (∀ z, B z ≠ 0) ∧
      ∀ (z : ℂ) (γ : Fin 2 → Kˣ),
        (∏ p : Place,
          letI : MeasurableSpace (placeCompletion K (.inr p)) := borel _
          kpRankTwoWhittakerLocalJacquetIntegral (kpLocalUpperRootLift D hA (.inr p))
            (ψa.compAddMonoidHom (kpAdeleSingle (.inr p))) (kpComplexPlaceMeasure p)
            (kpGenuineExtension (D.localCocycle (.inr p)) (j p) E[p] ε
              (F p (s p + z • kpRankTwoRootDirection)))
            (y γ (.inr p)) (j p (GeneralLinear.permutation 2 ℂ Fin.revPerm))
            (y ![a, 1] (.inr p))⁻¹) =
        B z * kpRankTwoJacquetLineProduct s (fun p t => kpComplexCoordinateJacquetIntegral (F p t)) z *
          ∏ p : Place, kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr p) (y γ (.inr p)) *
            ((kpRankTwoLocalRootAbs D (.inr p) (y γ (.inr p)) : ℂ) ^ (z / 2)) := by
  intro ψa
  let b (p : Place) := algebraMap K (placeCompletion K (.inr p)) (a : K)
  let β (p : Place) := emb[p, a]
  have hb (p : Place) : b p ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  choose cμ hμ₀ hμtop hμ using fun p => exists_kpComplexPlaceMeasure_map_mulLeft p (hb p)
  choose ζ hζ using exists_kpRankTwoComplexDiagonalLift D hj σ hσ y hy
  have hζa (p : Place) : y ![a, 1] (.inr p) = inl _ (ζ p ![a, 1]) *
      j p (diagonalUnits ![β p, 1]) := by
    have hd : (fun i => emb[p, (![a, 1] : Fin 2 → Kˣ) i]) = ![β p, 1] := by
      funext i
      fin_cases i
      · rfl
      · simp
    rw [hζ p ![a, 1], hd]
  let B (p : Place) (z : ℂ) := (ε (ζ p ![a, 1])⁻¹ : ℂ) *
    principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily (k p) (s p + z • kpRankTwoRootDirection))
      ![1, (β p)⁻¹] * (cμ p).toReal
  refine ⟨fun z => ∏ p, B p z, ?_, ?_, ?_⟩
  · apply differentiable_finset_prod_fun
    intro p _
    exact ((differentiable_const _).mul (differentiable_principalSeriesCharacter_kpRankTwoRootDirection
      (k p) (s p) ![1, (β p)⁻¹])).mul (differentiable_const _)
  · intro z
    exact Finset.prod_ne_zero_iff.mpr fun p _ =>
      mul_ne_zero (mul_ne_zero (Units.ne_zero _) (principalSeriesCharacter_kpComplex_ne_zero _ _ _))
        (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (hμ₀ p) (hμtop p)).ne')
  intro z γ
  rw [kpRankTwoJacquetLineProduct, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  let _ : MeasurableSpace (placeCompletion K (.inr p)) := borel _
  let ψp := ψ.compAddMonoidHom (kpAdeleSingle (.inr p))
  have hψp (x : placeCompletion K (.inr p)) :
      ψp x = Langlands.LocalFactor.Archimedean.complexStandardCharacter (ec[p] x) :=
    (congrArg ψ (kpAdeleSingle_inr_eq_infiniteAdditiveInclusion p x)).trans (hψ p x)
  have hloc := kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_mul_coordinate D hA hj p ε
    ((hF p).1 (s p + z • kpRankTwoRootDirection)) ψp hψp (hb p) (β p) rfl
    (cμ p) (hμ p) (ζ p γ) (ζ p ![a, 1]) (fun i => emb[p, γ i])
  have hw := kpRankTwoWhittakerLocalWeight_inr_mul_rootAbs D S hB ωStar j (fun w => (hj w).2)
    (hj.rankTwo_projection D) ε hε ω hle hω p (k p) (s p) (hdiag p) (ζ p γ) (fun i => emb[p, γ i]) z
  dsimp only at hw
  rw [← hζ p γ] at hw hloc
  rw [← hζa p, ← kpRankTwoScaledCharacter_inr ψ a p] at hloc
  rw [hw]
  refine hloc.trans ?_
  dsimp only [B]
  ring

end Langlands.KazhdanPatterson
