import Langlands.Covering.KazhdanPatterson.KPComplexRootCharacterExponent
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexFactors
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionFibre

/-! # The complex Jacquet factors for rational diagonal lifts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField KTheory _root_.MeasureTheory
open Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open GeneralLinear (permutation transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussExpansion (projection_y)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "w₀" => permutation 2 ℂ Fin.revPerm
local notation "N" => transvectionUnit (0 : Fin 2) 1 (by decide)
local notation "ec[" p "]" => InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex p)
local notation "E[" p "]" =>
  NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.localCocycle D (Sum.inr p))
local notation "J[" p "]" => C.gaussComplexCoverEquiv (IsTotallyComplex.isComplex p)

/-- A rational unit in the complex coordinate of the completion at `p`. -/
noncomputable def gaussComplexRationalUnit (p : InfinitePlace K) (x : Kˣ) : ℂˣ :=
  kpComplexPlaceUnit p (Units.map
    (RingHom.toMonoidHom (algebraMap K (Langlands.Global.InfiniteCompletion K p))) x)

local notation "a[" p ", " x "]" => gaussComplexRationalUnit p x

/-- In the split complex cover, every additive lift of the upper root has central
coordinate one. The coefficient group is killed by `n` and the root is `n`-divisible. -/
theorem gaussComplexCoverEquiv_upper (p : InfinitePlace K)
    (u : Multiplicative p.Completion →* E[p])
    (hu : ∀ x : p.Completion,
      projection ((D).localCocycle (.inr p)) (u (Multiplicative.ofAdd x)) = N x)
    (x : p.Completion) :
    J[p] (u (Multiplicative.ofAdd x)) = (1, N (ec[p] x)) := by
  apply Prod.ext
  · let ρ := (MonoidHom.fst _ _).comp (J[p].toMonoidHom.comp u)
    change ρ (Multiplicative.ofAdd x) = 1
    have hn : (n : p.Completion) ≠ 0 := by
      intro hz
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact hnc (by simpa only [map_natCast, map_zero] using congrArg ec[p] hz)
    let y : p.Completion := x / n
    have hy : n • y = x := by
      rw [nsmul_eq_mul]
      dsimp [y]
      field_simp
    rw [← hy, ofAdd_nsmul, map_pow]
    exact Subtype.ext ((mem_rootsOfUnity n _).mp (ρ (Multiplicative.ofAdd y)).property)
  · rw [C.gaussComplexCoverEquiv_snd (IsTotallyComplex.isComplex p), hu]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ec[p] (Matrix.transvection 0 1 x i j) =
      Matrix.transvection 0 1 (ec[p] x) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

/-- The linear component of a rational diagonal lift at a complex place is the
diagonal of the embedded rational units. -/
theorem gaussComplexCoverEquiv_snd_rationalDiagonal
    (y : (Fin 2 → Kˣ) → (D).RestrictedLocalCovers)
    (hy : ∀ γ, (D).coverMap (y γ) = C.rationalLift (diagonalMatrixUnits K γ))
    (p : InfinitePlace K) (γ : Fin 2 → Kˣ) :
    (J[p] (y γ (.inr p))).2 = diagonalUnits (fun i => a[p, γ i]) := by
  rw [C.gaussComplexCoverEquiv_snd (IsTotallyComplex.isComplex p),
    projection_y hζ C.hc C.ρ C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective y hy γ (.inr p)]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ec[p] (Matrix.diagonal (fun k => algebraMap K p.Completion (γ k : K)) i j) =
    Matrix.diagonal (fun k => ec[p] (algebraMap K p.Completion (γ k : K))) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

omit [NumberField K] in
private theorem complexRationalUnit_norm_sq (p : InfinitePlace K) (x : Kˣ) :
    ‖(a[p, x] : ℂ)‖ ^ 2 = p (x : K) ^ p.mult := by
  rw [gaussComplexRationalUnit, norm_kpComplexPlaceUnit, (IsTotallyComplex.isComplex p).mult_eq_two]
  congr 1
  change ‖((WithAbs.equiv p.1).symm (x : K) : p.Completion)‖ = p (x : K)
  rw [InfinitePlace.Completion.norm_coe]
  rfl

local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
/-- At the right translate by `diag(X,1)`, the complex Jacquet integral splits
into the two weights from the rank-two expansion and the Jacquet integral
with the additive character scaled by `X`. -/
theorem gaussComplexJacquetIntegral_eq_expansionFactors
    (S : Finset (Langlands.Global.FinitePlace K))
    (hB : kpRankTwoWhittakerAdelicTorus C.datum S ≤
      borelPreimage (kpNumberFieldAdelicProjection C.datum))
    (ωStar : kpRankTwoWhittakerAdelicTorus C.datum S →* ℂˣ)
    (ε : rootsOfUnity n K →* ℂˣ)
    (hε : ∀ (b : rootsOfUnity n K)
      (hb : inl (D).cocycle b ∈ kpRankTwoWhittakerAdelicTorus D S),
      ωStar ⟨inl (D).cocycle b, hb⟩ = ε b)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (ν : Fin 2 → ℂ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ωStar.comp (Subgroup.inclusion hle) = kpEisensteinTwist D 0 ν ω)
    (y : (Fin 2 → Kˣ) → (D).RestrictedLocalCovers)
    (hy : ∀ γ, (D).coverMap (y γ) = C.rationalLift (diagonalMatrixUnits K γ))
    (p : InfinitePlace K) [MeasurableSpace p.Completion] [BorelSpace p.Completion]
    (k : Fin 2 → ℤ) (e : Fin 2 → ℂ)
    (hdiag : ∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i))
    (ψ : AddChar p.Completion Circle) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (u : Multiplicative p.Completion →* E[p])
    (hu : ∀ x : p.Completion,
      projection ((D).localCocycle (.inr p)) (u (Multiplicative.ofAdd x)) = N x)
    {F : G → ℂ} (hF : F ∈ principalSeries ℂ 2 (kpComplexCharacterFamily k (e + ν)))
    (w : E[p]) (hw : J[p] w = (1, w₀)) (γ : Fin 2 → Kˣ) (X : Kˣ) :
    kpRankTwoWhittakerLocalJacquetIntegral u ψ (μ.map ec[p].symm)
        (kpRankTwoGaussComplexCoverSection J[p] ε F) (y γ (.inr p)) w (y ![X, 1] (.inr p)) =
      kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr p) (y γ (.inr p)) *
        (kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr p) (w * y ![X, 1] (.inr p) * w⁻¹) *
          ((p (X : K) ^ p.mult : ℝ) : ℂ)) *
        kpRankTwoGaussComplexJacquetIntegral μ (kpRankTwoGaussComplexPhase ec[p] ψ a[p, X]) F := by
  let e₀ := InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
  have hec : MeasurableEmbedding ec[p].symm :=
    e₀.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hh := C.gaussComplexCoverEquiv_snd_rationalDiagonal y hy p ![X, 1]
  have hd : (fun i => a[p, (![X, 1] : Fin 2 → Kˣ) i]) = ![a[p, X], 1] := by
    funext i
    fin_cases i <;> simp [gaussComplexRationalUnit]
  rw [hd] at hh
  rw [kpRankTwoGaussComplexJacquetIntegral_eq_weights D S hB ωStar
    C.gaussComplexSplitting C.gaussComplexSplitting_projection ε hε ω ν hle
    (DFunLike.congr_fun hω) p J[p]
    (C.gaussComplexCoverEquiv_inl (IsTotallyComplex.isComplex p))
    (C.gaussComplexCoverEquiv_apply_splitting p) k e hdiag ec[p] hec ψ μ u
    (y γ (.inr p)) w (y ![X, 1] (.inr p)) hF (fun i => a[p, γ i]) a[p, X]
    (C.gaussComplexCoverEquiv_upper p u hu) hw
    (C.gaussComplexCoverEquiv_snd_rationalDiagonal y hy p γ) hh,
    kpRankTwoGaussComplexWeylWeight, complexRationalUnit_norm_sq]

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
