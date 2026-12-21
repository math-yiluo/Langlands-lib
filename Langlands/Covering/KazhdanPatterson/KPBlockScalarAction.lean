import Langlands.Covering.KazhdanPatterson.KPCompactInducingData
import Langlands.Representation.Parabolic.LeviCenterRestriction

/-! # Action of the positive split centre on the fixed part of compact induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal InnerProductSpace Matrix.Norms.Operator
open MeasureTheory NumberField

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis GeneralLinearResidual
open Langlands.TraceFormula.RestrictedTensor AdelicBlockDeterminantCharacter PositiveRealTorus

variable {n : ℕ} (B : BlockShape n)

/-- Logarithmic block heights of a common scalar with log idele norm `t`. -/
def kpInfiniteScalarHeight (t : ℝ) : Multiplicative (EuclideanSpace ℝ (Fin B.length)) :=
  Multiplicative.ofAdd (WithLp.toLp 2 fun i => (B.size i : ℝ) * t)

variable (K : Type) [Field K] [NumberField K]
local notation "s" => kpInfiniteBlockSection K B
local notation "G" => InfiniteAdelicGL K n
local notation "Z" => fun t : ℝ => Matrix.GeneralLinearGroup.scalar (Fin n)
  (PositiveRealIdeles.infinite K (PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ))))

theorem kpInfiniteBlockSection_scalar (t : ℝ) :
    (s (kpInfiniteScalarHeight B t)).val = Matrix.GeneralLinearGroup.scalar (Fin n)
      (PositiveRealIdeles.infinite K (PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ)))) := by
  let z := PositiveRealIdeles.infinite K (PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ)))
  refine Eq.trans ?_ (B.leviEmbedding_diagonalScalar (InfiniteAdeles K) z)
  apply congrArg (B.leviEmbedding (InfiniteAdeles K))
  funext i
  have hd : (B.size i : ℝ) ≠ 0 := by exact_mod_cast (B.positive i).ne'
  change Matrix.GeneralLinearGroup.scalar _ (PositiveRealIdeles.infinite K
    (PositiveRealTorus.expUnit ((B.size i * t) / (B.size i * (Module.finrank ℚ K : ℝ))))) = _
  rw [mul_div_mul_left _ _ hd]

theorem kpInfiniteBlockModulus_scalar (t : ℝ) : kpInfiniteBlockModulus K B (s (kpInfiniteScalarHeight B t)) = 1 := by
  let q := s (kpInfiniteScalarHeight B t)
  let m := B.leviProjection (InfiniteAdeles K) q
  have hd (i : Fin B.length) : kpSplitLog (infiniteDeterminantNorm K (B.size i) (m i)) =
      (B.size i : ℝ) * t := congrArg (fun x => x.toAdd i)
        (kpInfiniteBlockHeight_section K B (kpInfiniteScalarHeight B t))
  change infiniteLeviCharacter K B m = 1
  rw [infiniteLeviCharacter_apply]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => div_eq_one.mpr ?_
  apply kpSplitLog.injective
  rw [kpSplitLog_pow, kpSplitLog_pow, hd, hd, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem kpInfiniteInducingScalar_centre (t : ℝ) (a : Fin B.length → ℝ) :
    kpInfiniteInducingScalar K B a (s (kpInfiniteScalarHeight B t)) =
      Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I) := by
  let q := s (kpInfiniteScalarHeight B t)
  have hd (i : Fin B.length) : kpSplitLog (infiniteBlockDeterminantNorm K B i
      (B.leviProjection (InfiniteAdeles K) q)) = (B.size i : ℝ) * t :=
    congrArg (fun x => x.toAdd i) (kpInfiniteBlockHeight_section K B (kpInfiniteScalarHeight B t))
  unfold kpInfiniteInducingScalar
  rw [kpInfiniteBlockModulus_scalar, ← Complex.exp_sum, intervalCentreForm_apply]
  simp only [Units.val_one, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
    Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, one_mul]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd, mul_assoc, mul_left_comm]

section Orbits
variable [MeasurableSpace (InfiniteAdelicGL K n)]
  {F H D : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group D]
  {ν : Measure (standardInfiniteCompact K n)} {ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F}
  {π : (Fin B.length → ℝ) → InfiniteAdelicGL K n →* H →L[ℂ] H}
  {τ : (Fin B.length → ℝ) → D →* H →L[ℂ] H} {U : Subgroup D} {J : H →L[ℂ] Lp F 2 ν}

/-- Central action on projected orbits, before applying a return map. -/
theorem HasKPNormalizedBlockOrbits.centre (h : HasKPNormalizedBlockOrbits K B ν ρ π τ U J)
    (t : ℝ) (a : Fin B.length → ℝ) :
    J ∘L π a ((Z) t) ∘L fixedProjection ((τ a).comp U.subtype) =
      Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I) • J := by
  obtain ⟨S, hS, hf⟩ := h.2 a
  apply ContinuousLinearMap.ext_on hS
  intro w hw
  obtain ⟨f, hwf, hg, he⟩ := hf w hw
  let c := Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I)
  change J (π a ((Z) t) (fixedProjection ((τ a).comp U.subtype) w)) = c • J w
  apply Lp.ext
  filter_upwards [hg ((Z) t), Lp.coeFn_smul c (J w), hwf] with k hk hsm hkw
  rw [hk, hsm, Pi.smul_apply, hkw, ← Matrix.GeneralLinearGroup.scalar_commute,
    ← kpInfiniteBlockSection_scalar B K t, he, h.1, kpInfiniteInducingScalar_centre]
  rfl

end Orbits

namespace KPCompactInducingData
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {D : Type*} [Group D] [TopologicalSpace D] [SecondCountableTopology D]
  {B : BlockShape (r+1)} {U : Subgroup D}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (I : KPCompactInducingData K B U F)
  (ν : Measure (standardInfiniteCompact K (r+1))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

local notation "H" => kpCompactBlockSpace K B ν I.ρ
local notation "Zr" => fun t : ℝ => Matrix.GeneralLinearGroup.scalar (Fin (r+1))
  (PositiveRealIdeles.infinite K (PositiveRealTorus.expUnit (t / (Module.finrank ℚ K : ℝ))))

/-- On level-fixed vectors the split centre acts by the weighted sum of shifts. -/
theorem centre (t : ℝ) (a : Fin B.length → ℝ) (w : H)
    (hw : ∀ u : U, (I.rapid ν m).τ a u w = w) :
    (I.rapid ν m).π a ((Zr) t) w =
      Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I) • w := by
  let R := I.rapid ν m
  let τ := (R.τ a).comp U.subtype
  let σ := (I.σ 0).comp U.subtype
  let J := fixedFibreProjection σ ν H
  let L := fixedFibreReturn σ ν H
  let z := (Zr) t
  let c := Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I)
  have hL (v : H) (hv : ∀ u : U, R.τ a u v = v) : L (J v) = v := by
    let : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set D))
    apply fixedFibreReturn_projection σ ν H τ _ _ v hv
    · intro u y
      exact (I.values ν m a u y).trans (Filter.Eventually.of_forall fun k =>
        DFunLike.congr_fun (I.level a u) (y.val k))
    · intro y
      exact I.continuous.comp ((continuous_const.prodMk continuous_subtype_val).prodMk continuous_const)
  have hz (u : U) : R.τ a u (R.π a z w) = R.π a z w := by
    rw [← ContinuousLinearMap.comp_apply, ← R.comm, ContinuousLinearMap.comp_apply, hw]
  have h := DFunLike.congr_fun ((I.orbits ν m).centre B K t a) w
  change J (R.π a z (fixedProjection τ w)) = c • J w at h
  rw [fixedProjection_eq_self τ hw] at h
  have h' := congrArg L h
  rw [map_smul, hL _ hz, hL w hw] at h'
  exact h'

/-- The same character works everywhere on the affine slice through `a`. -/
theorem fixedCentre (t : ℝ) (a : Fin B.length → ℝ) (x : IntervalCentreSpace (fun _ => 1) B.size)
    (w : H) (hw : ∀ u : U, (I.rapid ν m).τ (a + x.val) u w = w) :
    (I.rapid ν m).π (a + x.val) ((Zr) t) w =
      Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I) • w := by
  have hx : intervalCentreForm (fun _ => 1) B.size x.val = 0 := x.property
  rw [I.centre ν m t _ w hw, map_add, hx, add_zero]

/-- A left level invariant test has image of the prescribed central type. -/
theorem test_centre [MeasurableSpace D] [BorelSpace D] [MeasurableMul D]
    (η : Measure D) [η.IsMulLeftInvariant] (f : D → ℂ) (hf : Integrable f η)
    (hu : ∀ u : U, ∀ d, f (u.val * d) = f d) (g : SmoothCompactKernel K (r+1))
    (t : ℝ) (a : Fin B.length → ℝ) (x : IntervalCentreSpace (fun _ => 1) B.size) :
    (I.rapid ν m).π (a + x.val) ((Zr) t) ∘L (I.rapid ν m).test η f hf g (a + x.val) =
      Complex.exp (↑(t * intervalCentreForm (fun _ => 1) B.size a) * Complex.I) •
        (I.rapid ν m).test η f hf g (a + x.val) := by
  ext1 w
  exact I.fixedCentre ν m t a x _ fun u => (I.rapid ν m).test_fixed η f hf g _ _ (hu u) w

end KPCompactInducingData
end Langlands.KazhdanPatterson
