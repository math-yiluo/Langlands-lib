import Langlands.Covering.KazhdanPatterson.KPFiniteScalarTransfer
import Langlands.Covering.KazhdanPatterson.KPArchJointCenter
import Langlands.Covering.KazhdanPatterson.KPMatchedTraceProduct

/-! # Scalar matching for the rational rank-two power -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson
open KPArchRadial Global Global.AdelicSiegelFactors BaseChange GeneralLinear KTheory
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity HarmonicAnalysis IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private map_power map_sign map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0) (he : Even n)
local notation "X" => GeneralLinear 2 K
local notation "Fv" => fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "j" => fun v : FinitePlace K =>
  (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C.hc C.ρ C.hJ C.s C.hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ).symm

/-- Local coordinates of the rational power of a scalar with the reciprocal trace signs. -/
def kpRankTwoScalarCoordinate (a : Kˣ) (w : KTheory.NumberFieldPlace K) :
    (C.datum.localCocycle w).Extension :=
  kpTraceStarCoordinate C (scalar a) w (kpRankTwoTraceSigns he (scalar a) (scalar_trace_ne a) w)

theorem kpRankTwoScalarCoordinate_product (a : Kˣ) :
    ∃ z : C.datum.RestrictedLocalCovers, C.datum.coverMap z = C.rationalLift ((scalar a : X) ^ n) ∧
      ∀ w, z w = kpRankTwoScalarCoordinate C he a w := by
  let x : X := scalar a
  have hf := kpTraceQuadraticSign_finite (-x.det) (Units.mk0 x.val.trace (scalar_trace_ne a))
  apply kpTraceLocalPower_product hζ 0 C.datum C.rationalLift
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor) x (kpRankTwoTraceSigns he x (scalar_trace_ne a))
  · refine hf.subset ?_
    intro v hv h
    exact hv (by rw [kpRankTwoTraceSigns, h, map_one])
  · unfold kpRankTwoTraceSigns
    rw [← MonoidHom.map_finprod _ hf, kpTraceQuadraticSign_product, map_one]

private theorem scalar_symbol (a : Kˣ) (v : FinitePlace K) :
    let b := Units.map (algebraMap K (Fv v)).toMonoidHom a
    letI : CharZero (Fv v) := charZero_of_injective_algebraMap (algebraMap K (Fv v)).injective
    kpTraceQuadraticSign (-(scalar a : X).det) (Units.mk0 (scalar a : X).val.trace (scalar_trace_ne a))
      (.inl v) = kpQuadraticEntrySign (-(b.val ^ 2)) (2 * b.val) := by
  let b := Units.map (algebraMap K (Fv v)).toMonoidHom a
  have : CharZero (Fv v) := charZero_of_injective_algebraMap (algebraMap K (Fv v)).injective
  dsimp only
  rw [kpTraceQuadraticSign_inl, kpQuadraticEntrySign, dite_eq_left
    ⟨neg_ne_zero.mpr (pow_ne_zero 2 b.ne_zero), mul_ne_zero two_ne_zero b.ne_zero⟩]
  congr 1
  · apply congrArg
    apply Units.ext
    simp [scalar, Matrix.GeneralLinearGroup.det_scalar]
  · apply Units.ext
    simp [scalar, Matrix.GeneralLinearGroup.coe_scalar, map_ofNat]

/-- In the finite twisted model these coordinates are exactly the local scalar lifts. -/
theorem kpRankTwoScalarCoordinate_finite (a : Kˣ) (v : FinitePlace K) :
    letI : CharZero (Fv v) := charZero_of_injective_algebraMap (algebraMap K (Fv v)).injective
    (j v) (kpRankTwoScalarCoordinate C he a (.inl v)) =
      kpFiniteScalarLift (σ v) he (Units.map (algebraMap K (Fv v)).toMonoidHom a) := by
  have : CharZero (Fv v) := charZero_of_injective_algebraMap (algebraMap K (Fv v)).injective
  dsimp only
  unfold kpRankTwoScalarCoordinate kpTraceStarCoordinate kpRankTwoTraceSigns
  rw [show kpTraceDeterminantCorrection hζ 0 (scalar a : X) (.inl v) = 1 by
    simp [kpTraceDeterminantCorrection], map_one, one_mul, map_mul, map_inl, map_power,
    map_sign, scalar_symbol, baseChange, Matrix.GeneralLinearGroup.map_scalar]
  rfl

private theorem finite_scale (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) :
    (∏ v : V, (LocalField.residueNormalizedAbsoluteValue (Fv v.val) (n : Fv v.val) : ℂ)) =
      ((n : ℂ) ^ Module.finrank ℚ K)⁻¹ := by
  have hp := prod_norm_diagonal_eq_one K (show (n : K) ≠ 0 by exact_mod_cast NeZero.ne n)
  have hs : Function.mulSupport (fun v => ‖finiteProjection K v (diagonal K (n : K))‖) ⊆ V := by
    intro v hmem
    by_contra hn
    exact hmem ((kpFinitePlace_residueAbs_natCast v n).symm.trans
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v (hv ⟨v, hn⟩)))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hp
  simp only [norm_infiniteProjection_diagonal, NumberField.InfinitePlace.map_natCast,
    ← Finset.prod_attach V, Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq] at hp
  rw [show V.attach = (Finset.univ : Finset V) by ext; simp] at hp
  simp_rw [kpFinitePlace_residueAbs_natCast]
  rw [← Complex.ofReal_prod, eq_inv_of_mul_eq_one_right hp, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The products of scalar test values agree over all infinite places and any finite
set whose complement is tame. The cover values use the coordinates of the rational power. -/
theorem kpRankTwoScalarProduct (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (T : ∀ w : NumberField.InfinitePlace K, MatchingOperator w C he)
    (hc : ∀ w, MatchesCenter (T w))
    (fArch : (∀ w : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr w))) → ℂ)
    (hf : IsJointSphericalTest fArch)
    (D : ∀ v : V, LocalSplitData (projection (σ v.val)))
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (Fv v.val))) :
    letI : ∀ v : V, TopologicalSpace (σ v.val).Extension := fun v => (D v).topology
    ∀ φ : ∀ v : V, SchwartzBruhat (σ v.val).Extension,
      (∀ v : V, ∀ x : GeneralLinear 2 (Fv v.val), JacquetLanglands.IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity (σ v.val) (f v) (φ v) x
          (kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v.val)
            (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.val 0 C.hc C.ρ)
            (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val) 0 x)) →
      ∀ a : Kˣ, jointTransfer T fArch (jointStarScalar C he a) *
          (∏ v : V, φ v ((j v.val) (kpRankTwoScalarCoordinate C he a (.inl v.val)))) =
        fArch (fun w => baseChange K (placeCompletion K (.inr w)) 2 (scalar a)) *
          ∏ v : V, f v (baseChange K (Fv v.val) 2 (scalar a)) := by
  let : ∀ v : V, TopologicalSpace (σ v.val).Extension := fun v => (D v).topology
  intro φ hm a
  have hlocal (v : V) : f v (baseChange K (Fv v.val) 2 (scalar a)) =
      (LocalField.residueNormalizedAbsoluteValue (Fv v.val) (n : Fv v.val) : ℂ) *
        φ v ((j v.val) (kpRankTwoScalarCoordinate C he a (.inl v.val))) := by
    have : CharZero (Fv v.val) := charZero_of_injective_algebraMap (algebraMap K (Fv v.val)).injective
    rw [kpRankTwoScalarCoordinate_finite, baseChange, Matrix.GeneralLinearGroup.map_scalar]
    exact kpFiniteScalarTransfer (kpFinitePlace_natCast_ne_zero v.val)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.val 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val) he (D v) (f v) (φ v) (hm v) _
  rw [jointTransfer_scalar T hc hf, Finset.prod_congr rfl (fun v _ => hlocal v),
    Finset.prod_mul_distrib, finite_scale V hv]
  ring

end Langlands.KazhdanPatterson
