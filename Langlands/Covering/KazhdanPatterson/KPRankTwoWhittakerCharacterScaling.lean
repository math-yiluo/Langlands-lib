import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerPeriodicity
import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerCoefficient

/-! # Scaling the additive character of the rank-two Whittaker coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic

universe u v

variable {K : Type u} [Field K] [NumberField K]

/-- Multiplication by an element `a` of `K` on the adele quotient `𝔸_K / K`. -/
def adeleQuotientMulLeft (a : K) : AdeleQuotient K →+ AdeleQuotient K :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft (diagonal K a)) (by
    rintro x ⟨c, rfl⟩
    exact ⟨a * c, by simp⟩)

theorem adeleQuotientMulLeft_mk (a : K) (x : Adeles K) :
    adeleQuotientMulLeft a (adeleQuotientMap K x) = adeleQuotientMap K (diagonal K a * x) :=
  rfl

theorem continuous_adeleQuotientMulLeft (a : K) : Continuous (adeleQuotientMulLeft a) := by
  apply (QuotientAddGroup.isQuotientMap_mk (principalAdeles K)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)

theorem adeleQuotientMulLeft_mul (a b : K) (x : AdeleQuotient K) :
    adeleQuotientMulLeft a (adeleQuotientMulLeft b x) = adeleQuotientMulLeft (a * b) x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change adeleQuotientMap K (diagonal K a * (diagonal K b * x)) =
      adeleQuotientMap K (diagonal K (a * b) * x)
    rw [(diagonal K).map_mul, mul_assoc]

theorem adeleQuotientMulLeft_one (x : AdeleQuotient K) : adeleQuotientMulLeft (1 : K) x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change adeleQuotientMap K (diagonal K 1 * x) = adeleQuotientMap K x
    rw [(diagonal K).map_one, one_mul]

/-- For `a ≠ 0`, entrywise multiplication by `a` preserves the Haar probability measure on the
matrices over `𝔸_K / K`. -/
theorem map_matrixQuotientHaar_mulLeft [CompactSpace (AdeleQuotient K)] {a : K} (ha : a ≠ 0)
    (m k : ℕ) :
    letI : MeasurableSpace (Matrix (Fin m) (Fin k) (AdeleQuotient K)) := borel _
    (matrixQuotientHaar K m k).map ((adeleQuotientMulLeft a).mapMatrix) =
      matrixQuotientHaar K m k := by
  let : MeasurableSpace (Matrix (Fin m) (Fin k) (AdeleQuotient K)) := borel _
  have : BorelSpace (Matrix (Fin m) (Fin k) (AdeleQuotient K)) := ⟨rfl⟩
  have := matrixQuotientHaar_isAddHaarMeasure K m k
  set f := (adeleQuotientMulLeft a).mapMatrix (m := Fin m) (n := Fin k)
  have hf : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_adeleQuotientMulLeft a).comp
      ((continuous_apply j).comp (continuous_apply i))
  have hsurj : Function.Surjective f := by
    intro X
    refine ⟨X.map (adeleQuotientMulLeft a⁻¹), ?_⟩
    ext i j
    change adeleQuotientMulLeft a (adeleQuotientMulLeft a⁻¹ (X i j)) = X i j
    rw [adeleQuotientMulLeft_mul, mul_inv_cancel₀ ha, adeleQuotientMulLeft_one]
  have : ((matrixQuotientHaar K m k).map f).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ f hf hsurj
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Entrywise multiplication by `a ≠ 0` on the matrices over `𝔸_K / K`, as a homeomorphism. -/
def matrixQuotientMulLeftHomeomorph {a : K} (ha : a ≠ 0) (m k : ℕ) :
    Matrix (Fin m) (Fin k) (AdeleQuotient K) ≃ₜ Matrix (Fin m) (Fin k) (AdeleQuotient K) where
  toFun := (adeleQuotientMulLeft a).mapMatrix
  invFun := (adeleQuotientMulLeft a⁻¹).mapMatrix
  left_inv X := by
    ext i j
    change adeleQuotientMulLeft a⁻¹ (adeleQuotientMulLeft a (X i j)) = X i j
    rw [adeleQuotientMulLeft_mul, inv_mul_cancel₀ ha, adeleQuotientMulLeft_one]
  right_inv X := by
    ext i j
    change adeleQuotientMulLeft a (adeleQuotientMulLeft a⁻¹ (X i j)) = X i j
    rw [adeleQuotientMulLeft_mul, mul_inv_cancel₀ ha, adeleQuotientMulLeft_one]
  continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
    (continuous_adeleQuotientMulLeft a).comp ((continuous_apply j).comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
    (continuous_adeleQuotientMulLeft a⁻¹).comp ((continuous_apply j).comp (continuous_apply i))

/-- In rank two the Whittaker coefficient along a lift family is the twisted block average over
the lifted upper unipotent radical of shape `(1, 1)`. -/
theorem borelWhittakerCoefficient_rankTwo_eq_blockWhittakerAverage
    [CompactSpace (AdeleQuotient K)] {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
    {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s)
    (ψ : AddChar (Adeles K) Circle) (φ : E → ℂ) (e : E) :
    borelWhittakerCoefficient U ψ φ e =
      blockWhittakerAverage (U.lift (show 1 + 1 = 2 from rfl)) ψ φ e := by
  unfold borelWhittakerCoefficient
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil]
  have h0 : blockWhittakerAverage (U.lift (Nat.sub_add_cancel (Fin.isLt (0 : Fin 2)).le)) ψ φ =
      φ := funext fun x => CompatibleBorelLift.blockWhittakerAverage_zero _ ψ φ x
  exact congrArg (fun F => blockWhittakerAverage _ ψ F e) h0

/-- **Scaling the additive character of a local Jacquet integral.** Let `m` conjugate the
unipotent lift `u` by `a`, `m u(x) m⁻¹ = u(a x)`, let `f₀` transform under left translation by
`w₀ m⁻¹ w₀⁻¹` by the factor `c`, and let multiplication by `a` scale the measure `μ` by `cμ`.
Then the Jacquet integral of `f₀` for the character `x ↦ ψ(a x)` at the translate `m⁻¹ h` is
`c · cμ` times the Jacquet integral for `ψ` at `h`. -/
theorem kpRankTwoWhittakerLocalJacquetIntegral_scale {F : Type*} [Field F] [MeasurableSpace F]
    [MeasurableMul F] {E : Type*} [Group E] (u : Multiplicative F →* E)
    (ψ : AddChar F Circle) (μ : Measure F) (f₀ : E → ℂ) (w₀ m h : E) {a : F} (ha : a ≠ 0)
    (hconj : ∀ x : F, m * u (Multiplicative.ofAdd x) * m⁻¹ = u (Multiplicative.ofAdd (a * x)))
    (c : ℂ) (hf : ∀ g, f₀ (w₀ * m⁻¹ * w₀⁻¹ * g) = c * f₀ g)
    (cμ : ENNReal) (hμ : μ.map (a * ·) = cμ • μ) :
    kpRankTwoWhittakerLocalJacquetIntegral u (ψ.compAddMonoidHom (AddMonoidHom.mulLeft a)) μ f₀
        1 w₀ (m⁻¹ * h) =
      c * cμ.toReal * kpRankTwoWhittakerLocalJacquetIntegral u ψ μ f₀ 1 w₀ h := by
  set G : F → ℂ := fun y => ((ψ (-y) : Circle) : ℂ) * f₀ (1 * w₀ * u (Multiplicative.ofAdd y) * h)
    with hG
  have hpt : ∀ x : F,
      (((ψ.compAddMonoidHom (AddMonoidHom.mulLeft a)) (-x) : Circle) : ℂ) *
          f₀ (1 * w₀ * u (Multiplicative.ofAdd x) * (m⁻¹ * h)) = c * G (a * x) := by
    intro x
    have hu : u (Multiplicative.ofAdd x) * m⁻¹ = m⁻¹ * u (Multiplicative.ofAdd (a * x)) := by
      rw [← hconj x]
      group
    have h1 : 1 * w₀ * u (Multiplicative.ofAdd x) * (m⁻¹ * h) =
        w₀ * m⁻¹ * w₀⁻¹ * (1 * w₀ * u (Multiplicative.ofAdd (a * x)) * h) := by
      rw [← mul_assoc, mul_assoc (1 * w₀), hu]
      group
    rw [h1, hf, hG]
    simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mulLeft, mul_neg]
    ring
  have hint : ∫ x, G (a * x) ∂μ = (cμ.toReal : ℂ) * ∫ y, G y ∂μ := by
    have hmap := integral_map_equiv (μ := μ) (MeasurableEquiv.mulLeft₀ a ha) G
    rw [MeasurableEquiv.coe_mulLeft₀] at hmap
    rw [← hmap, hμ, integral_smul_measure, Complex.real_smul]
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  simp_rw [hpt]
  rw [integral_const_mul, hint, mul_assoc]

/-- In rank two the Whittaker coefficient does not depend on the lift family: over a projection
`p` with central kernel killed by a positive integer, two lift families over `p` and `s` have the
same lift of the upper unipotent radical. -/
theorem borelWhittakerCoefficient_rankTwo_congr_liftFamily
    [CompactSpace (AdeleQuotient K)] {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
    {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E} (U U' : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) (ψ : AddChar (Adeles K) Circle) (φ : E → ℂ) :
    borelWhittakerCoefficient U ψ φ = borelWhittakerCoefficient U' ψ φ := by
  funext e
  rw [borelWhittakerCoefficient_rankTwo_eq_blockWhittakerAverage,
    borelWhittakerCoefficient_rankTwo_eq_blockWhittakerAverage,
    IsUnipotentLift.unique hcent hn hker (U.isUnipotentLift _) (U'.isUnipotentLift _)]

/-- **Scaling the additive character of the rank-two Whittaker coefficient.** Let `p : E →* GL₂(𝔸_K)`
have central kernel killed by a positive integer, let `U` be a lift family over `p` and the lift
`s` of the rational points, let `φ` be left invariant under `s`, and let `ψ` be trivial on `K`.
For `a ∈ Kˣ`, the Whittaker coefficient of `φ` for the character `x ↦ ψ(a x)` at `e` is the
Whittaker coefficient for `ψ` at `s(diag(a, 1)) e`. -/
theorem borelWhittakerCoefficient_rankTwo_scale [CompactSpace (AdeleQuotient K)]
    {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
    {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) {φ : E → ℂ} (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1) (a : Kˣ) (e : E) :
    borelWhittakerCoefficient U (ψ.compAddMonoidHom (AddMonoidHom.mulLeft (diagonal K a))) φ e =
      borelWhittakerCoefficient U ψ φ
        (s (GroupScheme.GeneralLinear.diagonalMatrixUnits K ![a, 1]) * e) := by
  let : MeasurableSpace (Matrix (Fin 1) (Fin 1) (AdeleQuotient K)) := borel _
  have : BorelSpace (Matrix (Fin 1) (Fin 1) (AdeleQuotient K)) := ⟨rfl⟩
  set t := GroupScheme.GeneralLinear.diagonalMatrixUnits K ![a, 1] with ht
  set u := U.lift (show 1 + 1 = 2 from rfl) with hu
  have ha : (a : K) ≠ 0 := a.ne_zero
  set f := matrixQuotientMulLeftHomeomorph ha 1 1 with hf
  -- the projection of `s t⁻¹`
  have hpt : p (s t⁻¹) = AdelicGL.rational K 2 t⁻¹ := by
    rw [← MonoidHom.comp_apply, U.comp_rational]
  have htinv : ((t⁻¹ : RationalGL K 2) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal ![(a⁻¹ : K), 1] := by
    rw [ht, ← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    congr 1
    ext i
    fin_cases i <;> simp
  have htt : ((t⁻¹⁻¹ : RationalGL K 2) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.diagonal ![(a : K), 1] := by
    rw [inv_inv, ht, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    congr 1
    ext i
    fin_cases i <;> simp
  have h01 : (p (s t⁻¹) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 := by
    rw [hpt, AdelicGL.rational_apply, htinv]; simp
  have h10 : (p (s t⁻¹) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 := by
    rw [hpt, AdelicGL.rational_apply, htinv]; simp
  have h00 : (p (s t⁻¹) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0 = diagonal K (a⁻¹ : K) := by
    rw [hpt, AdelicGL.rational_apply, htinv]; simp
  have h11 : (((p (s t⁻¹))⁻¹ : AdelicGL K 2) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1 = 1 := by
    rw [hpt, ← map_inv, AdelicGL.rational_apply, htt]; simp
  -- conjugating the unipotent lift by `s t`
  have hconj : ∀ L : Matrix (Fin 1) (Fin 1) (Adeles K),
      u (Multiplicative.ofAdd L) * s t =
        s t * u (Multiplicative.ofAdd (L.map fun y => diagonal K (a⁻¹ : K) * y)) := by
    intro L
    have hc := conj_unipotentLift_of_diagonal U hcent hn hker (s t⁻¹) h01 h10 L
    rw [h00, h11] at hc
    simp only [mul_one] at hc
    rw [← hu] at hc
    rw [← hc, map_inv]
    group
  -- the integrand after the change of variables
  have key : ∀ Y : Matrix (Fin 1) (Fin 1) (AdeleQuotient K),
      ((ψ (-blockSimpleRootEntry (matrixLift (f Y))) : Circle) : ℂ) *
          constantTermIntegrand u φ (s t * e) (f Y) =
        (((ψ.compAddMonoidHom (AddMonoidHom.mulLeft (diagonal K a)))
            (-blockSimpleRootEntry (matrixLift Y)) : Circle) : ℂ) *
          constantTermIntegrand u φ e Y := by
    intro Y
    set L := matrixLift (f Y) with hL
    have hLY : matrixQuotientMap (L.map fun y => diagonal K (a⁻¹ : K) * y) = Y := by
      ext i j
      change adeleQuotientMap K (diagonal K (a⁻¹ : K) * L i j) = Y i j
      rw [← adeleQuotientMulLeft_mk]
      have hfY : adeleQuotientMap K (L i j) = f Y i j :=
        congrFun (congrFun (matrixQuotientMap_matrixLift (f Y)) i) j
      rw [hfY]
      change adeleQuotientMulLeft (a⁻¹ : K) (adeleQuotientMulLeft (a : K) (Y i j)) = Y i j
      rw [adeleQuotientMulLeft_mul, inv_mul_cancel₀ ha, adeleQuotientMulLeft_one]
    have hint : constantTermIntegrand u φ (s t * e) (f Y) = constantTermIntegrand u φ e Y := by
      have hmk := constantTermIntegrand_mk (U.lift_rational (show 1 + 1 = 2 from rfl)) hφ e
        (L.map fun y => diagonal K (a⁻¹ : K) * y)
      rw [hLY] at hmk
      rw [hmk]
      unfold constantTermIntegrand
      rw [← hL, ← mul_assoc, hconj, mul_assoc, hφ]
    have hentry : ∃ c : K, L 0 0 = diagonal K c + diagonal K (a : K) * matrixLift Y 0 0 := by
      have h1 : adeleQuotientMap K (L 0 0) =
          adeleQuotientMap K (diagonal K (a : K) * matrixLift Y 0 0) := by
        have hfY : adeleQuotientMap K (L 0 0) = f Y 0 0 :=
          congrFun (congrFun (matrixQuotientMap_matrixLift (f Y)) 0) 0
        rw [hfY, ← adeleQuotientMulLeft_mk]
        have hY : adeleQuotientMap K (matrixLift Y 0 0) = Y 0 0 :=
          congrFun (congrFun (matrixQuotientMap_matrixLift Y) 0) 0
        rw [hY]
        rfl
      have hmem : -(diagonal K (a : K) * matrixLift Y 0 0) + L 0 0 ∈ principalAdeles K :=
        QuotientAddGroup.eq.mp h1.symm
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      have hc' : diagonal K c = -(diagonal K (a : K) * matrixLift Y 0 0) + L 0 0 := hc
      rw [hc']
      abel
    obtain ⟨c, hc⟩ := hentry
    have hbs : ∀ M : Matrix (Fin 1) (Fin 1) (Adeles K), blockSimpleRootEntry M = M 0 0 := by
      intro M
      unfold blockSimpleRootEntry
      simp
    rw [hint, hbs, hbs, hc, neg_add, AddChar.map_add_eq_mul, ← map_neg, hψK, one_mul, ← mul_neg]
    rfl
  rw [borelWhittakerCoefficient_rankTwo_eq_blockWhittakerAverage,
    borelWhittakerCoefficient_rankTwo_eq_blockWhittakerAverage]
  unfold blockWhittakerAverage
  have hmapf : (matrixQuotientHaar K 1 1).map f = matrixQuotientHaar K 1 1 :=
    map_matrixQuotientHaar_mulLeft (K := K) ha 1 1
  conv_rhs => rw [← hmapf, f.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  exact (key Y).symm

end Langlands.KazhdanPatterson
