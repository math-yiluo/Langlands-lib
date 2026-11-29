import Langlands.Algebra.CentralSimple.UnitaryMatrixOrder
import Langlands.Algebra.CentralSimple.UnitaryUnramifiedNorm
import Langlands.Shimura.Unitary.RationalTrace

/-! # The signed determinant at good nonsplit places -/

noncomputable section

open scoped TensorProduct WithZero Langlands.Global.AdelicFunctoriality.FiniteExtension
open Module NumberField IsDedekindDomain Matrix Filter
open Langlands.Algebra Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.Shimura Langlands.Shimura.FiniteUnitary

namespace Langlands.CentralSimple.UnitaryNonsplitPlace

universe u

private theorem regularTrace_mem {L : Type*} [Field L] (O : Subring L) {d : ℕ}
    (X : Matrix (Fin d) (Fin d) L) (hX : ∀ r s, X r s ∈ O) :
    regularTrace L _ X ∈ O := by
  classical
  let b := (Basis.singleton Unit L).matrix (Fin d) (Fin d)
  rw [regularTrace_apply, LinearMap.trace_eq_matrix_trace L b, Matrix.trace]
  apply O.sum_mem
  rintro ⟨r, s, k⟩ _
  cases k
  simp only [Matrix.diag, LinearMap.toMatrix_apply, b, Basis.matrix_apply, Basis.singleton_apply,
    LinearMap.mulLeft_apply, matrix_repr_apply, Matrix.mul_single_apply_same, mul_one,
    Basis.singleton_repr]
  exact hX r r

private theorem mul_mem_entries {L : Type*} [Field L] (O : Subring L) {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) L)
    (hX : ∀ r s, X r s ∈ O) (hY : ∀ r s, Y r s ∈ O) (r s : Fin d) :
    (X * Y) r s ∈ O := by
  rw [Matrix.mul_apply]
  exact O.sum_mem fun i _ => O.mul_mem (hX r i) (hY i s)

variable {F E B : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
    (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))

section Order

variable {ι : Type*} [Fintype ι] (b : Basis ι E B)

/-- The element paired with the `i`-th coordinate by the regular trace. -/
private def traceDual (i : ι) : B := (regularTraceDual E B).symm (b.coord i)

omit [Algebra.IsCentral E B] [Fintype ι] in
private theorem traceDual_apply (i : ι) (y : B) :
    regularTrace E B (traceDual b i * y) = b.repr y i := by
  change regularTraceDual E B ((regularTraceDual E B).symm (b.coord i)) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Integrality of the multiplication and involution coefficients and of the regular-trace
dual basis. These are finite families of scalars of `E`. -/
private def IntegralCoefficients (q : HeightOneSpectrum (𝓞 E)) : Prop :=
  (∀ i j k, algebraMap E (q.adicCompletion E) (b.repr (b i * b j) k) ∈ q.adicCompletionIntegers E) ∧
  (∀ i j, algebraMap E (q.adicCompletion E) (b.repr (τ (b i)) j) ∈ q.adicCompletionIntegers E) ∧
  (∀ i j, algebraMap E (q.adicCompletion E) (b.repr (traceDual b i) j) ∈ q.adicCompletionIntegers E)

omit [NumberField F] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E] [IsScalarTower F E B] [Algebra.IsCentral E B] in
private theorem eventually_integralCoefficients :
    ∀ᶠ q : HeightOneSpectrum (𝓞 E) in cofinite, IntegralCoefficients τ b q := by
  have h (x : E) : ∀ᶠ q : HeightOneSpectrum (𝓞 E) in cofinite,
      algebraMap E (q.adicCompletion E) x ∈ q.adicCompletionIntegers E :=
    FiniteAdeleRing.cofinite_mem_adicCompletionIntegers (algebraMap E (FiniteAdeleRing (𝓞 E) E) x)
  refine (eventually_all.2 (fun i => eventually_all.2 (fun j =>
    eventually_all.2 (fun k => h (b.repr (b i * b j) k))))).and ?_
  exact (eventually_all.2 (fun i => eventually_all.2 (fun j => h (b.repr (τ (b i)) j)))).and
    (eventually_all.2 (fun i => eventually_all.2 (fun j => h (b.repr (traceDual b i) j))))

variable (w : Langlands.Global.FinitePlace F)
    (h : ¬ IsSquare (algebraMap F (w.adicCompletion F) (UnitaryLocalQuadratic.skewSq F E)))
    (q : FinitePlacesAbove E w) (d : ℕ)

local notation "K" => w.adicCompletion F
local notation "L" => HeightOneSpectrum.adicCompletion E (Subtype.val q)
local notation "M" => Matrix (Fin d) (Fin d) L
local notation "O" => HeightOneSpectrum.adicCompletionIntegers E (Subtype.val q)
local notation "c" => completedConj w h q
local notation "θ" => matrixTranspose (completedConj w h q) d
local notation "t" => completedInvolution w h q τ

omit [NumberField F] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Algebra F B] [IsScalarTower F E B] [Algebra.IsCentral E B] [Fintype ι] in
private theorem traceDual_baseChange (i : ι) (y : L ⊗[E] B) :
    regularTrace L _ ((1 ⊗ₜ[E] traceDual b i) * y) = (b.baseChange L).repr y i := by
  classical
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Basis.baseChange_repr_tmul]
    have ha : (a ⊗ₜ[E] (traceDual b i * y)) = a • ((1 : L) ⊗ₜ[E] (traceDual b i * y)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, regularTrace_one_tmul, traceDual_apply]
    rw [Algebra.smul_def (R := E), smul_eq_mul, mul_comm]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, Finsupp.add_apply]

include hτ in
set_option maxHeartbeats 800000 in
/-- The adjoint for the changed coordinates preserves the integral matrix order. -/
private theorem exists_integral_chart
    (hb : IntegralCoefficients τ b q.1)
    (φ : L ⊗[E] B ≃ₐ[L] M) (H : Mˣ) (hH : θ (H : M) = H)
    (hφ : ∀ x, φ (t x) = (θ).adjoint H hH (φ x)) :
    ∃ P : Mˣ, ∀ X : M, (∀ r s, X r s ∈ O) →
      ∀ r s, (matrixBasisChange (R := L) P
        ((θ).adjoint H hH ((matrixBasisChange (R := L) P).symm X))) r s ∈ O := by
  classical
  have : IsFractionRing O L := (HeightOneSpectrum.adicCompletionIntegers.integers E q.1).isFractionRing
  have hsum (y : B) :
      (1 ⊗ₜ[E] y : L ⊗[E] B) =
        ∑ i, algebraMap E L (b.repr y i) • ((1 : L) ⊗ₜ[E] b i) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one]
  let A (i : ι) := φ (1 ⊗ₜ[E] b i)
  obtain ⟨P, hP⟩ := UnitaryMatrixOrder.exists_integral_basisChange O A (fun i j => by
    refine ⟨fun k => ⟨_, hb.1 i j k⟩, ?_⟩
    change φ (1 ⊗ₜ[E] b i) * φ (1 ⊗ₜ[E] b j) =
      ∑ k, algebraMap E L (b.repr (b i * b j) k) • φ (1 ⊗ₜ[E] b k)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsum, map_sum]
    simp only [map_smul])
  let ψ := φ.trans (matrixBasisChange (R := L) P)
  have hψ (i : ι) (r s : Fin d) : ψ (1 ⊗ₜ[E] b i) r s ∈ O := hP i r s
  have hψsum (y : B) (hy : ∀ i, algebraMap E L (b.repr y i) ∈ O) (r s : Fin d) :
      ψ (1 ⊗ₜ[E] y) r s ∈ O := by
    rw [hsum y, map_sum, Matrix.sum_apply]
    exact (O).toSubring.sum_mem fun i _ => by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul]
      exact (O).toSubring.mul_mem (hy i) (hψ i r s)
  refine ⟨P, fun X hX r s => ?_⟩
  let x : L ⊗[E] B := ψ.symm X
  have hx : ψ x = X := ψ.apply_symm_apply X
  have hxcoord (i : ι) : (b.baseChange L).repr x i ∈ O := by
    rw [← traceDual_baseChange b w q i x]
    have htr := trace_mulLeft_algEquiv ψ (((1 : L) ⊗ₜ[E] traceDual b i) * x)
    rw [map_mul, hx] at htr
    rw [regularTrace_apply, ← htr]
    exact regularTrace_mem (O).toSubring _ (mul_mem_entries (O).toSubring _ _
      (hψsum (traceDual b i) (hb.2.2 i)) hX)
  have hσψ (i : ι) (r s : Fin d) : ψ (t (1 ⊗ₜ[E] b i)) r s ∈ O := by
    rw [completedInvolution_one_tmul w h q τ hτ]
    exact hψsum (τ (b i)) (hb.2.1 i) r s
  have hψt : ψ (t x) r s ∈ O := by
    have hdecomp : x = ∑ i, (b.baseChange L).repr x i • ((1 : L) ⊗ₜ[E] b i) := by
      simpa only [Basis.baseChange_apply] using ((b.baseChange L).sum_repr x).symm
    conv in t x => rw [hdecomp]
    rw [show t (∑ i, (b.baseChange L).repr x i • ((1 : L) ⊗ₜ[E] b i)) =
        ∑ i, t ((b.baseChange L).repr x i • ((1 : L) ⊗ₜ[E] b i)) by
      simp only [completedInvolution, map_sum]]
    rw [map_sum, Matrix.sum_apply]
    exact (O).toSubring.sum_mem fun i _ => by
      rw [completedInvolution_smul w h q τ hτ, map_smul, Matrix.smul_apply, smul_eq_mul]
      apply (O).toSubring.mul_mem _ (hσψ i r s)
      change (Valued.v _ : ℤᵐ⁰) ≤ 1
      rw [valuation_completedConj w h q]
      exact hxcoord i
  change ψ (t x) r s ∈ O at hψt
  simpa only [ψ, AlgEquiv.trans_apply, hφ, x, AlgEquiv.symm_trans_apply,
    AlgEquiv.apply_symm_apply] using hψt

private theorem det_star (X : M) : (θ X).det = c X.det := by
  let s := completedConjEquiv w h q
  have hX : θ X = X.transpose.map s := by
    ext r k
    rfl
  rw [hX]
  change (s.toRingHom.mapMatrix X.transpose).det = s X.det
  rw [← s.toRingHom.map_det, Matrix.det_transpose]
  rfl

include hτ in
private theorem chartNormCondition_of_integralCoefficients (hdpos : 0 < d) (hd : Even d)
    (he : q.1.asIdeal.ramificationIdx (𝓞 F) = 1) (hb : IntegralCoefficients τ b q.1) :
    ChartNormCondition w h q τ d := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hdpos⟩⟩
  intro φ H hH hφ
  obtain ⟨P, hP⟩ := exists_integral_chart τ hτ b w h q d hb φ H hH hφ
  let H' : Mˣ := (θ).units P * H * P
  have hH'val : (H' : M) = θ (P : M) * (H : M) * (P : M) := rfl
  have hH' : θ (H' : M) = H' := by
    rw [hH'val, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, hH,
      AlgebraInvolution.apply_apply, mul_assoc]
  have hP' (X : M) (hX : ∀ r s, X r s ∈ O) (r s : Fin d) :
      ((θ).adjoint H' hH' X) r s ∈ O := by
    have hentry := hP X hX r s
    change (matrixBasisChange (R := K) P
      ((θ).adjoint H hH ((matrixBasisChange (R := K) P).symm X))) r s ∈ O at hentry
    rw [matrixBasisChange_adjoint θ H H' P hH hH' hH'val.symm,
      AlgEquiv.apply_symm_apply] at hentry
    exact hentry
  have hsingle (i j : Fin d) : θ (Matrix.single j i (1 : L)) = Matrix.single i j 1 := by
    apply Matrix.ext
    intro r k
    rw [matrixTranspose_apply]
    simp only [Matrix.single_apply]
    have hswap : (j = k ∧ i = r) = (i = r ∧ j = k) := propext and_comm
    simp only [hswap]
    split_ifs
    · exact (completedConj w h q).apply_one
    · exact (completedConj w h q).apply_zero
  obtain ⟨a, ha, hval⟩ := UnitaryMatrixOrder.exists_det_valuation_eq_pow
    (Valued.v : Valuation L ℤᵐ⁰) H' (fun i j r s => by
      have h := hP' (Matrix.single j i 1) (fun r s => by
        rw [Matrix.single_apply]
        split_ifs
        · exact (O).one_mem
        · exact (O).zero_mem) r s
      rw [AlgebraInvolution.adjoint_apply, hsingle] at h
      exact h)
  let z : L := (-1) ^ (d / 2) * (H' : M).det
  have hz : c z = z := by
    change completedConjEquiv w h q z = z
    dsimp only [z]
    rw [map_mul, map_pow, map_neg, map_one, completedConjEquiv_apply, ← det_star w h q d, hH']
  have hvz : (Valued.v z : ℤᵐ⁰) = Valued.v a ^ d := by
    dsimp only [z]
    rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, hval]
  obtain ⟨y, hy⟩ := exists_conj_mul_eq_of_valuation_pow w h q he hd z a ha hz hvz
  let p : L := (P : M).det
  have hp : p ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.1 P.isUnit).ne_zero
  have hcp : c p ≠ 0 := by
    change completedConjEquiv w h q p ≠ 0
    exact (map_ne_zero (completedConjEquiv w h q)).2 hp
  refine ⟨y / p, ?_⟩
  change completedConjEquiv w h q (y / p) * (y / p) = _
  rw [map_div₀, completedConjEquiv_apply, completedConjEquiv_apply, div_mul_div_comm, hy]
  have hz' : z = ((-1) ^ (d / 2) * (H : M).det) * (c p * p) := by
    dsimp only [z]
    rw [hH'val, Matrix.det_mul, Matrix.det_mul, det_star w h q d]
    change (-1) ^ (d / 2) * (c p * (H : M).det * p) = _
    ac_rfl
  rw [hz', mul_div_cancel_right₀ _ (mul_ne_zero hcp hp)]

end Order

include hτ in
/-- For almost all finite places of the base field, every nonsplit chart of positive even degree
has signed Gram determinant a norm. The exceptional set depends only on the ambient algebra
and its involution. -/
theorem eventually_chartNormCondition :
    ∀ᶠ w : Langlands.Global.FinitePlace F in cofinite,
      ∀ (h : ¬ IsSquare (algebraMap F (w.adicCompletion F) (UnitaryLocalQuadratic.skewSq F E)))
        (q : FinitePlacesAbove E w) (d : ℕ), 0 < d → Even d → ChartNormCondition w h q τ d := by
  classical
  let b := finBasis E B
  have hbad : {q : HeightOneSpectrum (𝓞 E) | ¬ IntegralCoefficients τ b q}.Finite :=
    eventually_cofinite.1 (eventually_integralCoefficients τ b)
  have hgood : ∀ᶠ w : Langlands.Global.FinitePlace F in cofinite,
      ∀ q : FinitePlacesAbove E w, IntegralCoefficients τ b q.1 := by
    refine eventually_cofinite.2 ((hbad.image fun q => q.under (𝓞 F)).subset ?_)
    intro w hw
    simp only [Set.mem_ofPred_eq, not_forall] at hw
    obtain ⟨q, hq⟩ := hw
    refine ⟨q.1, hq, HeightOneSpectrum.ext ?_⟩
    exact (inferInstance : q.1.asIdeal.LiesOver w.asIdeal).over.symm
  filter_upwards [hgood, eventually_ramificationIdx_eq_one F E] with w hw he
  intro h q d hdpos hd
  exact chartNormCondition_of_integralCoefficients τ hτ b w h q d hdpos hd
    (he q.1 inferInstance) (hw q)

end Langlands.CentralSimple.UnitaryNonsplitPlace
