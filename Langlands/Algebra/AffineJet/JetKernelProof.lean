import Langlands.Algebra.AffineJet.PolynomialLifting
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Kernels of matrices over power series acting on jets -/

noncomputable section

namespace Langlands.AffineJet

open PowerSeries

universe u w

namespace JetKernel

variable {k : Type u} {J : Type w}

/-- A square matrix whose determinant has order `d` has a two-sided quasi-inverse up to
`X ^ d`: the adjugate divided by the unit part of the determinant. -/
theorem exists_mul_eq_X_pow [Field k] [Fintype J] [DecidableEq J]
    {A : Matrix J J (PowerSeries k)} {d : ℕ} (hA : A.det.order = d) :
    ∃ B : Matrix J J (PowerSeries k), A * B = (X ^ d : PowerSeries k) • 1 ∧
      B * A = (X ^ d : PowerSeries k) • 1 := by
  obtain ⟨hne, hlt⟩ := order_eq_nat.mp hA
  obtain ⟨u, hu⟩ : (X : PowerSeries k) ^ d ∣ A.det := X_pow_dvd_iff.mpr hlt
  have hu0 : constantCoeff u ≠ 0 := by
    rw [hu, coeff_X_pow_mul'] at hne
    simpa using hne
  refine ⟨u⁻¹ • A.adjugate, ?_⟩
  have e : u⁻¹ * A.det = X ^ d := by
    rw [hu, mul_comm, mul_assoc, PowerSeries.mul_inv_cancel u hu0, mul_one]
  exact ⟨by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, e],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, e]⟩

/-- Solving `A h = v` with `h` divisible by `X ^ K` when `v` is divisible by `X ^ (d + K)`. -/
theorem exists_mulVec_eq [CommRing k] [Fintype J] [DecidableEq J]
    {A B : Matrix J J (PowerSeries k)} {d : ℕ}
    (hAB : A * B = (X ^ d : PowerSeries k) • 1) (K : ℕ) (v : J → PowerSeries k)
    (hv : ∀ j, (X : PowerSeries k) ^ (d + K) ∣ v j) :
    ∃ h : J → PowerSeries k, (∀ j, (X : PowerSeries k) ^ K ∣ h j) ∧ A.mulVec h = v := by
  choose w hw using hv
  refine ⟨(X : PowerSeries k) ^ K • B.mulVec w, fun j => ⟨B.mulVec w j, rfl⟩, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, hw j, pow_add]
  ring

/-- The first `m` coefficients of a power series, as a `k`-linear map. -/
def coeffsBelow [CommRing k] (m : ℕ) : PowerSeries k →ₗ[k] (Fin m → k) :=
  LinearMap.pi fun i => PowerSeries.coeff i.val

theorem coeffsBelow_surjective [CommRing k] (m : ℕ) :
    Function.Surjective (coeffsBelow (k := k) m) := by
  intro v
  refine ⟨PowerSeries.mk fun i => if h : i < m then v ⟨i, h⟩ else 0, ?_⟩
  funext i
  simp [coeffsBelow, i.isLt]

theorem ker_coeffsBelow [CommRing k] (m : ℕ) :
    LinearMap.ker (coeffsBelow (k := k) m) =
      (Ideal.span {(X : PowerSeries k) ^ m}).restrictScalars k := by
  ext φ
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i.val i.isLt

/-- Truncation as a `k`-linear map. -/
def truncateLin [CommRing k] (N : ℕ) : (J → PowerSeries k) →ₗ[k] (J × Fin N → k) where
  toFun := truncate N
  map_add' x y := by
    funext ji
    simp [truncate]
  map_smul' c x := by
    funext ji
    simp [truncate]

theorem truncate_add [CommRing k] (N : ℕ) (x y : J → PowerSeries k) :
    truncate N (x + y) = truncate N x + truncate N y :=
  map_add (truncateLin N) x y

theorem truncate_sub [CommRing k] (N : ℕ) (x y : J → PowerSeries k) :
    truncate N (x - y) = truncate N x - truncate N y :=
  map_sub (truncateLin N) x y

theorem truncate_lift [CommRing k] {N : ℕ} (z : J × Fin N → k) : truncate N (lift z) = z := by
  funext ⟨j, r⟩
  simp [truncate, lift, PowerSeries.coeff_mk, r.isLt]

theorem truncate_eq_zero_iff [CommRing k] {N : ℕ} {x : J → PowerSeries k} :
    truncate N x = 0 ↔ ∀ j, (X : PowerSeries k) ^ N ∣ x j := by
  have h (j : J) : coeffsBelow N (x j) = 0 ↔ (X : PowerSeries k) ^ N ∣ x j := by
    rw [← LinearMap.mem_ker, ker_coeffsBelow, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton]
  simp only [← h]
  exact ⟨fun hx j => funext fun i => congrFun hx (j, i),
    fun hx => funext fun ji => congrFun (hx ji.1) ji.2⟩

/-- Congruence of arcs, with the arcs and truncation level inferred from the equality. -/
theorem truncate_eq_iff [CommRing k] {N : ℕ} {x y : J → PowerSeries k} :
    truncate N x = truncate N y ↔ ∀ j, (X : PowerSeries k) ^ N ∣ x j - y j := by
  rw [← sub_eq_zero, ← truncate_sub, truncate_eq_zero_iff]
  rfl

theorem truncate_mono [CommRing k] {M N : ℕ} (h : M ≤ N) {x y : J → PowerSeries k}
    (hxy : truncate N x = truncate N y) : truncate M x = truncate M y := by
  exact congrArg (project h) hxy

theorem mem_of_admissible [CommRing k] {M : ℕ} {Z : Set (J → PowerSeries k)}
    (hZ : Admissible M Z) {x z : J → PowerSeries k} (hz : z ∈ Z)
    (h : truncate M x = truncate M z) : x ∈ Z := by
  have h' : x ∈ truncate M ⁻¹' (truncate M '' Z) := ⟨z, hz, h.symm⟩
  rwa [← hZ] at h'

theorem mulVec_dvd [CommRing k] [Fintype J] {I : Type*} (A : Matrix I J (PowerSeries k))
    {N : ℕ} {h : J → PowerSeries k} (hh : ∀ j, (X : PowerSeries k) ^ N ∣ h j) (i : I) :
    (X : PowerSeries k) ^ N ∣ A.mulVec h i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hh j) _

theorem jetLinearMap_apply [CommRing k] [Fintype J] {I : Type*} (N : ℕ)
    (A : Matrix I J (PowerSeries k)) (z : J × Fin N → k) :
    jetLinearMap N A z = truncate N (A.mulVec (lift z)) := rfl

/-- Reduction modulo `X ^ N` commutes with multiplication by a matrix of series. -/
theorem jetLinearMap_truncate [CommRing k] [Fintype J] {I : Type*} (N : ℕ)
    (A : Matrix I J (PowerSeries k)) (h : J → PowerSeries k) :
    jetLinearMap N A (truncate N h) = truncate N (A.mulVec h) := by
  rw [jetLinearMap_apply, truncate_eq_iff]
  intro i
  have hd := truncate_eq_iff.mp (truncate_lift (truncate N h))
  have := mulVec_dvd A (h := lift (truncate N h) - h) (fun j => hd j) i
  simpa [Matrix.mulVec_sub] using this

/-- Membership in the kernel of the jet map, tested on any arc representing the jet. -/
theorem mem_ker_jetLinearMap_iff [CommRing k] [Fintype J] {I : Type*} {N : ℕ}
    (A : Matrix I J (PowerSeries k)) (h : J → PowerSeries k) :
    truncate N h ∈ LinearMap.ker (jetLinearMap N A) ↔
      ∀ i, (X : PowerSeries k) ^ N ∣ A.mulVec h i := by
  rw [LinearMap.mem_ker, jetLinearMap_truncate, truncate_eq_zero_iff]

/-- `k⟦X⟧ ⧸ (a)` has dimension the order of `a`. -/
theorem finrank_quotient_span_singleton [Field k] {a : PowerSeries k} (ha : a ≠ 0) :
    Module.Finite k (PowerSeries k ⧸ Ideal.span {a}) ∧
      Module.finrank k (PowerSeries k ⧸ Ideal.span {a}) = a.order.toNat := by
  set m := a.order.toNat
  have hu : IsUnit (divXPowOrder a) := by
    have h0 : constantCoeff (divXPowOrder a) ≠ 0 := by
      rwa [Ne, constantCoeff_divXPowOrder_eq_zero_iff]
    exact IsUnit.of_mul_eq_one _ (PowerSeries.mul_inv_cancel _ h0)
  have hspan : Ideal.span {a} = Ideal.span {(X : PowerSeries k) ^ m} := by
    conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := a)]
    exact Ideal.span_singleton_mul_right_unit hu _
  have hker : (Ideal.span {a}).restrictScalars k = LinearMap.ker (coeffsBelow (k := k) m) := by
    rw [hspan, ker_coeffsBelow]
  have e1 := (Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {a})).symm
  have e2 := Submodule.quotEquivOfEq _ _ hker
  have e3 := (coeffsBelow (k := k) m).quotKerEquivOfSurjective (coeffsBelow_surjective m)
  exact ⟨Module.Finite.equiv (e1.trans (e2.trans e3)).symm,
    by rw [e1.finrank_eq, e2.finrank_eq, e3.finrank_eq, Module.finrank_fin_fun]⟩

theorem order_unit [Field k] (u : (PowerSeries k)ˣ) : (u : PowerSeries k).order = 0 := by
  have h := congrArg PowerSeries.order u.mul_inv
  rw [order_mul, order_one] at h
  exact (add_eq_zero.mp h).1

/-- The jet kernel has the dimension of the cokernel of `A` on arcs. -/
theorem finrank_ker_jetLinearMap [Field k] [Fintype J] [DecidableEq J]
    (A : Matrix J J (PowerSeries k)) (d N : ℕ) (hA : A.det.order = d) (hdN : d ≤ N) :
    Module.finrank k (LinearMap.ker (jetLinearMap N A)) =
      Module.finrank k ((J → PowerSeries k) ⧸ LinearMap.range (Matrix.toLin' A)) := by
  obtain ⟨B, hB, -⟩ := exists_mul_eq_X_pow hA
  set S := LinearMap.range (Matrix.toLin' A)
  let T := truncateLin (k := k) (J := J) N
  have hT : Function.Surjective T := fun z => ⟨lift z, truncate_lift z⟩
  let q := (LinearMap.range (jetLinearMap N A)).mkQ ∘ₗ T
  have hq : Function.Surjective q := (Submodule.mkQ_surjective _).comp hT
  have hker : LinearMap.ker q = S.restrictScalars k := by
    ext m
    simp only [q, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
      Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨z, hz⟩
      have hz' : truncate N m = truncate N (A.mulVec (lift z)) := hz.symm
      have h1 := truncate_eq_iff.mp hz'
      obtain ⟨h, -, hh⟩ := exists_mulVec_eq hB 0 (m - A.mulVec (lift z))
        (fun j => (pow_dvd_pow _ (by omega)).trans (h1 j))
      refine ⟨lift z + h, ?_⟩
      simp [Matrix.toLin'_apply, Matrix.mulVec_add, hh]
    · rintro ⟨v, rfl⟩
      exact ⟨truncate N v, jetLinearMap_truncate N A v⟩
  have e : ((J → PowerSeries k) ⧸ S) ≃ₗ[k] (J × Fin N → k) ⧸ LinearMap.range (jetLinearMap N A) :=
    (Submodule.Quotient.restrictScalarsEquiv k S).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq))
  rw [e.finrank_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker (jetLinearMap N A)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (jetLinearMap N A))
  omega

/-- The cokernel of a square matrix over `k⟦X⟧` with nonzero determinant has dimension the
order of the determinant (Smith normal form). -/
theorem finrank_quotient_range_toLin' [Field k] [Fintype J] [DecidableEq J]
    (A : Matrix J J (PowerSeries k)) (hA : A.det ≠ 0) :
    Module.finrank k ((J → PowerSeries k) ⧸ LinearMap.range (Matrix.toLin' A)) =
      A.det.order.toNat := by
  set S := LinearMap.range (Matrix.toLin' A)
  have hinj : Function.Injective (Matrix.toLin' A) := Matrix.mulVec_injective_of_det_ne_zero hA
  let eA : (J → PowerSeries k) ≃ₗ[PowerSeries k] S := LinearEquiv.ofInjective _ hinj
  have h : Module.finrank (PowerSeries k) S = Module.finrank (PowerSeries k) (J → PowerSeries k) :=
    eA.finrank_eq.symm
  let b := Pi.basisFun (PowerSeries k) J
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  have ha0 : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  let e' : (J → PowerSeries k) ≃ₗ[PowerSeries k] S := b'.equiv ab (Equiv.refl _)
  let f : (J → PowerSeries k) →ₗ[PowerSeries k] (J → PowerSeries k) :=
    S.subtype ∘ₗ (e' : (J → PowerSeries k) →ₗ[PowerSeries k] S)
  have hf : ∀ i, f (b' i) = a i • b' i := by
    intro i
    show ((b'.equiv ab (Equiv.refl _)) (b' i) : J → PowerSeries k) = _
    rw [Module.Basis.equiv_apply]
    exact ab_eq i
  have hdetf : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, hf, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hassoc : Associated A.det (∏ i, a i) := by
    have := LinearMap.associated_det_comp_equiv S.subtype eA e'
    have hA' : S.subtype ∘ₗ (eA : (J → PowerSeries k) →ₗ[PowerSeries k] S) = Matrix.toLin' A :=
      LinearMap.ext fun _ => rfl
    rwa [hA', LinearMap.det_toLin', show S.subtype ∘ₗ
      (e' : (J → PowerSeries k) →ₗ[PowerSeries k] S) = f from rfl, hdetf] at this
  obtain ⟨v, hv⟩ := hassoc
  have hord : A.det.order = (∏ i, a i).order := by
    rw [← hv, order_mul, order_unit v, add_zero]
  have : ∀ i, Module.Finite k (PowerSeries k ⧸ Ideal.span {a i}) :=
    fun i => (finrank_quotient_span_singleton (ha0 i)).1
  rw [Submodule.finrank_quotient_eq_sum k b h, hord, order_prod]
  have hfin : ∀ i, (((a i).order.toNat : ℕ) : ℕ∞) = (a i).order :=
    fun i => ENat.natCast_toNat (order_eq_top.not.mpr (ha0 i))
  rw [Finset.sum_congr rfl (fun i _ => (hfin i).symm), ← Nat.cast_sum, ENat.toNat_natCast]
  exact Finset.sum_congr rfl fun i _ => (finrank_quotient_span_singleton (ha0 i)).2

/-- Vanishing of the low coefficients of the jet kernel. -/
theorem jetKernel_containment [Field k] [Fintype J] [DecidableEq J]
    (A : Matrix J J (PowerSeries k)) (d N : ℕ) (hA : A.det.order = d) (hdN : d ≤ N)
    (z : J × Fin N → k) (hz : z ∈ LinearMap.ker (jetLinearMap N A)) (j : J) (r : Fin N)
    (hr : r.val < N - d) : z (j, r) = 0 := by
  obtain ⟨B, -, hBA⟩ := exists_mul_eq_X_pow hA
  rw [LinearMap.mem_ker, jetLinearMap_apply, truncate_eq_zero_iff] at hz
  have h1 := mulVec_dvd B hz j
  rw [Matrix.mulVec_mulVec, hBA, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hXN : (X : PowerSeries k) ^ N = X ^ d * X ^ (N - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdN]
  have h2 : (X : PowerSeries k) ^ (N - d) ∣ lift z j := by
    rw [hXN] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp h1
  have := X_pow_dvd_iff.mp h2 r.val hr
  simpa [lift, coeff_mk, r.isLt] using this

end JetKernel

open JetKernel in
/-- **GKM, Lemma 10.2.2**, dimension and containment. -/
theorem jetKernel : JetKernelStatement.{u, w} := by
  intro k J _ _ _ A d N hA hdN
  have hA0 : A.det ≠ 0 := by
    intro h
    rw [h, order_zero] at hA
    exact ENat.top_ne_natCast d hA
  refine ⟨?_, jetKernel_containment A d N hA hdN⟩
  rw [finrank_ker_jetLinearMap A d N hA hdN, finrank_quotient_range_toLin' A hA0, hA,
    ENat.toNat_natCast]

end Langlands.AffineJet
