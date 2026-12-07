import Langlands.Shimura.Coefficients.AlgebraicCurveCoefficients

/-! # The tangent to an idempotent torus in a similitude group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open AlgebraicCurve
open scoped TensorProduct LaurentPolynomial

section Idempotent

variable {S B : Type*} [CommRing S] [Ring B] [Algebra S B]

private theorem idempotentMul {P : B} (hP : P * P = P) (s t : S) :
    (1 + (s - 1) • P) * (1 + (t - 1) • P) = 1 + (s * t - 1) • P := by
  have h : (s - 1) + (t - 1) + (s - 1) * (t - 1) = s * t - 1 := by ring
  rw [← h, add_smul, add_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    smul_mul_smul_comm, hP]
  abel_nf

/-- The unit acting as `u` on the idempotent summand `P` and as `1` on its complement. -/
def idempotentUnit (P : B) (hP : P * P = P) (u : Sˣ) : Bˣ where
  val := 1 + ((u : S) - 1) • P
  inv := 1 + ((↑u⁻¹ : S) - 1) • P
  val_inv := by rw [idempotentMul hP, Units.mul_inv, sub_self, zero_smul, add_zero]
  inv_val := by rw [idempotentMul hP, Units.inv_mul, sub_self, zero_smul, add_zero]

end Idempotent

section Paired

variable {k S T : Type} {A : Type*} [CommRing k] [Ring A] [Algebra k A]
  [CommRing S] [Algebra k S]
  [CommRing T] [Algebra k T] (σ : AlgebraInvolution k A)

/-- The multiplier-one torus direction from an idempotent commuting with its involution image. -/
def pairedIdempotentPoint (P : S ⊗[k] A) (hP : P * P = P)
    (hPQ : Commute P (σ.baseChange S P)) (u : Sˣ) : σ.Points S := by
  let τ := σ.baseChange S
  let Q := τ P
  have hQ : Q * Q = Q := by rw [← τ.apply_mul, hP]
  let U := idempotentUnit P hP u
  let V := idempotentUnit Q hQ u⁻¹
  refine ⟨(U * V, 1), (τ.mem_similitudes_iff _).mpr ?_⟩
  have huv : τ ((U : S ⊗[k] A) * (V : S ⊗[k] A)) =
      ((V⁻¹ : (S ⊗[k] A)ˣ) : S ⊗[k] A) * ((U⁻¹ : (S ⊗[k] A)ˣ) : S ⊗[k] A) := by
    rw [τ.apply_mul]
    change τ (1 + ((↑(u⁻¹) : S) - 1) • τ P) * τ (1 + ((u : S) - 1) • P) =
      (1 + ((u : S) - 1) • τ P) * (1 + ((↑(u⁻¹) : S) - 1) • P)
    simp only [τ.apply_add, τ.apply_smul, τ.apply_one, τ.apply_apply]
    have hc := (hPQ.smul_left ((↑u⁻¹ : S) - 1)).smul_right ((u : S) - 1)
    exact ((Commute.one_left _).add_left ((Commute.one_right _).add_right hc)).eq
  change (↑(U * V) : S ⊗[k] A) * τ (↑(U * V)) = algebraMap S (S ⊗[k] A) 1
  rw [Units.val_mul, huv, _root_.map_one, mul_assoc, ← mul_assoc (V : S ⊗[k] A),
    Units.mul_inv, one_mul, Units.mul_inv]

/-- The underlying matrix of the paired point is the product of the two idempotent units. -/
theorem pairedIdempotentPoint_val (P : S ⊗[k] A) (hP : P * P = P)
    (hPQ : Commute P (σ.baseChange S P)) (u : Sˣ) :
    ((σ.pairedIdempotentPoint P hP hPQ u).val.1 : S ⊗[k] A) =
      (1 + ((u : S) - 1) • P) * (1 + ((↑u⁻¹ : S) - 1) • σ.baseChange S P) := rfl

@[simp] theorem pairedIdempotentPoint_multiplier (P : S ⊗[k] A) (hP : P * P = P)
    (hPQ : Commute P (σ.baseChange S P)) (u : Sˣ) :
    Points.multiplier σ S (σ.pairedIdempotentPoint P hP hPQ u) = 1 := rfl

private theorem pairedIdempotentPoint_one (P : S ⊗[k] A) (hP : P * P = P)
    (hPQ : Commute P (σ.baseChange S P)) :
    σ.pairedIdempotentPoint P hP hPQ (1 : Sˣ) = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [pairedIdempotentPoint_val]
    simp
    rfl
  · rfl

private theorem pairedIdempotentPoint_mul (P : S ⊗[k] A) (hP : P * P = P)
    (hPQ : Commute P (σ.baseChange S P)) (u v : Sˣ) :
    σ.pairedIdempotentPoint P hP hPQ (u * v) =
      σ.pairedIdempotentPoint P hP hPQ u * σ.pairedIdempotentPoint P hP hPQ v := by
  let Q := σ.baseChange S P
  have hQ : Q * Q = Q := by
    rw [show Q * Q = σ.baseChange S (P * P) from ((σ.baseChange S).apply_mul P P).symm, hP]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (↑(σ.pairedIdempotentPoint P hP hPQ (u * v)).val.1 : S ⊗[k] A) =
      (↑(σ.pairedIdempotentPoint P hP hPQ u).val.1 : S ⊗[k] A) *
        (↑(σ.pairedIdempotentPoint P hP hPQ v).val.1 : S ⊗[k] A)
    simp only [pairedIdempotentPoint_val, Units.val_mul, mul_inv_rev]
    rw [mul_comm (↑v⁻¹ : S) (↑u⁻¹ : S), ← idempotentMul hP, ← idempotentMul hQ]
    have hc : Commute (1 + ((↑u⁻¹ : S) - 1) • Q) (1 + ((v : S) - 1) • P) :=
      (Commute.one_left _).add_left
        ((Commute.one_right _).add_right ((hPQ.symm.smul_left _).smul_right _))
    exact (hc.mul_mul_mul_comm _ _).symm
  · change (1 : Sˣ) = 1 * 1
    rw [one_mul]

private theorem idempotent_map (f : S →ₐ[k] T) {P : S ⊗[k] A} (hP : P * P = P) :
    changeCoefficients f P * changeCoefficients f P = changeCoefficients f P := by
  rw [← _root_.map_mul, hP]

private theorem change_smul (f : S →ₐ[k] T) (s : S) (X : S ⊗[k] A) :
    changeCoefficients f (s • X) = f s • changeCoefficients f X := by
  rw [Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar, ← Algebra.smul_def]

private theorem idempotentCommute_map (f : S →ₐ[k] T) {P : S ⊗[k] A}
    (hPQ : Commute P (σ.baseChange S P)) :
    Commute (changeCoefficients f P) (σ.baseChange T (changeCoefficients f P)) := by
  rw [← σ.changeCoefficients_involution]
  exact hPQ.map (changeCoefficients f)

/-- The paired point is natural in its coefficient algebra. -/
theorem pointsMap_pairedIdempotentPoint (f : S →ₐ[k] T) (P : S ⊗[k] A)
    (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P)) (u : Sˣ) :
    σ.pointsMap f (σ.pairedIdempotentPoint P hP hPQ u) =
      σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map f hP)
        (idempotentCommute_map σ f hPQ) (Units.map f.toMonoidHom u) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients f ((σ.pairedIdempotentPoint P hP hPQ u).val.1 : S ⊗[k] A) = _
    rw [pairedIdempotentPoint_val, pairedIdempotentPoint_val, _root_.map_mul, map_add, map_add,
      _root_.map_one, change_smul, change_smul, map_sub, map_sub, _root_.map_one,
      σ.changeCoefficients_involution]
    rfl
  · apply Units.ext
    exact _root_.map_one f

end Paired

section Jet

variable {S : Type} [CommRing S]

/-- A first-order scalar unit `1 + cε`. -/
def dualScalarUnit (c : S) : (DualRing S)ˣ where
  val := 1 + c • DualRing.eps
  inv := 1 - c • DualRing.eps
  val_inv := one_add_smul_eps_mul_one_sub c
  inv_val := one_sub_smul_eps_mul_one_add c

private def dualScalarUnits : Multiplicative S →* (DualRing S)ˣ where
  toFun c := dualScalarUnit c.toAdd
  map_one' := Units.ext (by change 1 + (0 : S) • DualRing.eps = 1; simp)
  map_mul' c c' := Units.ext (by
    change 1 + (c.toAdd + c'.toAdd) • DualRing.eps =
      (1 + c.toAdd • DualRing.eps) * (1 + c'.toAdd • DualRing.eps)
    rw [add_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm,
      DualRing.eps_mul_eps, smul_zero, add_zero]
    abel_nf)

@[simp] theorem snd_dualScalarUnit_zpow (m : ℤ) :
    DualRing.snd ((((dualScalarUnit (1 : S)) ^ m : (DualRing S)ˣ) : DualRing S)) = (m : S) := by
  have he := map_zpow (dualScalarUnits (S := S)) (Multiplicative.ofAdd (1 : S)) m
  change DualRing.snd (((dualScalarUnits (Multiplicative.ofAdd (1 : S)) ^ m : (DualRing S)ˣ) : DualRing S)) = _
  rw [← he]
  change DualRing.snd (1 + (m • (1 : S)) • DualRing.eps) = _
  rw [DualRing.snd_add, DualRing.snd_one, DualRing.snd_smul,
    DualRing.snd_eps, mul_one, zero_add, zsmul_eq_mul, mul_one]

private def eulerDerivative (p : S[T;T⁻¹]) : S[T;T⁻¹] :=
  .ofCoeff (Finsupp.onFinset p.coeff.support (fun m => (m : S) * p.coeff m) (by
    intro m hm
    exact Finsupp.mem_support_iff.mpr (fun hz => hm (by rw [hz, mul_zero]))))

@[simp] private theorem coeff_eulerDerivative (p : S[T;T⁻¹]) (m : ℤ) :
    (eulerDerivative p).coeff m = (m : S) * p.coeff m := rfl

private theorem eulerDerivative_add (p q : S[T;T⁻¹]) :
    eulerDerivative (p + q) = eulerDerivative p + eulerDerivative q := by
  apply LaurentPolynomial.ext
  intro m
  simp [mul_add]

private theorem eulerDerivative_C_mul_T (a : S) (m : ℤ) :
    eulerDerivative (LaurentPolynomial.C a * LaurentPolynomial.T m) =
      LaurentPolynomial.C ((m : S) * a) * LaurentPolynomial.T m := by
  simp only [← LaurentPolynomial.single_eq_C_mul_T]
  apply LaurentPolynomial.ext
  intro j
  by_cases hj : m = j
  · subst j
    simp only [coeff_eulerDerivative, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true]
  · simp only [coeff_eulerDerivative, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hj,
      mul_zero]

private theorem snd_laurentEval_dualScalarUnit (u : Sˣ) (p : S[T;T⁻¹]) :
    DualRing.snd (laurentEval
      (dualScalarUnit (1 : S) * Units.map (algebraMap S (DualRing S)).toMonoidHom u) p) =
      laurentEval u (eulerDerivative p) := by
  let j := dualScalarUnit (1 : S) * Units.map (algebraMap S (DualRing S)).toMonoidHom u
  change DualRing.snd (laurentEval j p) = _
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eulerDerivative_add, hp, hq]
  | C_mul_T m a =>
    rw [eulerDerivative_C_mul_T, _root_.map_mul (laurentEval j), _root_.map_mul (laurentEval u),
      laurentEval_T, laurentEval_T]
    have hj : (↑(j ^ m) : DualRing S) =
        ((dualScalarUnit (1 : S) ^ m : (DualRing S)ˣ) : DualRing S) *
          algebraMap S (DualRing S) (↑(u ^ m)) := by
      rw [show j ^ m = dualScalarUnit (1 : S) ^ m *
        Units.map (algebraMap S (DualRing S)).toMonoidHom (u ^ m) by
          rw [map_zpow (Units.map (algebraMap S (DualRing S)).toMonoidHom)]
          exact mul_zpow _ _ _]
      rfl
    rw [show laurentEval j (LaurentPolynomial.C a) = algebraMap S (DualRing S) a from
      LaurentPolynomial.eval₂_C _ _ _, show laurentEval u (LaurentPolynomial.C ((m : S) * a)) =
      (m : S) * a from LaurentPolynomial.eval₂_C _ _ _, hj, DualRing.snd_mul,
      DualRing.fst_algebraMap, DualRing.snd_algebraMap, zero_mul, add_zero, DualRing.snd_mul,
      DualRing.snd_algebraMap, DualRing.fst_algebraMap, mul_zero, zero_add,
      snd_dualScalarUnit_zpow]
    ring

end Jet

section Action

variable {k S : Type} {A W : Type*} [Field k] [Field S] [Algebra k S] [Ring A] [Algebra k A]
  [AddCommGroup W] [Module k W] {σ : AlgebraInvolution k A}
  (ρ : σ.AlgebraicRepresentation W)

private theorem laurentEvaluation_idempotentPoint {T : Type} [CommRing T] [Algebra k T] [Algebra S T]
    [IsScalarTower k S T] (P : S ⊗[k] A) (hP : P * P = P)
    (hPQ : Commute P (σ.baseChange S P)) (u : Tˣ) :
    let L := S[T;T⁻¹]
    let f := IsScalarTower.toAlgHom k S L
    let t := (LaurentPolynomial.isUnit_T (R := S) 1).unit
    σ.pointsMap ((laurentEval u).restrictScalars k)
      (σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map f hP) (idempotentCommute_map σ f hPQ) t) =
      σ.pairedIdempotentPoint (changeCoefficients (IsScalarTower.toAlgHom k S T) P)
        (idempotent_map _ hP) (idempotentCommute_map σ _ hPQ) u := by
  intro L f t
  have ht : Units.map (laurentEval u : L →ₐ[S] T).toMonoidHom t = u := by
    apply Units.ext
    change (laurentEval u : L →ₐ[S] T) t.val = u.val
    change (laurentEval u : L →ₐ[S] T) (LaurentPolynomial.isUnit_T (R := S) 1).unit.val = _
    rw [IsUnit.unit_spec, laurentEval_T, zpow_one]
  rw [pointsMap_pairedIdempotentPoint]
  change σ.pairedIdempotentPoint _ _ _ (Units.map (laurentEval u : L →ₐ[S] T).toMonoidHom t) = _
  rw [ht]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    have he (X : S ⊗[k] A) : changeCoefficients ((laurentEval u : L →ₐ[S] T).restrictScalars k)
        (changeCoefficients f X) = changeCoefficients (IsScalarTower.toAlgHom k S T) X := by
      induction X using TensorProduct.inductionOn with
      | tmul s a =>
        rw [changeCoefficients_tmul, changeCoefficients_tmul, changeCoefficients_tmul]
        exact congrArg (fun z : T => z ⊗ₜ[k] a) ((laurentEval u : L →ₐ[S] T).commutes s)
      | add X Y hX hY => simp only [map_add, hX, hY]
    rw [pairedIdempotentPoint_val, pairedIdempotentPoint_val, he]
  · rfl

private theorem laurentEvaluation_idempotentPoint_self
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P)) (u : Sˣ) :
    let L := S[T;T⁻¹]
    let f := IsScalarTower.toAlgHom k S L
    let t := (LaurentPolynomial.isUnit_T (R := S) 1).unit
    σ.pointsMap ((laurentEval u).restrictScalars k)
      (σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map f hP)
        (idempotentCommute_map σ f hPQ) t) = σ.pairedIdempotentPoint P hP hPQ u := by
  intro L f t
  rw [laurentEvaluation_idempotentPoint (σ := σ) P hP hPQ u]
  have hi : changeCoefficients (IsScalarTower.toAlgHom k S S) P = P := by
    change changeCoefficients (AlgHom.id k S) P = P
    rw [changeCoefficients_id]
    rfl
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [pairedIdempotentPoint_val, pairedIdempotentPoint_val, hi]
  · rfl

/-- Each coefficient of the paired torus orbit of a vector is a Laurent polynomial function
of the torus parameter. -/
theorem exists_laurentEval_pairedIdempotent
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P))
    (ℓ : S ⊗[k] W →ₗ[S] S) (x : S ⊗[k] W) :
    ∃ p : S[T;T⁻¹],
      ∀ u : Sˣ, laurentEval u p = ℓ (ρ.act S (σ.pairedIdempotentPoint P hP hPQ u) x) := by
  let L := S[T;T⁻¹]
  let f := IsScalarTower.toAlgHom k S L
  let t := (LaurentPolynomial.isUnit_T (R := S) 1).unit
  let g := σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map f hP)
    (idempotentCommute_map σ f hPQ) t
  refine ⟨coefficient ℓ (ρ.act L g (constantVector x)), fun u => ?_⟩
  have he := coefficient_act_map ρ (laurentEval u) g x ℓ
  rw [laurentEvaluation_idempotentPoint_self P hP hPQ u, constantVector_self,
    coefficient_self] at he
  exact he.symm

private theorem pairedIdempotentPoint_dualScalarUnit
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P))
    (h : (P - σ.baseChange S P) + σ.baseChange S (P - σ.baseChange S P) =
      algebraMap S (S ⊗[k] A) 0) :
    let f := IsScalarTower.toAlgHom k S (DualRing S)
    σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map _ hP)
        (idempotentCommute_map σ _ hPQ) (dualScalarUnit (1 : S)) =
      σ.tangentPoint (P - σ.baseChange S P) 0 h := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [pairedIdempotentPoint_val, tangentPoint_coe]
    change (1 + ((1 + (1 : S) • DualRing.eps) - 1) • dualInclusion P) *
      (1 + ((1 - (1 : S) • DualRing.eps) - 1) • σ.baseChange (DualRing S) (dualInclusion P)) = _
    have h₁ : (1 + (1 : S) • DualRing.eps) - 1 = (DualRing.eps : DualRing S) := by
      rw [one_smul, add_sub_cancel_left]
    have h₂ : (1 - (1 : S) • DualRing.eps) - 1 = -(DualRing.eps : DualRing S) := by
      rw [one_smul]
      abel_nf
    simp only [h₁, h₂, dualInclusion_involution, _root_.map_sub, smul_sub, neg_smul,
      add_mul, mul_add, one_mul, mul_one, mul_neg, eps_smul_mul_eps_smul, add_zero]
    abel
  · apply Units.ext
    change (1 : DualRing S) = 1 + (0 : S) • DualRing.eps
    rw [zero_smul, add_zero]

/-- The integer weight of the paired torus on a vector differentiates to that integer times
that vector. -/
theorem tangentDifferential_pairedIdempotent [Infinite S]
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P))
    (h : (P - σ.baseChange S P) + σ.baseChange S (P - σ.baseChange S P) = algebraMap S (S ⊗[k] A) 0)
    (v : S ⊗[k] W) (m : ℤ)
    (hv : ∀ u : Sˣ, ρ.act S (σ.pairedIdempotentPoint P hP hPQ u) v = (u ^ m : Sˣ) • v) :
    ρ.tangentDifferential (P - σ.baseChange S P) 0 h v = (m : S) • v := by
  by_contra hn
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero S (sub_ne_zero.mpr hn)
  let L := S[T;T⁻¹]
  let f := IsScalarTower.toAlgHom k S L
  let t := (LaurentPolynomial.isUnit_T (R := S) 1).unit
  let g := σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map f hP) (idempotentCommute_map σ f hPQ) t
  let p := coefficient ℓ (ρ.act L g (constantVector v))
  have hp : p = LaurentPolynomial.C (ℓ v) * LaurentPolynomial.T m := by
    apply laurentEval_ext
    intro u
    have he := coefficient_act_map ρ (laurentEval u) g v ℓ
    rw [laurentEvaluation_idempotentPoint_self P hP hPQ u,
      constantVector_self, hv, coefficient_self, Units.smul_def, map_smul, smul_eq_mul] at he
    change (laurentEval u : L →ₐ[S] S) p = _
    rw [← he, _root_.map_mul, laurentEval_T]
    rw [show (laurentEval u : L →ₐ[S] S) (LaurentPolynomial.C (ℓ v)) = ℓ v from
      LaurentPolynomial.eval₂_C _ _ _, mul_comm]
  let u := dualScalarUnit (1 : S)
  have hjet : σ.pointsMap ((laurentEval u : L →ₐ[S] DualRing S).restrictScalars k) g =
      σ.tangentPoint (P - σ.baseChange S P) 0 h := by
    rw [laurentEvaluation_idempotentPoint (σ := σ) P hP hPQ u]
    exact pairedIdempotentPoint_dualScalarUnit P hP hPQ h
  have he := congrArg (DualRing.snd : DualRing S →ₗ[S] S)
    (coefficient_act_map ρ (laurentEval u) g v ℓ)
  change DualRing.snd _ = DualRing.snd ((laurentEval u : L →ₐ[S] DualRing S) p) at he
  have hv' : (constantVector v : DualRing S ⊗[k] W) = dualIncl W v := rTensor_inl_eq_dualIncl v
  have hs : (laurentEval u : L →ₐ[S] DualRing S) (LaurentPolynomial.C (ℓ v)) =
      algebraMap S (DualRing S) (ℓ v) := LaurentPolynomial.eval₂_C _ _ _
  rw [hjet, hv', snd_coefficient, ← ρ.tangentDifferential_apply, hp, _root_.map_mul, hs,
    laurentEval_T, DualRing.snd_mul, DualRing.fst_algebraMap, DualRing.snd_algebraMap,
    zero_mul, add_zero, snd_dualScalarUnit_zpow] at he
  exact hℓ (by rw [map_sub, map_smul, smul_eq_mul, he, mul_comm, sub_self])

private theorem exists_pairedIdempotentCoefficient [Infinite S]
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P))
    (h : (P - σ.baseChange S P) + σ.baseChange S (P - σ.baseChange S P) =
      algebraMap S (S ⊗[k] A) 0)
    (ℓ : S ⊗[k] W →ₗ[S] S) (b : S)
    (hb : ∀ x, ℓ (ρ.tangentDifferential (P - σ.baseChange S P) 0 h x) = b * ℓ x)
    (x : S ⊗[k] W) :
    ∃ p : S[T;T⁻¹],
      (∀ u : Sˣ, laurentEval u p = ℓ (ρ.act S (σ.pairedIdempotentPoint P hP hPQ u) x)) ∧
      eulerDerivative p = b • p := by
  let L := S[T;T⁻¹]
  let f := IsScalarTower.toAlgHom k S L
  let t := (LaurentPolynomial.isUnit_T (R := S) 1).unit
  let g := σ.pairedIdempotentPoint (changeCoefficients f P) (idempotent_map f hP)
    (idempotentCommute_map σ f hPQ) t
  let p := coefficient ℓ (ρ.act L g (constantVector x))
  have heval (u : Sˣ) : laurentEval u p = ℓ (ρ.act S (σ.pairedIdempotentPoint P hP hPQ u) x) := by
    have he := coefficient_act_map ρ (laurentEval u) g x ℓ
    rw [laurentEvaluation_idempotentPoint_self P hP hPQ u, constantVector_self, coefficient_self] at he
    exact he.symm
  have hEuler : eulerDerivative p = b • p := by
    apply laurentEval_ext
    intro u
    let a := IsScalarTower.toAlgHom k S (DualRing S)
    let U := Units.map (algebraMap S (DualRing S)).toMonoidHom u
    let j := dualScalarUnit (1 : S) * U
    let y := ρ.act S (σ.pairedIdempotentPoint P hP hPQ u) x
    have hy := ρ.naturality a (σ.pairedIdempotentPoint P hP hPQ u) x
    rw [pointsMap_pairedIdempotentPoint] at hy
    change ρ.act (DualRing S) (σ.pairedIdempotentPoint _ _ _ U) (constantVector x) =
      constantVector y at hy
    have he := coefficient_act_map ρ (laurentEval j) g x ℓ
    rw [laurentEvaluation_idempotentPoint (σ := σ) P hP hPQ j,
      show j = dualScalarUnit (1 : S) * U from rfl, pairedIdempotentPoint_mul,
      pairedIdempotentPoint_dualScalarUnit P hP hPQ h, _root_.map_mul, LinearEquiv.mul_apply,
      hy] at he
    have hs := congrArg (DualRing.snd : DualRing S →ₗ[S] S) he
    change DualRing.snd (coefficient ℓ (ρ.act (DualRing S)
      (σ.tangentPoint (P - σ.baseChange S P) 0 h) (constantVector y))) =
        DualRing.snd (laurentEval j p) at hs
    rw [snd_coefficient, show (constantVector y : DualRing S ⊗[k] W) = dualIncl W y from
      rTensor_inl_eq_dualIncl y, ← ρ.tangentDifferential_apply, hb,
      snd_laurentEval_dualScalarUnit] at hs
    rw [map_smul, smul_eq_mul, heval]
    exact hs.symm
  exact ⟨p, heval, hEuler⟩

/-- A nonzero dual eigenfunctional for the tangent of a paired idempotent torus has an
integer eigenvalue for precomposition by the derivative. -/
theorem exists_int_eigenvalue_tangentDifferential_pairedIdempotent [Infinite S]
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P))
    (h : (P - σ.baseChange S P) + σ.baseChange S (P - σ.baseChange S P) =
      algebraMap S (S ⊗[k] A) 0)
    (ℓ : S ⊗[k] W →ₗ[S] S) (hℓ : ℓ ≠ 0) (b : S)
    (hb : ∀ x, ℓ (ρ.tangentDifferential (P - σ.baseChange S P) 0 h x) = b * ℓ x) :
    ∃ m : ℤ, b = (m : S) := by
  obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra! hzero
    exact hℓ (LinearMap.ext hzero)
  obtain ⟨p, heval, hEuler⟩ := exists_pairedIdempotentCoefficient ρ P hP hPQ h ℓ b hb x
  have h1 := heval 1
  rw [pairedIdempotentPoint_one, _root_.map_one (ρ.act S)] at h1
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, map_zero] at h1
    exact hx h1.symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, p.coeff m ≠ 0 := by
    by_contra! hzero
    exact hp (LaurentPolynomial.ext hzero)
  have hc := congrArg (fun q : S[T;T⁻¹] => q.coeff m) hEuler
  rw [coeff_eulerDerivative, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc
  exact ⟨m, (mul_right_cancel₀ hm hc).symm⟩

/-- In characteristic zero, a dual tangent eigenfunctional of integer weight transforms
under precomposition by the paired torus point by the corresponding power character. -/
theorem apply_act_pairedIdempotentPoint_of_tangentDifferential [CharZero S]
    (P : S ⊗[k] A) (hP : P * P = P) (hPQ : Commute P (σ.baseChange S P))
    (h : (P - σ.baseChange S P) + σ.baseChange S (P - σ.baseChange S P) =
      algebraMap S (S ⊗[k] A) 0)
    (ℓ : S ⊗[k] W →ₗ[S] S) (m : ℤ)
    (hm : ∀ x, ℓ (ρ.tangentDifferential (P - σ.baseChange S P) 0 h x) = (m : S) * ℓ x)
    (u : Sˣ) (x : S ⊗[k] W) :
    ℓ (ρ.act S (σ.pairedIdempotentPoint P hP hPQ u) x) = (u ^ m : Sˣ).val * ℓ x := by
  obtain ⟨p, heval, hEuler⟩ := exists_pairedIdempotentCoefficient ρ P hP hPQ h ℓ m hm x
  have hp : p = LaurentPolynomial.C (p.coeff m) * LaurentPolynomial.T m := by
    apply LaurentPolynomial.ext
    intro j
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    by_cases hj : j = m
    · subst j
      simp
    · have hcoeff := congrArg (fun q : S[T;T⁻¹] => q.coeff j) hEuler
      rw [coeff_eulerDerivative, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
      have hzero : ((j : S) - (m : S)) * p.coeff j = 0 := by
        rw [sub_mul, hcoeff, sub_self]
      have hne : (j : S) - (m : S) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hj)
      rw [Finsupp.single_eq_of_ne hj]
      exact (mul_eq_zero.mp hzero).resolve_left hne
  have hEval (v : Sˣ) : laurentEval v p = p.coeff m * (v ^ m : Sˣ).val := by
    calc
      laurentEval v p = laurentEval v (LaurentPolynomial.C (p.coeff m) * LaurentPolynomial.T m) :=
        congrArg (laurentEval v) hp
      _ = p.coeff m * (v ^ m : Sˣ).val := by
        rw [_root_.map_mul, laurentEval_T]
        exact congrArg (· * (v ^ m : Sˣ).val) (LaurentPolynomial.eval₂_C _ _ _)
  have h₁ := (hEval 1).symm.trans (heval 1)
  rw [one_zpow, Units.val_one, mul_one, pairedIdempotentPoint_one, _root_.map_one (ρ.act S)] at h₁
  change p.coeff m = ℓ x at h₁
  rw [← heval, hEval, h₁, mul_comm]

end Action

end Langlands.Shimura.AlgebraInvolution
