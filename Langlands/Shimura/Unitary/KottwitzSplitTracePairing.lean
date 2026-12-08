import Langlands.Shimura.Unitary.KottwitzSplitChartExtension
import Langlands.Shimura.Unitary.CentralExchangeCayley
import Langlands.Shimura.Unitary.KottwitzSplitChartNormFibre

/-! # The trace pairing on the chart algebras of a split chart -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU uS uT

namespace Langlands.Shimura.KottwitzLocal

/-- **Gram determinants under a change of family.** For a bilinear form `B` and families with
`y i = ∑ k, M k i • x k`, the Gram determinant of `y` is `(det M)²` times that of `x`. -/
theorem det_gram_sum_smul {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (B : LinearMap.BilinForm R X) {d : ℕ} (x : Fin d → X) (M : Matrix (Fin d) (Fin d) R) :
    (Matrix.of fun i j => B (∑ k, M k i • x k) (∑ l, M l j • x l)).det =
      M.det ^ 2 * (Matrix.of fun i j => B (x i) (x j)).det := by
  have hG : (Matrix.of fun i j => B (∑ k, M k i • x k) (∑ l, M l j • x l)) =
      M.transpose * (Matrix.of fun i j => B (x i) (x j)) * M := by
    have hl : ∀ (c : Fin d → R) (y : X), B (∑ k, c k • x k) y = ∑ k, c k * B (x k) y := by
      intro c y
      simp [map_sum, LinearMap.sum_apply]
    have hr : ∀ (c : Fin d → R) (y : X), B y (∑ k, c k • x k) = ∑ k, c k * B y (x k) := by
      intro c y
      simp [map_sum]
    ext i j
    rw [Matrix.of_apply, hl]
    simp_rw [hr]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring


open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {n p : ℕ} [Fact p.Prime]

variable (S : Type uS) [CommRing S] [Algebra (BaseField p) S]

/-- The trace `K_w ⊗[ℚ_p] S → S`, `a ⊗ s ↦ Tr_{K_w/ℚ_p}(a) s`. -/
def factorTrace (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    (w.1.adicCompletion K ⊗[BaseField p] S) →ₗ[BaseField p] S :=
  (TensorProduct.lid (BaseField p) S).toLinearMap ∘ₗ
    TensorProduct.map (Algebra.trace (BaseField p) (w.1.adicCompletion K)) LinearMap.id

theorem factorTrace_tmul (w : FinitePlacesAbove K (rationalPrimePlace p))
    (a : w.1.adicCompletion K) (s : S) :
    factorTrace S w (a ⊗ₜ s) = Algebra.trace (BaseField p) (w.1.adicCompletion K) a • s := by
  simp [factorTrace]

variable (E K n p) in
/-- The trace `Π_{w upper} M_n(K_w ⊗[ℚ_p] S) → S`: the sum over the upper places of the factor
traces of the matrix traces. -/
def upperTrace : UpperExtensionMatrices E K n p S →ₗ[BaseField p] S :=
  ∑ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
    factorTrace S w.1 ∘ₗ Matrix.traceLinearMap (Fin n) (BaseField p) _ ∘ₗ LinearMap.proj w

theorem upperTrace_apply (q : UpperExtensionMatrices E K n p S) :
    upperTrace E K n p S q = ∑ w, factorTrace S w.1 (Matrix.trace (q w)) := by
  simp [upperTrace]

/-- The trace is symmetric on products. -/
theorem upperTrace_mul_comm (q q' : UpperExtensionMatrices E K n p S) :
    upperTrace E K n p S (q * q') = upperTrace E K n p S (q' * q) := by
  rw [upperTrace_apply, upperTrace_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.mul_apply, Pi.mul_apply, Matrix.trace_mul_comm]

/-- The trace is invariant under conjugation by units. -/
theorem upperTrace_conj (u : (UpperExtensionMatrices E K n p S)ˣ)
    (q : UpperExtensionMatrices E K n p S) :
    upperTrace E K n p S (↑u⁻¹ * q * ↑u) = upperTrace E K n p S q := by
  rw [upperTrace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

variable (E K n p) in
/-- The trace pairing on `Π_{w upper} M_n(K_w ⊗[ℚ_p] S) × S`:
`((q, t), (q', t')) ↦ Tr(q q') + t t'`. -/
def chartTracePairing (v v' : UpperExtensionMatrices E K n p S × S) : S :=
  upperTrace E K n p S (v.1 * v'.1) + v.2 * v'.2

theorem chartTracePairing_comm (v v' : UpperExtensionMatrices E K n p S × S) :
    chartTracePairing E K n p S v v' = chartTracePairing E K n p S v' v := by
  rw [chartTracePairing, chartTracePairing, upperTrace_mul_comm, mul_comm v.2]

/-- The trace pairing is invariant under simultaneous conjugation of the matrix parts. -/
theorem chartTracePairing_conj (u : (UpperExtensionMatrices E K n p S)ˣ)
    (v v' : UpperExtensionMatrices E K n p S × S) :
    chartTracePairing E K n p S (↑u⁻¹ * v.1 * ↑u, v.2) (↑u⁻¹ * v'.1 * ↑u, v'.2) =
      chartTracePairing E K n p S v v' := by
  simp only [chartTracePairing]
  rw [show ↑u⁻¹ * v.1 * ↑u * (↑u⁻¹ * v'.1 * ↑u) = ↑u⁻¹ * (v.1 * v'.1) * ↑u by
    simp only [mul_assoc, Units.mul_inv_cancel_left], upperTrace_conj]

/-- The conjugation invariance in components. -/
theorem chartTracePairing_conj_mk (u : (UpperExtensionMatrices E K n p S)ˣ)
    (a b : UpperExtensionMatrices E K n p S) (s t : S) :
    chartTracePairing E K n p S (↑u⁻¹ * a * ↑u, s) (↑u⁻¹ * b * ↑u, t) =
      chartTracePairing E K n p S (a, s) (b, t) :=
  chartTracePairing_conj S u (a, s) (b, t)

section Functoriality

variable {S} {T : Type uT} [CommRing T] [Algebra (BaseField p) T] (f : S →ₐ[BaseField p] T)

/-- Change of coefficients on `Π_{w upper} M_n(K_w ⊗[ℚ_p] S)` along `f : S → T`. -/
def upperMatricesMap : UpperExtensionMatrices E K n p S →+* UpperExtensionMatrices E K n p T :=
  RingHom.pi fun w => (RingHom.mapMatrix
    (Algebra.TensorProduct.map (AlgHom.id (BaseField p) (w.1.1.adicCompletion K)) f).toRingHom).comp
      (Pi.evalRingHom _ w)

theorem upperMatricesMap_apply (q : UpperExtensionMatrices E K n p S)
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}) :
    upperMatricesMap (E := E) (K := K) (n := n) f q w =
      (q w).map (Algebra.TensorProduct.map (AlgHom.id (BaseField p) (w.1.1.adicCompletion K)) f) :=
  rfl

theorem factorTrace_map (w : FinitePlacesAbove K (rationalPrimePlace p))
    (y : w.1.adicCompletion K ⊗[BaseField p] S) :
    factorTrace T w (Algebra.TensorProduct.map (AlgHom.id (BaseField p) (w.1.adicCompletion K)) f y) =
      f (factorTrace S w y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a s => simp [factorTrace_tmul, map_smul]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]

/-- The trace commutes with change of coefficients. -/
theorem upperTrace_map (q : UpperExtensionMatrices E K n p S) :
    upperTrace E K n p T (upperMatricesMap f q) = f (upperTrace E K n p S q) := by
  rw [upperTrace_apply, upperTrace_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [upperMatricesMap_apply, ← factorTrace_map, Matrix.trace, Matrix.trace, map_sum, map_sum,
    map_sum]
  rfl

/-- The trace pairing commutes with change of coefficients. -/
theorem chartTracePairing_map (v v' : UpperExtensionMatrices E K n p S × S) :
    chartTracePairing E K n p T (upperMatricesMap f v.1, f v.2) (upperMatricesMap f v'.1, f v'.2) =
      f (chartTracePairing E K n p S v v') := by
  simp only [chartTracePairing, ← map_mul, upperTrace_map, map_add]

end Functoriality

section Chart

variable {A : Type*} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} (c : UnramifiedChart σ (rationalPrimePlace p) n)
variable (h : IsSplitAbovePrime E K p)
variable {S} [Algebra ℚ S] [IsScalarTower ℚ (BaseField p) S]
variable {T : Type uT} [CommRing T] [Algebra ℚ T] [Algebra (BaseField p) T]
  [IsScalarTower ℚ (BaseField p) T]

/-- The chart projection over `S` commutes with change of coefficients. -/
theorem extensionSplitting_projection_changeCoefficients (f : S →ₐ[BaseField p] T)
    (x : S ⊗[ℚ] A) :
    (extensionSplitting c T h).projection
        (AlgebraInvolution.changeCoefficients (f.restrictScalars ℚ) x) =
      upperMatricesMap f ((extensionSplitting c S h).projection x) := by
  funext w
  change extensionChart c T _ w.1 = (extensionChart c S x w.1).map _
  rw [extensionChart_changeCoefficients]
  rfl

/-- The chart projection over `T` of a conjugate. -/
theorem extensionSplitting_projection_conj (g : (T ⊗[ℚ] A)ˣ) (y : T ⊗[ℚ] A) :
    (extensionSplitting c T h).projection (↑g⁻¹ * y * ↑g) =
      ↑(Units.map (extensionSplitting c T h).projection.toMonoidHom g)⁻¹ *
        (extensionSplitting c T h).projection y *
          ↑(Units.map (extensionSplitting c T h).projection.toMonoidHom g) := by
  rw [map_mul, map_mul, ← map_inv]
  rfl

/-- **Transport of the trace pairing.** Changing coefficients along `e : S → T` and conjugating
by a unit `g` of `T ⊗ A` transports the trace pairing of chart images over `S` to `e` of it. -/
theorem chartTracePairing_transport (e : S →ₐ[BaseField p] T) (g : (T ⊗[ℚ] A)ˣ)
    (z z' : (S ⊗[ℚ] A) × S) :
    chartTracePairing E K n p T
        ((extensionSplitting c T h).projection
          (↑g⁻¹ * AlgebraInvolution.changeCoefficients (e.restrictScalars ℚ) z.1 * ↑g), e z.2)
        ((extensionSplitting c T h).projection
          (↑g⁻¹ * AlgebraInvolution.changeCoefficients (e.restrictScalars ℚ) z'.1 * ↑g), e z'.2) =
      e (chartTracePairing E K n p S ((extensionSplitting c S h).projection z.1, z.2)
        ((extensionSplitting c S h).projection z'.1, z'.2)) := by
  rw [extensionSplitting_projection_conj, extensionSplitting_projection_conj,
    extensionSplitting_projection_changeCoefficients,
    extensionSplitting_projection_changeCoefficients, chartTracePairing_conj_mk]
  exact chartTracePairing_map e (_, _) (_, _)

/-- `Π_{w upper} M_n(K_w) → Π_{w upper} M_n(K_w ⊗[ℚ_p] ℚ_p)`, entrywise `a ↦ a ⊗ 1`. -/
def upperMatricesTensorOne :
    UpperMatrices E K n p →+* UpperExtensionMatrices E K n p (BaseField p) :=
  RingHom.pi fun w => (RingHom.mapMatrix
    (Algebra.TensorProduct.includeLeft (R := BaseField p) (S := BaseField p)
      (A := w.1.1.adicCompletion K) (B := BaseField p)).toRingHom).comp (Pi.evalRingHom _ w)

omit [IsScalarTower E K A] in
theorem tmul_eq_completionMap_smul_tmul_one (w : FinitePlacesAbove K (rationalPrimePlace p))
    (X : w.1.adicCompletion K) (s : BaseField p) :
    X ⊗ₜ[BaseField p] s =
      (FiniteExtension.completionMap (rationalPrimePlace p) w.1 s • X) ⊗ₜ[BaseField p]
        (1 : BaseField p) := by
  rw [smul_eq_mul, show FiniteExtension.completionMap (rationalPrimePlace p) w.1 s * X = s • X from
    (Algebra.smul_def s X).symm, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- The chart over `ℚ_p` is the ordinary chart followed by `a ↦ a ⊗ 1`. -/
theorem extensionSplitting_projection_baseField (y : BaseField p ⊗[ℚ] A) :
    (extensionSplitting c (BaseField p) h).projection y =
      upperMatricesTensorOne ((chartSplitting c h).projection y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s a =>
    funext w
    ext k l
    change extensionChart c (BaseField p) (s ⊗ₜ[ℚ] a) w.1 k l =
      (chartEquiv c.charts (s ⊗ₜ[ℚ] a) w.1 k l) ⊗ₜ[BaseField p] (1 : BaseField p)
    rw [extensionChart_tmul]
    have hs : s ⊗ₜ[ℚ] a = algebraMap (BaseField p) (BaseField p ⊗[ℚ] A) s *
        ((1 : BaseField p) ⊗ₜ[ℚ] a) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hs, map_mul, Pi.mul_apply, chartEquiv_algebraMap, ← Algebra.smul_def, Matrix.smul_apply]
    exact tmul_eq_completionMap_smul_tmul_one w.1 _ s
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add]

/-- The trace pairing over `ℚ_p` in terms of the ordinary chart. -/
theorem chartTracePairing_baseField (z z' : (BaseField p ⊗[ℚ] A) × BaseField p) :
    chartTracePairing E K n p (BaseField p) ((extensionSplitting c (BaseField p) h).projection z.1, z.2)
        ((extensionSplitting c (BaseField p) h).projection z'.1, z'.2) =
      ∑ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
        Algebra.trace (BaseField p) (w.1.1.adicCompletion K)
          (Matrix.trace ((chartSplitting c h).projection z.1 w *
            (chartSplitting c h).projection z'.1 w)) + z.2 * z'.2 := by
  rw [chartTracePairing, extensionSplitting_projection_baseField,
    extensionSplitting_projection_baseField, ← map_mul, upperTrace_apply]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ M : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K),
      Matrix.trace (M.map (Algebra.TensorProduct.includeLeft (R := BaseField p)
        (S := BaseField p) (A := w.1.1.adicCompletion K) (B := BaseField p))) =
        Matrix.trace M ⊗ₜ[BaseField p] (1 : BaseField p) := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
      Algebra.TensorProduct.includeLeft_apply, TensorProduct.sum_tmul]
  change factorTrace (BaseField p) w.1 (Matrix.trace
    (((chartSplitting c h).projection z.1 w * (chartSplitting c h).projection z'.1 w).map
      (Algebra.TensorProduct.includeLeft (R := BaseField p) (S := BaseField p)
        (A := w.1.1.adicCompletion K) (B := BaseField p)))) = _
  rw [key, factorTrace_tmul, smul_eq_mul, mul_one]

end Chart

section Linearity

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {S}

theorem factorTrace_smul (w : FinitePlacesAbove K (rationalPrimePlace p)) (s : S)
    (y : w.1.adicCompletion K ⊗[BaseField p] S) :
    factorTrace S w (s • y) = s * factorTrace S w y := by
  induction y using TensorProduct.inductionOn with
  | tmul a t =>
    rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, factorTrace_tmul, factorTrace_tmul]
    exact (mul_smul_comm _ _ _).symm
  | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, mul_add]

theorem upperTrace_smul (s : S) (q : UpperExtensionMatrices E K n p S) :
    upperTrace E K n p S (s • q) = s * upperTrace E K n p S q := by
  rw [upperTrace_apply, upperTrace_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.smul_apply, Matrix.trace_smul, factorTrace_smul]

theorem chartTracePairing_smul_left (s : S) (v v' : UpperExtensionMatrices E K n p S × S) :
    chartTracePairing E K n p S (s • v) v' = s * chartTracePairing E K n p S v v' := by
  simp only [chartTracePairing, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, upperTrace_smul,
    smul_eq_mul, mul_add, mul_assoc]

theorem chartTracePairing_add_left (v₁ v₂ v' : UpperExtensionMatrices E K n p S × S) :
    chartTracePairing E K n p S (v₁ + v₂) v' =
      chartTracePairing E K n p S v₁ v' + chartTracePairing E K n p S v₂ v' := by
  simp only [chartTracePairing, Prod.fst_add, Prod.snd_add, add_mul, map_add]
  ring

variable (E K n p S) in
/-- The trace pairing as an `S`-bilinear form. -/
def chartTraceBilinForm : LinearMap.BilinForm S (UpperExtensionMatrices E K n p S × S) :=
  LinearMap.mk₂ S (chartTracePairing E K n p S)
    (fun v₁ v₂ v' => chartTracePairing_add_left v₁ v₂ v')
    (fun s v v' => by rw [chartTracePairing_smul_left, smul_eq_mul])
    (fun v v₁ v₂ => by
      rw [chartTracePairing_comm, chartTracePairing_add_left, chartTracePairing_comm,
        chartTracePairing_comm _ v₂])
    (fun s v v' => by
      rw [chartTracePairing_comm, chartTracePairing_smul_left, chartTracePairing_comm, smul_eq_mul])

theorem chartTraceBilinForm_apply (v v' : UpperExtensionMatrices E K n p S × S) :
    chartTraceBilinForm E K n p S v v' = chartTracePairing E K n p S v v' := rfl

end Linearity

section Transport

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A : Type*} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} (c : UnramifiedChart σ (rationalPrimePlace p) n)
variable (h : IsSplitAbovePrime E K p)
variable {S} [Algebra ℚ S] [IsScalarTower ℚ (BaseField p) S]
variable {T : Type uT} [CommRing T] [Algebra ℚ T] [Algebra (BaseField p) T]
  [IsScalarTower ℚ (BaseField p) T]

/-- The projection of the chart over `S` maps scalars of `S` to scalars. -/
theorem extensionSplitting_projection_algebraMap' (s : S) :
    (extensionSplitting c S h).projection (algebraMap S (S ⊗[ℚ] A) s) =
      algebraMap S (UpperExtensionMatrices E K n p S) s := by
  funext w
  ext k l
  change extensionChart c S (algebraMap S (S ⊗[ℚ] A) s) w.1 k l = _
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    extensionChart_tmul, ← Algebra.TensorProduct.one_def, map_one]
  rw [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
  simp only [Pi.one_apply, Matrix.one_apply]
  split_ifs
  · rfl
  · exact TensorProduct.zero_tmul _ _

variable (S) in
/-- The chart map `(Z, t) ↦ (π Z, t)` over `S`, as an `S`-linear map. -/
def extensionChartLinear :
    (S ⊗[ℚ] A) × S →ₗ[S] UpperExtensionMatrices E K n p S × S where
  toFun z := ((extensionSplitting c S h).projection z.1, z.2)
  map_add' z z' := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' s z := by
    have hπ := extensionSplitting_projection_algebraMap' (S := S) c h
    change ((extensionSplitting c S h).projection (s • z.1), s • z.2) =
      (s • (extensionSplitting c S h).projection z.1, s • z.2)
    rw [Algebra.smul_def s z.1, map_mul, hπ, ← Algebra.smul_def]

variable (S) in
/-- The trace pairing of chart images, as an `S`-bilinear form on `(S ⊗ A) × S`. -/
def chartTangentBilinForm : LinearMap.BilinForm S ((S ⊗[ℚ] A) × S) :=
  (chartTraceBilinForm E K n p S).compl₁₂ (extensionChartLinear S c h) (extensionChartLinear S c h)

theorem chartTangentBilinForm_apply (z z' : (S ⊗[ℚ] A) × S) :
    chartTangentBilinForm S c h z z' =
      chartTracePairing E K n p S ((extensionSplitting c S h).projection z.1, z.2)
        ((extensionSplitting c S h).projection z'.1, z'.2) := rfl

/-- **Gram determinants of transported tangent vectors.** Let `e : S → T`, `g` a unit of `T ⊗ A`,
`b` a family in `(S ⊗ A) × S` and `x` a family in `(T ⊗ A) × T` with
`(g⁻¹ e(b i).1 g, e (b i).2) = ∑ k, M k i • x k`. Then `e` of the Gram determinant of `b` is
`(det M)²` times the Gram determinant of `x`. -/
theorem map_det_gram_of_transport (e : S →ₐ[BaseField p] T) (g : (T ⊗[ℚ] A)ˣ) {d : ℕ}
    (b : Fin d → (S ⊗[ℚ] A) × S) (x : Fin d → (T ⊗[ℚ] A) × T) (M : Matrix (Fin d) (Fin d) T)
    (hM : ∀ i, ((↑g⁻¹ * AlgebraInvolution.changeCoefficients (e.restrictScalars ℚ) (b i).1 * ↑g,
      e (b i).2) : (T ⊗[ℚ] A) × T) = ∑ k, M k i • x k) :
    e (Matrix.of fun i j => chartTangentBilinForm S c h (b i) (b j)).det =
      M.det ^ 2 * (Matrix.of fun i j => chartTangentBilinForm T c h (x i) (x j)).det := by
  rw [← det_gram_sum_smul]
  have hmat : (Matrix.of fun i j => chartTangentBilinForm T c h (∑ k, M k i • x k)
      (∑ l, M l j • x l)) =
      (Matrix.of fun i j => chartTangentBilinForm S c h (b i) (b j)).map e := by
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← hM, ← hM,
      chartTangentBilinForm_apply, chartTangentBilinForm_apply]
    exact chartTracePairing_transport c h e g (b i) (b j)
  rw [hmat]
  exact RingHom.map_det (e : S →+* T) _

end Transport

section Associated

variable {A : Type w} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {c : UnramifiedChart σ (rationalPrimePlace p) n}
variable {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

open TraceFormula

local instance geometricBaseAlgebra' : Algebra (BaseField p) (PadicAlgCl p) :=
  (baseEmbedding p).toRingHom.toAlgebra

local instance padicFieldCharZero'' (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInst'' (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInst'' (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

local instance geometricScalarTower : IsScalarTower ℚ (BaseField p) (PadicAlgCl p) :=
  IsScalarTower.of_algebraMap_eq fun r => ((baseEmbedding p).commutes r).symm.trans rfl

/-- **Equal Gram determinants from one tangent volume.** Let `mx` and `md` be Haar measures on
the centralizer of `x ∈ G(ℚ_p)` and on the Frobenius twisted centralizer of `δ ∈ G(L)` that are
normalized by the same tangent volume `V`. Then there are tangent bases `bx` and `bδ` of the two
centralizers whose Cayley boxes have the measures `V.scale · p^{-m·dim}` at all high levels and
whose trace-pairing Gram determinants agree in `ℚ̄_p`. -/
theorem exists_tangentBases_gram_eq (h : IsSplitAbovePrime E K p)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) {gamma : LocalPoints σ (rationalPrimePlace p)}
    (V : CentralizerTangentVolume gamma) {x : LocalPoints σ (rationalPrimePlace p)}
    {δ : D.ExtensionPoints}
    {mx : MeasureTheory.Measure (twistedCentralizer (MonoidHom.id _) x)}
    {md : letI := D.extension.localData.topology
      MeasureTheory.Measure (twistedCentralizer D.twist δ)}
    (hmx : V.AssociatedOrdinaryHaar x mx) (hmd : V.AssociatedTwistedHaar D δ md) :
    ∃ bx : Fin V.dimension → (BaseField p ⊗[ℚ] A) × BaseField p,
      IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x bx ∧
    ∃ bδ : Fin V.dimension → (D.extension.field.Carrier ⊗[ℚ] A) × D.extension.field.Carrier,
      IsCentralizerTangentBasis (p := p) (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ bδ ∧
      (∃ m₀ : ℕ, ∀ m ≥ m₀, mx (cayleyBox (p := p) (MonoidHom.id _) x bx m) =
        (V.scale : ENNReal) * (p : ENNReal)⁻¹ ^ (m * V.dimension)) ∧
      (∃ m₀ : ℕ, ∀ m ≥ m₀, md (cayleyBox (p := p) D.twist δ bδ m) =
        (V.scale : ENNReal) * (p : ENNReal)⁻¹ ^ (m * V.dimension)) ∧
      baseEmbedding p (Matrix.of fun i j =>
          chartTangentBilinForm (BaseField p) c h (bx i) (bx j)).det =
        extensionAlgHom D (Matrix.of fun i j =>
          chartTangentBilinForm D.extension.field.Carrier c h (bδ i) (bδ j)).det := by
  obtain ⟨-, -, gx, -, bx, hbx, ⟨Mx, hMx, hbxM⟩, mx₀, hmx₀⟩ := hmx
  obtain ⟨-, -, gδ, -, bδ, hbδ, ⟨Mδ, hMδ, hbδM⟩, md₀, hmd₀⟩ := hmd
  refine ⟨bx, hbx, bδ, hbδ, ⟨mx₀, hmx₀⟩, ⟨md₀, hmd₀⟩, ?_⟩
  set y : Fin V.dimension → (PadicAlgCl p ⊗[ℚ] A) × PadicAlgCl p := fun k =>
    transportTangent (baseEmbedding p) (1 : GeometricPoints σ p) (V.basis k)
  have h1 := map_det_gram_of_transport c h (Algebra.ofId (BaseField p) (PadicAlgCl p)) gx.1.1
    bx y Mx (fun i => hbxM i)
  have h2 := map_det_gram_of_transport c h (extensionAlgHom D) gδ.1.1 bδ y Mδ (fun i => hbδM i)
  rw [hMx, one_pow, one_mul] at h1
  rw [hMδ, one_pow, one_mul] at h2
  exact h1.trans h2.symm

end Associated

end Langlands.Shimura.KottwitzLocal
