import Langlands.Shimura.Unitary.KottwitzSplitChartPoints
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The group of a split chart over an extension of `ℚ_p`

For a commutative `ℚ_p`-algebra `S`, the chart of an unramified chart `c` extends to
`S ⊗[ℚ] A ≃ Π_{w ∣ p} M_n(K_w ⊗[ℚ_p] S)` (`extensionChart`), naturally in `S`. When every
place of `E` above `p` splits in `K`, the upper idempotent of the chart splits the involution
over `S` as well, and the group of the chart over `S` is
`Π_{w upper} GL_n(K_w ⊗[ℚ_p] S) × Sˣ` (`extensionPointsEquiv`). See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uS uT

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality

section MatrixCoefficients

variable {m : Type*} [Fintype m] [DecidableEq m]
variable (k : Type*) [CommRing k] (D : Type*) [Ring D] [Algebra k D]
variable (R : Type*) [CommRing R] [Algebra k R]

/-- Moving a commutative scalar extension inside a matrix algebra:
`R ⊗[k] M_m(D) ≃ M_m(R ⊗[k] D)`. -/
def tensorMatrixEquiv : R ⊗[k] Matrix m m D ≃ₐ[k] Matrix m m (R ⊗[k] D) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R)
    (matrixEquivTensor m k D)).trans
    ((Algebra.TensorProduct.assoc k k k R D (Matrix m m k)).symm.trans
      (matrixEquivTensor m k (R ⊗[k] D)).symm)

theorem tensorMatrixEquiv_tmul_single (r : R) (a : D) (i j : m) :
    tensorMatrixEquiv k D R (r ⊗ₜ[k] Matrix.single i j a) =
      Matrix.single i j (r ⊗ₜ[k] a) := by
  simp [tensorMatrixEquiv, Matrix.map_single, Matrix.smul_single]

theorem tensorMatrixEquiv_tmul (r : R) (M : Matrix m m D) (i j : m) :
    tensorMatrixEquiv k D R (r ⊗ₜ[k] M) i j = r ⊗ₜ[k] M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp [TensorProduct.tmul_sum, tensorMatrixEquiv_tmul_single, Matrix.sum_apply,
    Matrix.single_apply, ite_and]

end MatrixCoefficients

section Chart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n)

/-- The chart as an isomorphism of algebras over `ℚ_p`, which acts on each completion
`K_w` through the completion embedding. -/
def chartAlgEquiv :
    BaseField p ⊗[ℚ] A ≃ₐ[BaseField p] MatrixProduct K (rationalPrimePlace p) n :=
  AlgEquiv.ofRingEquiv (f := chartEquiv c.charts) fun s => by
    funext w
    rw [chartEquiv_algebraMap]
    rfl

omit [IsScalarTower E K A] in
theorem chartAlgEquiv_apply (x : BaseField p ⊗[ℚ] A) :
    chartAlgEquiv c x = chartEquiv c.charts x :=
  rfl

variable (S : Type uS) [CommRing S] [Algebra ℚ S] [Algebra (BaseField p) S]
  [IsScalarTower ℚ (BaseField p) S]

/-- Scalar extension in two steps: `S ⊗[ℚ] A ≃ S ⊗[ℚ_p] (ℚ_p ⊗[ℚ] A)`. -/
def extensionTowerEquiv : S ⊗[ℚ] A ≃ₐ[S] S ⊗[BaseField p] (BaseField p ⊗[ℚ] A) :=
  AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ (BaseField p) S S A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by
      simp [Algebra.TensorProduct.tmul_mul_tmul]))

variable (n p) in
/-- The matrix algebras `M_n(K_w ⊗[ℚ_p] S)` at the places `w` above `p`. -/
abbrev ExtensionMatrixProduct :=
  ∀ w : FinitePlacesAbove K (rationalPrimePlace p),
    Matrix (Fin n) (Fin n) (w.1.adicCompletion K ⊗[BaseField p] S)

open Classical in
/-- The chart over a commutative `ℚ_p`-algebra `S`:
`S ⊗[ℚ] A ≃ Π_{w ∣ p} M_n(K_w ⊗[ℚ_p] S)`. -/
def extensionChart : S ⊗[ℚ] A ≃+* ExtensionMatrixProduct (K := K) n p S :=
  (extensionTowerEquiv (p := p) (A := A) S).toRingEquiv.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[BaseField p] S)
      (chartAlgEquiv c)).toRingEquiv.trans
      ((Algebra.TensorProduct.piRight (BaseField p) (BaseField p) S
        (fun w : FinitePlacesAbove K (rationalPrimePlace p) =>
          Matrix (Fin n) (Fin n) (w.1.adicCompletion K))).toRingEquiv.trans
        (RingEquiv.piCongrRight fun w =>
          (tensorMatrixEquiv (m := Fin n) (BaseField p) (w.1.adicCompletion K) S).toRingEquiv.trans
            (Algebra.TensorProduct.comm (BaseField p) S
              (w.1.adicCompletion K)).toRingEquiv.mapMatrix)))

omit [IsScalarTower E K A] in
theorem extensionChart_tmul (s : S) (a : A) (w : FinitePlacesAbove K (rationalPrimePlace p))
    (k l : Fin n) :
    extensionChart c S (s ⊗ₜ[ℚ] a) w k l =
      chartEquiv c.charts ((1 : BaseField p) ⊗ₜ[ℚ] a) w k l ⊗ₜ[BaseField p] s := by
  change Algebra.TensorProduct.comm (BaseField p) S (w.1.adicCompletion K)
    (tensorMatrixEquiv (m := Fin n) (BaseField p) (w.1.adicCompletion K) S
      (s ⊗ₜ[BaseField p] chartEquiv c.charts ((1 : BaseField p) ⊗ₜ[ℚ] a) w) k l) = _
  rw [tensorMatrixEquiv_tmul, Algebra.TensorProduct.comm_tmul]

omit [IsScalarTower E K A] in
/-- The chart over `S` is natural in `S`. -/
theorem extensionChart_changeCoefficients {T : Type uT} [CommRing T] [Algebra ℚ T]
    [Algebra (BaseField p) T] [IsScalarTower ℚ (BaseField p) T] (f : S →ₐ[BaseField p] T)
    (x : S ⊗[ℚ] A) (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    extensionChart c T (AlgebraInvolution.changeCoefficients (f.restrictScalars ℚ) x) w =
      (extensionChart c S x w).map
        (Algebra.TensorProduct.map (AlgHom.id (BaseField p) (w.1.adicCompletion K)) f) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    ext k l
    rw [AlgebraInvolution.changeCoefficients_tmul, Matrix.map_apply, extensionChart_tmul,
      extensionChart_tmul]
    simp
  | add x y hx hy =>
    ext k l
    simp only [map_add, Pi.add_apply, Matrix.add_apply, Matrix.map_apply] at hx hy ⊢
    rw [congrFun (congrFun hx k) l, congrFun (congrFun hy k) l]
    simp

omit [IsScalarTower E K A] in
/-- On points coming from `ℚ_p`, the chart over `S` is the chart over `ℚ_p`. -/
theorem extensionChart_baseChange (x : BaseField p ⊗[ℚ] A)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (k l : Fin n) :
    extensionChart c S
        (AlgebraInvolution.changeCoefficients (IsScalarTower.toAlgHom ℚ (BaseField p) S) x)
        w k l =
      chartEquiv c.charts x w k l ⊗ₜ[BaseField p] (1 : S) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [AlgebraInvolution.changeCoefficients_tmul, extensionChart_tmul,
      IsScalarTower.coe_toAlgHom', Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    congr 1
    have hs : s ⊗ₜ[ℚ] a = algebraMap (BaseField p) (BaseField p ⊗[ℚ] A) s *
        ((1 : BaseField p) ⊗ₜ[ℚ] a) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hs, map_mul, Pi.mul_apply, chartEquiv_algebraMap, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, Matrix.add_apply, hx, hy, map_add, Pi.add_apply,
      Matrix.add_apply, TensorProduct.add_tmul]

end Chart

section Indicator

variable {ι : Type*} (P : ι → Prop) [DecidablePred P] (R : ι → Type*) [∀ i, Ring (R i)]

/-- The central idempotent of a product of rings that is `1` exactly on the factors
satisfying `P`. -/
def piIndicator : ∀ i, R i := fun i => if P i then 1 else 0

/-- Extension by zero from the factors satisfying `P`. -/
def piExtend (y : ∀ i : {i // P i}, R i) : ∀ i, R i :=
  fun i => if h : P i then y ⟨i, h⟩ else 0

/-- Restriction to the factors satisfying `P`. -/
def piRestrict : (∀ i, R i) →+* ∀ i : {i // P i}, R i :=
  RingHom.pi fun i => Pi.evalRingHom R i.1

variable {P R}

theorem piExtend_mul (y z : ∀ i : {i // P i}, R i) :
    piExtend P R (y * z) = piExtend P R y * piExtend P R z := by
  funext i
  simp only [piExtend, Pi.mul_apply]
  split_ifs <;> simp

theorem piRestrict_piExtend (y : ∀ i : {i // P i}, R i) :
    piRestrict P R (piExtend P R y) = y := by
  funext i
  simp [piRestrict, piExtend, i.2, RingHom.pi_apply, Pi.evalRingHom_apply]

theorem piExtend_piRestrict (x : ∀ i, R i) :
    piExtend P R (piRestrict P R x) = piIndicator P R * x := by
  funext i
  simp only [piExtend, piRestrict, piIndicator, Pi.mul_apply]
  split_ifs <;> simp [RingHom.pi_apply, Pi.evalRingHom_apply]

theorem piIndicator_mul_self : piIndicator P R * piIndicator P R = piIndicator P R := by
  funext i
  simp only [piIndicator, Pi.mul_apply]
  split_ifs <;> simp

theorem piIndicator_mul_comm (x : ∀ i, R i) : piIndicator P R * x = x * piIndicator P R := by
  funext i
  simp only [piIndicator, Pi.mul_apply]
  split_ifs <;> simp

end Indicator

section Splitting

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n)
variable (S : Type uS) [CommRing S] [Algebra ℚ S] [Algebra (BaseField p) S]
  [IsScalarTower ℚ (BaseField p) S]

variable (E K n p) in
/-- The matrix algebras `M_n(K_w ⊗[ℚ_p] S)` at the upper places `w`. -/
abbrev UpperExtensionMatrices :=
  ∀ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
    Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] S)

omit [IsScalarTower E K A] in
/-- The chart over `S` sends the scalar extension of the upper idempotent to the upper
indicator. -/
theorem extensionChart_upperIdempotent :
    extensionChart c S (AlgebraInvolution.changeCoefficients
        (IsScalarTower.toAlgHom ℚ (BaseField p) S)
        ((chartEquiv c.charts).symm (upperIndicator E))) =
      piIndicator (IsUpperPlace (K := K) (p := p) E) _ := by
  funext w
  ext k l
  rw [extensionChart_baseChange, RingEquiv.apply_symm_apply]
  simp only [upperIndicator, piIndicator]
  split_ifs
  · by_cases hkl : k = l
    · subst hkl
      simp [Algebra.TensorProduct.one_def]
    · simp [hkl]
  · simp

/-- The splitting of the similitudes over `S` by the scalar extension of the upper
idempotent. -/
def extensionSplitting (h : IsSplitAbovePrime E K p) :
    AlgebraInvolution.CentralExchangeSplitting
      (σ.rationalInvolution.baseChange S) (UpperExtensionMatrices E K n p S) where
  idempotent := AlgebraInvolution.changeCoefficients (IsScalarTower.toAlgHom ℚ (BaseField p) S)
    (chartSplitting c h).idempotent
  idempotent_mul_self := by
    apply (extensionChart c S).injective
    have he : extensionChart c S (AlgebraInvolution.changeCoefficients
        (IsScalarTower.toAlgHom ℚ (BaseField p) S) (chartSplitting c h).idempotent) =
        piIndicator (IsUpperPlace (K := K) (p := p) E) _ :=
      extensionChart_upperIdempotent c S
    rw [map_mul, he, piIndicator_mul_self]
  idempotent_mul_comm x := by
    apply (extensionChart c S).injective
    have he : extensionChart c S (AlgebraInvolution.changeCoefficients
        (IsScalarTower.toAlgHom ℚ (BaseField p) S) (chartSplitting c h).idempotent) =
        piIndicator (IsUpperPlace (K := K) (p := p) E) _ :=
      extensionChart_upperIdempotent c S
    rw [map_mul, map_mul, he, piIndicator_mul_comm]
  involution_idempotent := by
    rw [← AlgebraInvolution.changeCoefficients_involution,
      (chartSplitting c h).involution_idempotent, map_sub, map_one]
  projection := (piRestrict _ _).comp (extensionChart c S).toRingHom
  lift y := (extensionChart c S).symm (piExtend _ _ y)
  lift_mul y z := by rw [piExtend_mul, map_mul]
  projection_lift y := by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, piRestrict_piExtend]
  lift_projection x := by
    apply (extensionChart c S).injective
    have he : extensionChart c S (AlgebraInvolution.changeCoefficients
        (IsScalarTower.toAlgHom ℚ (BaseField p) S) (chartSplitting c h).idempotent) =
        piIndicator (IsUpperPlace (K := K) (p := p) E) _ :=
      extensionChart_upperIdempotent c S
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, piExtend_piRestrict, map_mul, he]

/-- At a split prime the group of the chart over `S` is
`Π_{w upper} GL_n(K_w ⊗[ℚ_p] S) × Sˣ`. -/
def extensionPointsEquiv (h : IsSplitAbovePrime E K p) :
    σ.rationalInvolution.Points S ≃* (UpperExtensionMatrices E K n p S)ˣ × Sˣ :=
  (extensionSplitting c S h).similitudesEquiv

omit [IsScalarTower E K A] in
theorem extensionPointsEquiv_fst_val (h : IsSplitAbovePrime E K p)
    (g : σ.rationalInvolution.Points S)
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}) :
    ((extensionPointsEquiv c S h g).1 : UpperExtensionMatrices E K n p S) w =
      extensionChart c S (g.1.1 : S ⊗[ℚ] A) w.1 :=
  rfl

omit [IsScalarTower E K A] in
theorem extensionPointsEquiv_snd (h : IsSplitAbovePrime E K p)
    (g : σ.rationalInvolution.Points S) :
    (extensionPointsEquiv c S h g).2 = g.1.2 :=
  rfl

omit [IsScalarTower E K A] in
/-- The splitting over `S` is natural in `S`: coefficient change acts entrywise on the
matrix components. -/
theorem extensionPointsEquiv_pointsMap_fst {T : Type uT} [CommRing T] [Algebra ℚ T]
    [Algebra (BaseField p) T] [IsScalarTower ℚ (BaseField p) T] (h : IsSplitAbovePrime E K p)
    (f : S →ₐ[BaseField p] T) (g : σ.rationalInvolution.Points S)
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}) :
    ((extensionPointsEquiv c T h
        (σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) g)).1 :
          UpperExtensionMatrices E K n p T) w =
      (((extensionPointsEquiv c S h g).1 : UpperExtensionMatrices E K n p S) w).map
        (Algebra.TensorProduct.map (AlgHom.id (BaseField p) (w.1.1.adicCompletion K)) f) := by
  rw [extensionPointsEquiv_fst_val, extensionPointsEquiv_fst_val]
  exact extensionChart_changeCoefficients c S f _ w.1

omit [IsScalarTower E K A] in
theorem extensionPointsEquiv_pointsMap_snd {T : Type uT} [CommRing T] [Algebra ℚ T]
    [Algebra (BaseField p) T] [IsScalarTower ℚ (BaseField p) T] (h : IsSplitAbovePrime E K p)
    (f : S →ₐ[BaseField p] T) (g : σ.rationalInvolution.Points S) :
    ((extensionPointsEquiv c T h
        (σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) g)).2 : T) =
      f ((extensionPointsEquiv c S h g).2 : S) :=
  rfl

end Splitting

end Langlands.Shimura.KottwitzLocal
