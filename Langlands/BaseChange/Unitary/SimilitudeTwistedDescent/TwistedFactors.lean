import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedDeterminants
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingLayerSplitting
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingJacobian
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalJacobian
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.LayerSplitting

/-! # The twisted Jacobian and the modulus of a norm

Let `D` be an unramified similitude datum over `F` and `P` a standard Levi shape of its base
model, with scalar extension `PL`. Let `x` be an element of the upper standard Levi whose ordered
norm is conjugate, by a block-diagonal unit, to the base change of an element `γ` of the base
standard Levi. This module identifies two factors over `L` with factors over `F`:

- `ringLayerModulus_eq_layerModulus`: the product over the layers of `|det_F Ad(x)|` equals the
  product over the layers of `|det_F Ad(γ)|`;
- `prod_det_id_sub_twistedLayerMap_eq`: the product over the layers of `|det_F(1 - Φ)|`, with
  `Φ = Ad(x⁻¹) ∘ θ⁻¹`, equals the radical Jacobian of `γ`.

The squares of both sides are determinants on the strictly upper blocks, which
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedDeterminants` compares. -/

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

/-- Restricting scalars preserves complementary submodules. -/
theorem isCompl_restrictScalars {k S V : Type*} [Semiring k] [Semiring S] [AddCommMonoid V]
    [Module k V] [Module S V] [SMul k S] [IsScalarTower k S V] {p q : Submodule S V}
    (h : IsCompl p q) : IsCompl (p.restrictScalars k) (q.restrictScalars k) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun x hx hx' => Submodule.disjoint_def.mp h.disjoint x hx hx'
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x ∈ p ⊔ q := h.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, rfl⟩

namespace SimilitudeModel

/-! ### Squares of layer products over a commutative ring -/

section Ring

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel.{u, v} S n)
  (P : StandardLeviShape C.unitary) [Invertible (2 : S)] (e : C.Mˣ)
  (he : C.unitary.coefficientConjugation (e : C.M) = -e)
  (k : Type*) [Field k] [Algebra k S] [Module k C.unitary.R] [IsScalarTower k S C.unitary.R]
  [FiniteDimensional k C.unitary.R]

omit [Invertible (2 : S)] [FiniteDimensional k C.unitary.R] in
theorem ringUpperProj_restrictScalars_of_mem {X : C.unitary.R}
    (hX : X ∈ (C.ringUpperBlocks P 0).restrictScalars k) :
    (C.ringUpperProj P).restrictScalars k X = X := by
  rw [LinearMap.restrictScalars_apply]
  exact C.ringSupportProj_of_mem hX

omit [Invertible (2 : S)] [FiniteDimensional k C.unitary.R] in
theorem ringUpperProj_restrictScalars_of_mem_compl {X : C.unitary.R}
    (hX : X ∈ (C.ringNonUpperBlocks P).restrictScalars k) :
    (C.ringUpperProj P).restrictScalars k X = 0 := by
  rw [LinearMap.restrictScalars_apply]
  exact C.ringSupportProj_of_mem_compl hX

include he in
/-- The determinant of `f ∘ π + (1 - π)` is the square of the product over the layers of the
determinants of `f` on the skew-adjoint layers. -/
theorem det_comp_ringUpperProj_add_eq_prod_sq (f : C.unitary.R →ₗ[k] C.unitary.R)
    (hcomm : ∀ Y, f (C.ringCoeffMatrix e * Y) = C.ringCoeffMatrix e * f Y)
    (hupper : ∀ r, ∀ Y ∈ (C.ringUpperBlocks P r).restrictScalars k,
      f Y ∈ (C.ringUpperBlocks P r).restrictScalars k)
    (hlayer : ∀ r, ∀ Y ∈ (C.ringLayerBlocks P r).restrictScalars k,
      f Y ∈ (C.ringLayerBlocks P r).restrictScalars k)
    (hskew : ∀ r, ∀ Y ∈ (C.ringSkewLayer P r).restrictScalars k,
      f Y ∈ (C.ringSkewLayer P r).restrictScalars k) :
    LinearMap.det (f ∘ₗ (C.ringUpperProj P).restrictScalars k +
        (LinearMap.id - (C.ringUpperProj P).restrictScalars k)) =
      (∏ r ∈ Finset.range n, LinearMap.det (f.restrict (hskew r))) ^ 2 := by
  rw [det_comp_proj_add_eq (isCompl_restrictScalars (C.isCompl_ringUpperBlocks P)) _ f
    (fun _ hX => C.ringUpperProj_restrictScalars_of_mem P k hX)
    (fun _ hX => C.ringUpperProj_restrictScalars_of_mem_compl P k hX) (hupper 0),
    C.det_restrict_ringUpperBlocks P k f hupper hlayer 0, ← Finset.range_eq_Ico,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun r _ =>
    C.det_restrict_ringLayerBlocks P e he k r f hcomm (hskew r) (hlayer r)

include he in
/-- The determinant of `1 - f ∘ π` is the square of the product over the layers of the
determinants of `1 - f` on the skew-adjoint layers. -/
theorem det_id_sub_comp_ringUpperProj_eq_prod_sq (f : C.unitary.R →ₗ[k] C.unitary.R)
    (hcomm : ∀ Y, f (C.ringCoeffMatrix e * Y) = C.ringCoeffMatrix e * f Y)
    (hupper : ∀ r, ∀ Y ∈ (C.ringUpperBlocks P r).restrictScalars k,
      f Y ∈ (C.ringUpperBlocks P r).restrictScalars k)
    (hlayer : ∀ r, ∀ Y ∈ (C.ringLayerBlocks P r).restrictScalars k,
      f Y ∈ (C.ringLayerBlocks P r).restrictScalars k)
    (hskew : ∀ r, ∀ Y ∈ (C.ringSkewLayer P r).restrictScalars k,
      f Y ∈ (C.ringSkewLayer P r).restrictScalars k) :
    LinearMap.det (LinearMap.id - f ∘ₗ (C.ringUpperProj P).restrictScalars k) =
      (∏ r ∈ Finset.range n, LinearMap.det (LinearMap.id - f.restrict (hskew r))) ^ 2 := by
  have hsub : ∀ p : Submodule k C.unitary.R, (∀ Y ∈ p, f Y ∈ p) →
      ∀ Y ∈ p, (LinearMap.id - f : C.unitary.R →ₗ[k] C.unitary.R) Y ∈ p :=
    fun p hp Y hY => p.sub_mem hY (hp Y hY)
  have hcomm' : ∀ Y, (LinearMap.id - f : C.unitary.R →ₗ[k] C.unitary.R)
      (C.ringCoeffMatrix e * Y) =
      C.ringCoeffMatrix e * (LinearMap.id - f : C.unitary.R →ₗ[k] C.unitary.R) Y := fun Y => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hcomm, LinearMap.id_apply, LinearMap.id_apply,
      mul_sub]
  rw [det_id_sub_comp_proj_eq (isCompl_restrictScalars (C.isCompl_ringUpperBlocks P)) _ f
    (fun _ hX => C.ringUpperProj_restrictScalars_of_mem P k hX)
    (fun _ hX => C.ringUpperProj_restrictScalars_of_mem_compl P k hX) (hupper 0)
    (hsub _ (hupper 0)),
    C.det_restrict_ringUpperBlocks P k (LinearMap.id - f) (fun r => hsub _ (hupper r))
      (fun r => hsub _ (hlayer r)) 0, ← Finset.range_eq_Ico, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [C.det_restrict_ringLayerBlocks P e he k r (LinearMap.id - f) hcomm' (hsub _ (hskew r))
    (hsub _ (hlayer r))]
  rfl

end Ring

/-! ### Squares of layer products over the base field -/

section Field

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n) (P : StandardLeviShape C.unitary) (e : C.Mˣ)
  (he : C.unitary.coefficientConjugation (e : C.M) = -e) [FiniteDimensional F C.unitary.R]

omit [CharZero F] [FiniteDimensional F C.unitary.R] in
theorem isCompl_upperBlocks_ringNonUpperBlocks :
    IsCompl (C.upperBlocks P 0) (C.ringNonUpperBlocks P) :=
  C.isCompl_ringUpperBlocks P

include he in
theorem det_comp_upperProj_add_eq_prod_sq (f : C.unitary.R →ₗ[F] C.unitary.R)
    (hcomm : ∀ Y, f (C.coeffMatrix e * Y) = C.coeffMatrix e * f Y)
    (hupper : ∀ r, ∀ Y ∈ C.upperBlocks P r, f Y ∈ C.upperBlocks P r)
    (hlayer : ∀ r, ∀ Y ∈ C.layerBlocks P r, f Y ∈ C.layerBlocks P r)
    (hskew : ∀ r, ∀ Y ∈ C.skewLayer P r, f Y ∈ C.skewLayer P r) :
    LinearMap.det (f ∘ₗ C.ringUpperProj P + (LinearMap.id - C.ringUpperProj P)) =
      (∏ r ∈ Finset.range n, LinearMap.det (f.restrict (hskew r))) ^ 2 := by
  rw [det_comp_proj_add_eq (C.isCompl_upperBlocks_ringNonUpperBlocks P) _ f
    (fun _ hX => C.ringSupportProj_of_mem hX) (fun _ hX => C.ringSupportProj_of_mem_compl hX)
    (hupper 0), C.det_restrict_upperBlocks P f hupper hlayer 0, ← Finset.range_eq_Ico,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun r _ =>
    C.det_restrict_layerBlocks P e he r f hcomm (hskew r) (hlayer r)

include he in
theorem det_id_sub_comp_upperProj_eq_prod_sq (f : C.unitary.R →ₗ[F] C.unitary.R)
    (hcomm : ∀ Y, f (C.coeffMatrix e * Y) = C.coeffMatrix e * f Y)
    (hupper : ∀ r, ∀ Y ∈ C.upperBlocks P r, f Y ∈ C.upperBlocks P r)
    (hlayer : ∀ r, ∀ Y ∈ C.layerBlocks P r, f Y ∈ C.layerBlocks P r)
    (hskew : ∀ r, ∀ Y ∈ C.skewLayer P r, f Y ∈ C.skewLayer P r) :
    LinearMap.det (LinearMap.id - f ∘ₗ C.ringUpperProj P) =
      (∏ r ∈ Finset.range n, LinearMap.det (LinearMap.id - f.restrict (hskew r))) ^ 2 := by
  have hsub : ∀ p : Submodule F C.unitary.R, (∀ Y ∈ p, f Y ∈ p) →
      ∀ Y ∈ p, (LinearMap.id - f : C.unitary.R →ₗ[F] C.unitary.R) Y ∈ p :=
    fun p hp Y hY => p.sub_mem hY (hp Y hY)
  have hcomm' : ∀ Y, (LinearMap.id - f : C.unitary.R →ₗ[F] C.unitary.R)
      (C.coeffMatrix e * Y) =
      C.coeffMatrix e * (LinearMap.id - f : C.unitary.R →ₗ[F] C.unitary.R) Y := fun Y => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hcomm, LinearMap.id_apply, LinearMap.id_apply,
      mul_sub]
  rw [det_id_sub_comp_proj_eq (C.isCompl_upperBlocks_ringNonUpperBlocks P) _ f
    (fun _ hX => C.ringSupportProj_of_mem hX) (fun _ hX => C.ringSupportProj_of_mem_compl hX)
    (hupper 0) (hsub _ (hupper 0)),
    C.det_restrict_upperBlocks P (LinearMap.id - f) (fun r => hsub _ (hupper r))
      (fun r => hsub _ (hlayer r)) 0, ← Finset.range_eq_Ico, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [C.det_restrict_layerBlocks P e he r (LinearMap.id - f) hcomm' (hsub _ (hskew r))
    (hsub _ (hlayer r))]
  rfl

omit [CharZero F] [FiniteDimensional F C.unitary.R] in
theorem conjLinear_coeffMatrix_mul (g : C.H) (m : C.M) (Y : C.unitary.R) :
    C.conjLinear g (C.coeffMatrix m * Y) = C.coeffMatrix m * C.conjLinear g Y := by
  rw [C.conjLinear_apply, C.conjLinear_apply, ← mul_assoc g.val,
    ← C.coeffMatrix_commute m g.val]
  simp only [mul_assoc]

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- The square of the layer modulus of a standard Levi element is the absolute value of the
determinant of `Ad(γ) ∘ π + (1 - π)`. -/
theorem layerModulus_sq (hne : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a)
    (γ : C.standardLevi P) :
    C.layerModulus P γ ^ 2 =
      residueAbsoluteNNReal F (LinearMap.det (C.ringUpperConjExtend P (C.matrixUnit γ.val))) := by
  obtain ⟨e, he⟩ := C.exists_skew_unit hne
  have hd := C.matrixUnit_mem_diagBlocks P γ.property
  have hd' := C.matrixUnit_inv_mem_diagBlocks P γ.property
  have h := C.det_comp_upperProj_add_eq_prod_sq P e he (C.conjLinear (C.matrixUnit γ.val))
    (fun Y => C.conjLinear_coeffMatrix_mul _ _ Y)
    (fun _ _ hY => C.conjLinear_mem_blockSupport P hd hd' hY)
    (fun _ _ hY => C.conjLinear_mem_blockSupport P hd hd' hY)
    (fun r _ hY => C.conjLinear_mem_skewLayer P γ.property r hY)
  change _ = residueAbsoluteNNReal F (LinearMap.det (C.conjLinear (C.matrixUnit γ.val) ∘ₗ
    C.ringUpperProj P + (LinearMap.id - C.ringUpperProj P)))
  rw [h, map_pow, map_prod, layerModulus]
  rfl

/-- The square of the radical Jacobian of a standard Levi element is the absolute value of the
determinant of `1 - Ad(γ⁻¹) ∘ π`. -/
theorem radicalJacobian_sq (hne : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a)
    (γ : C.standardLevi P) :
    C.radicalJacobian P γ ^ 2 = residueAbsoluteNNReal F (LinearMap.det
      (LinearMap.id - C.ringConjLinear (C.matrixUnit γ.val)⁻¹ ∘ₗ C.ringUpperProj P)) := by
  obtain ⟨e, he⟩ := C.exists_skew_unit hne
  have hinv : (C.matrixUnit γ.val)⁻¹ = C.matrixUnit (γ⁻¹).val := (map_inv _ _).symm
  have hd := C.matrixUnit_mem_diagBlocks P (γ⁻¹).property
  have hd' := C.matrixUnit_inv_mem_diagBlocks P (γ⁻¹).property
  have h := C.det_id_sub_comp_upperProj_eq_prod_sq P e he (C.conjLinear (C.matrixUnit (γ⁻¹).val))
    (fun Y => C.conjLinear_coeffMatrix_mul _ _ Y)
    (fun _ _ hY => C.conjLinear_mem_blockSupport P hd hd' hY)
    (fun _ _ hY => C.conjLinear_mem_blockSupport P hd hd' hY)
    (fun r _ hY => C.conjLinear_mem_skewLayer P (γ⁻¹).property r hY)
  rw [hinv]
  change _ = residueAbsoluteNNReal F (LinearMap.det (LinearMap.id -
    C.conjLinear (C.matrixUnit (γ⁻¹).val) ∘ₗ C.ringUpperProj P))
  rw [h, map_pow, map_prod, radicalJacobian]
  rfl

end Field

end SimilitudeModel

/-! ### The twisted layer map -/

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

attribute [local instance] upperMatrixModule upperMatrix_isScalarTower finiteDimensional_baseMatrix
  free_upperMatrix finite_upperMatrix finiteDimensional_upperMatrix

theorem matrixAction_adjoint (X : D.upper.unitary.R) :
    D.matrixAction (D.upper.adjoint X) = D.upper.adjoint (D.matrixAction X) :=
  D.upper.map_adjoint D.upper D.coefficientAction.toRingHom D.coefficientAction_conj X

theorem matrixAction_symm_adjoint (X : D.upper.unitary.R) :
    D.matrixAction.symm (D.upper.adjoint X) = D.upper.adjoint (D.matrixAction.symm X) := by
  apply D.matrixAction.injective
  rw [RingEquiv.apply_symm_apply, matrixAction_adjoint, RingEquiv.apply_symm_apply]

theorem matrixAction_ringCoeffMatrix (x : D.upper.M) :
    D.matrixAction (D.upper.ringCoeffMatrix x) =
      D.upper.ringCoeffMatrix (D.coefficientAction x) := by
  funext k i j
  rw [matrixAction_apply, SimilitudeModel.ringCoeffMatrix_component, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have h1 : (fun w => D.upper.ringCoeffMatrix x w i i) = x := by
      funext w
      rw [SimilitudeModel.ringCoeffMatrix_component, Matrix.diagonal_apply_eq]
    rw [h1]
  · rw [ite_eq_right hij]
    have h0 : (fun w => D.upper.ringCoeffMatrix x w i j) = 0 := by
      funext w
      rw [SimilitudeModel.ringCoeffMatrix_component, Matrix.diagonal_apply_ne _ hij]
      rfl
    rw [h0, map_zero]
    rfl

/-- The unit of the upper coefficient ring extended from a unit of the base coefficient ring;
it is skew when the base unit is (`extendSkewUnit_conj`). -/
def extendSkewUnit (e : D.base.Mˣ) : D.upper.Mˣ := Units.map D.coefficientExtend.toMonoidHom e

theorem extendSkewUnit_val (e : D.base.Mˣ) :
    (D.extendSkewUnit e : D.upper.M) = D.coefficientExtend e := rfl

theorem extendSkewUnit_conj (e : D.base.Mˣ)
    (he : D.base.unitary.coefficientConjugation (e : D.base.M) = -e) :
    D.upper.unitary.coefficientConjugation (D.extendSkewUnit e : D.upper.M) =
      -(D.extendSkewUnit e : D.upper.M) := by
  rw [extendSkewUnit_val, ← D.coefficientExtend_conj, he, map_neg]

theorem matrixAction_symm_ringCoeffMatrix_extend (m : D.base.M) :
    D.matrixAction.symm (D.upper.ringCoeffMatrix (D.coefficientExtend m)) =
      D.upper.ringCoeffMatrix (D.coefficientExtend m) := by
  apply D.matrixAction.injective
  rw [RingEquiv.apply_symm_apply, matrixAction_ringCoeffMatrix, D.coefficientAction_extend]

variable (P : StandardLeviShape D.base.unitary)

/-- The twisted layer map `Φ = Ad(y⁻¹) ∘ θ⁻¹`, `F`-linear on the upper matrix algebra. -/
def twistedLayerMap (y : D.upper.H) : D.upper.unitary.R →ₗ[F] D.upper.unitary.R :=
  (D.upper.ringConjLinear y⁻¹).restrictScalars F ∘ₗ D.matrixActionSymmLinear

theorem twistedLayerMap_apply (y : D.upper.H) (X : D.upper.unitary.R) :
    D.twistedLayerMap y X = D.upper.ringConjLinear y⁻¹ (D.matrixAction.symm X) := rfl

theorem twistedLayerMap_mem_ringBlockSupport {y : D.upper.H}
    (hy : y ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) (T : ℕ → ℕ → Prop)
    {X : D.upper.unitary.R}
    (hX : X ∈ D.upper.ringBlockSupport (D.upperLeviShape P) fun _ a b => T a b) :
    D.twistedLayerMap y X ∈
      D.upper.ringBlockSupport (D.upperLeviShape P) fun _ a b => T a b := by
  have hy' := (D.upper.mem_ringDiagUnits _).mp (inv_mem hy)
  rw [twistedLayerMap_apply]
  exact D.upper.ringConjLinear_mem_ringBlockSupport _ hy'.1 hy'.2
    (D.matrixAction_symm_mem_ringSupportSubmodule
      (fun v i j => T (P.blockOf v i) (P.blockOf v j)) hX)

theorem twistedLayerMap_mem_ringSkewLayer (x : D.upper.standardLevi (D.upperLeviShape P))
    (r : ℕ) {X : D.upper.unitary.R} (hX : X ∈ D.upper.ringSkewLayer (D.upperLeviShape P) r) :
    D.twistedLayerMap (D.upper.matrixUnit x.val) X ∈
      D.upper.ringSkewLayer (D.upperLeviShape P) r := by
  rw [twistedLayerMap_apply, ← map_inv]
  refine D.upper.ringConjLinear_mem_ringSkewLayer _ (x⁻¹).property r ⟨?_, ?_⟩
  · exact D.matrixAction_symm_mem_ringSupportSubmodule
      (fun v i j => (P.blockOf v j : ℕ) = P.blockOf v i + r + 1) hX.1
  · refine D.upper.mem_ringSkewSubmodule.mpr ?_
    have h := D.matrixAction_symm_adjoint X
    have h2 := D.upper.mem_ringSkewSubmodule.mp hX.2
    exact h.symm.trans ((congrArg D.matrixAction.symm h2).trans (map_neg _ _))

theorem twistedLayerMap_ringCoeffMatrix_mul (y : D.upper.H) (m : D.base.M)
    (X : D.upper.unitary.R) :
    D.twistedLayerMap y (D.upper.ringCoeffMatrix (D.coefficientExtend m) * X) =
      D.upper.ringCoeffMatrix (D.coefficientExtend m) * D.twistedLayerMap y X := by
  rw [twistedLayerMap_apply, twistedLayerMap_apply, map_mul,
    matrixAction_symm_ringCoeffMatrix_extend, SimilitudeModel.ringConjLinear_apply,
    SimilitudeModel.ringConjLinear_apply, ← mul_assoc, ← mul_assoc,
    ← D.upper.ringCoeffMatrix_commute _ (y⁻¹).val]
  simp only [mul_assoc]

theorem ringConjLinear_ringCoeffMatrix_mul (y : D.upper.H) (m : D.upper.M)
    (X : D.upper.unitary.R) :
    D.upper.ringConjLinear y (D.upper.ringCoeffMatrix m * X) =
      D.upper.ringCoeffMatrix m * D.upper.ringConjLinear y X := by
  rw [SimilitudeModel.ringConjLinear_apply, SimilitudeModel.ringConjLinear_apply, ← mul_assoc y.val,
    ← D.upper.ringCoeffMatrix_commute m y.val]
  simp only [mul_assoc]

/-! ### The modulus and the twisted Jacobian of a norm -/

/-- `2` is invertible in the extension ring, since the base field has characteristic zero. -/
@[instance_reducible]
def invertibleTwoExtension : Invertible (2 : D.extension.L) :=
  have : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  (Invertible.map (algebraMap F D.extension.L) (2 : F)).copy _ (map_ofNat _ 2).symm

/-- **The modulus of a norm.** If the ordered norm of `x` is `c⁻¹ γ c` with `c` block
diagonal, the product over the layers of `|det_F Ad(x)|` equals that of `|det_F Ad(γ)|`. -/
theorem ringLayerModulus_eq_layerModulus
    (hne : ∃ a : D.base.M, D.base.unitary.coefficientConjugation a ≠ a)
    (x : D.upper.standardLevi (D.upperLeviShape P)) (γ : D.base.standardLevi P)
    {c : D.upper.H} (hc : c ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (hN : orderedNorm D.ambientAction D.degree (D.upper.matrixUnit x.val) =
      c⁻¹ * D.ambientExtend (D.base.matrixUnit γ.val) * c) :
    D.upper.ringLayerModulus (D.upperLeviShape P) F x = D.base.layerModulus P γ := by
  have : Invertible (2 : D.extension.L) := D.invertibleTwoExtension
  obtain ⟨e₀, he₀⟩ := D.base.exists_skew_unit hne
  have hx := D.upper.matrixUnit_mem_ringDiagUnits (D.upperLeviShape P) x.property
  have hx' := (D.upper.mem_ringDiagUnits (D.upperLeviShape P)).mp hx
  have hL := D.upper.det_comp_ringUpperProj_add_eq_prod_sq (D.upperLeviShape P)
    (D.extendSkewUnit e₀) (D.extendSkewUnit_conj e₀ he₀) F
    ((D.upper.ringConjLinear (D.upper.matrixUnit x.val)).restrictScalars F)
    (fun Y => D.ringConjLinear_ringCoeffMatrix_mul _ _ Y)
    (fun _ _ hY => (Submodule.restrictScalars_mem F _ _).mpr
      (D.upper.ringConjLinear_mem_ringBlockSupport _ hx'.1 hx'.2
        ((Submodule.restrictScalars_mem F _ _).mp hY)))
    (fun _ _ hY => (Submodule.restrictScalars_mem F _ _).mpr
      (D.upper.ringConjLinear_mem_ringBlockSupport _ hx'.1 hx'.2
        ((Submodule.restrictScalars_mem F _ _).mp hY)))
    (fun r _ hY => by
      rw [LinearMap.restrictScalars_apply]
      exact D.upper.ringConjLinear_mem_ringSkewLayer _ x.property r hY)
  have hpow := D.det_ringUpperConjExtend_pow_eq P (D.base.matrixUnit γ.val) hx hc hN
  have hsq : D.upper.ringLayerModulus (D.upperLeviShape P) F x ^ 2 =
      D.base.layerModulus P γ ^ 2 := by
    rw [D.base.layerModulus_sq P hne γ]
    have h1 : D.upper.ringLayerModulus (D.upperLeviShape P) F x ^ 2 =
        residueAbsoluteNNReal F (LinearMap.det ((D.upper.ringUpperConjExtend (D.upperLeviShape P)
          (D.upper.matrixUnit x.val)).restrictScalars F)) := by
      have hext : (D.upper.ringUpperConjExtend (D.upperLeviShape P)
          (D.upper.matrixUnit x.val)).restrictScalars F =
          (D.upper.ringConjLinear (D.upper.matrixUnit x.val)).restrictScalars F ∘ₗ
            (D.upper.ringUpperProj (D.upperLeviShape P)).restrictScalars F +
            (LinearMap.id - (D.upper.ringUpperProj (D.upperLeviShape P)).restrictScalars F) :=
        LinearMap.ext fun X => by
          rw [LinearMap.restrictScalars_apply, SimilitudeModel.ringUpperConjExtend_apply]
          rfl
      rw [hext, hL, map_pow, map_prod]
      rfl
    rw [h1]
    refine (pow_left_inj₀ zero_le zero_le D.cyclic.pos.ne').mp ?_
    rw [← map_pow (residueAbsoluteNNReal F), ← map_pow (residueAbsoluteNNReal F), hpow]
  exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp hsq

/-- **The twisted Jacobian of a norm.** If the ordered norm of `x` is `c⁻¹ γ c` with `c` block
diagonal, the product over the layers of `|det_F(1 - Φ)|`, with `Φ = Ad(x⁻¹) ∘ θ⁻¹`, is the
radical Jacobian of `γ`. -/
theorem prod_det_id_sub_twistedLayerMap_eq
    (hne : ∃ a : D.base.M, D.base.unitary.coefficientConjugation a ≠ a)
    (x : D.upper.standardLevi (D.upperLeviShape P)) (γ : D.base.standardLevi P)
    {c : D.upper.H} (hc : c ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (hN : orderedNorm D.ambientAction D.degree (D.upper.matrixUnit x.val) =
      c⁻¹ * D.ambientExtend (D.base.matrixUnit γ.val) * c)
    (hΦ : ∀ r, ∀ Y ∈ D.upper.ringSkewLayerScalars (D.upperLeviShape P) F r,
      D.twistedLayerMap (D.upper.matrixUnit x.val) Y ∈
        D.upper.ringSkewLayerScalars (D.upperLeviShape P) F r) :
    ∏ r ∈ Finset.range n, residueAbsoluteNNReal F (LinearMap.det (LinearMap.id -
        (D.twistedLayerMap (D.upper.matrixUnit x.val)).restrict (hΦ r))) =
      D.base.radicalJacobian P γ := by
  have : Invertible (2 : D.extension.L) := D.invertibleTwoExtension
  obtain ⟨e₀, he₀⟩ := D.base.exists_skew_unit hne
  have hx := D.upper.matrixUnit_mem_ringDiagUnits (D.upperLeviShape P) x.property
  have hL := D.upper.det_id_sub_comp_ringUpperProj_eq_prod_sq (D.upperLeviShape P)
    (D.extendSkewUnit e₀) (D.extendSkewUnit_conj e₀ he₀) F
    (D.twistedLayerMap (D.upper.matrixUnit x.val))
    (fun Y => D.twistedLayerMap_ringCoeffMatrix_mul _ _ Y)
    (fun r _ hY => D.twistedLayerMap_mem_ringBlockSupport P hx (fun a b => a + r + 1 ≤ b) hY)
    (fun r _ hY => D.twistedLayerMap_mem_ringBlockSupport P hx (fun a b => b = a + r + 1) hY)
    hΦ
  have hJ := D.det_id_sub_twistedUpper_eq P (D.base.matrixUnit γ.val) hx hc hN
  refine (pow_left_inj₀ zero_le zero_le two_ne_zero).mp ?_
  rw [D.base.radicalJacobian_sq P hne γ, ← map_prod, ← map_pow, ← hL]
  exact congrArg _ hJ

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
