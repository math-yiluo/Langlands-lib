import Langlands.BaseChange.Unitary.SimilitudeElementaryDensity
import Langlands.BaseChange.Unitary.SimilitudeNormComparison

/-! # Compatibility of elementary trace densities with the torus norm -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis
open scoped NNReal TensorProduct

namespace Langlands.BaseChange.Unitary

section Coefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private local instance : Fintype C.unitary.W := Fintype.ofFinite _
private local instance (w : C.unitary.W) : SecondCountableTopology (C.unitary.B w) :=
  LocalFieldTopology.secondCountableTopology (C.unitary.B w)
private local instance (w : C.unitary.W) : MeasurableSpace (C.unitary.B w) := borel _
private local instance (w : C.unitary.W) : BorelSpace (C.unitary.B w) := ⟨rfl⟩

namespace SimilitudeModel

/-- The product of the normalized absolute values of a coefficient unit. -/
def coefficientAbs : C.Mˣ →* ℝ≥0 :=
  ∏ w : C.unitary.W, (Units.coeHom ℝ≥0).comp ((C.unitary.localData w).normalizedAbsUnits.comp
    (Units.map (Pi.evalRingHom C.unitary.B w).toMonoidHom))

/-- Multiplication by a coefficient unit as an additive homeomorphism. -/
def coefficientMul (x : C.Mˣ) : C.M ≃ₜ+ C.M where
  toFun y := x * y
  invFun y := (x⁻¹ : C.Mˣ) * y
  left_inv y := by simp
  right_inv y := by simp
  map_add' _ _ := mul_add _ _ _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem coefficientAbs_eq (x : C.Mˣ) :
    C.coefficientAbs x = addEquivAddHaarChar (C.coefficientMul x) := by
  let a := fun w => Units.map (Pi.evalRingHom C.unitary.B w).toMonoidHom x
  rw [addEquivAddHaarChar_eq_prod_of_coordinates (ContinuousAddEquiv.refl C.M) _
    (fun w => C.unitMulLeft w (a w)) (fun _ => rfl), coefficientAbs, MonoidHom.finsetProd_apply]
  exact Finset.prod_congr rfl fun w _ => (C.addEquivAddHaarChar_unitMulLeft w (a w)).symm

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (D : UnramifiedSimilitudeDatum F n)

/-- Coordinates for extended coefficients relative to a basis of the cyclic algebra. -/
theorem exists_coefficientCoordinates :
    ∃ e : (Fin D.degree → D.base.M) ≃ₜ+ D.upper.M,
      ∀ (x : D.base.M) y, D.coefficientExtend x * e y = e (fun i => x * y i) := by
  let := D.base.scalar.toAlgebra
  let := D.cyclic.1
  let b := Module.finBasisOfFinrankEq F D.extension.L D.cyclic.2.1
  let f : (Fin D.degree → D.base.M) ≃ₗ[F] D.extension.L ⊗[F] D.base.M :=
    (Finsupp.linearEquivFunOnFinite F D.base.M (Fin D.degree)).symm.trans
      (TensorProduct.equivFinsuppOfBasisLeft b).symm
  let e := f.toAddEquiv.trans D.tensorCoordinates.toAddEquiv
  have he (y : Fin D.degree → D.base.M) :
      e y = ∑ i, D.upper.scalar (b i) * D.coefficientExtend (y i) := by
    have hf : f y = ∑ i, b i ⊗ₜ[F] y i := by
      simp only [f, LinearEquiv.trans_apply, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
      rw [Finsupp.sum_fintype _ _ fun i => TensorProduct.tmul_zero _ _]
      rfl
    change D.tensorCoordinates (f y) = _
    rw [hf, map_sum]
    exact Finset.sum_congr rfl fun i _ => D.tensorCoordinates_tmul _ _
  have hc : Continuous e := by
    rw [funext he]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (D.coefficientExtend_closed.continuous.comp (continuous_apply i))
  have ho := AddMonoidHom.isOpenMap_of_sigmaCompact e.toAddMonoidHom e.surjective hc
  refine ⟨⟨e, hc, e.toEquiv.continuous_symm_iff.mpr ho⟩, fun x y => ?_⟩
  change D.coefficientExtend x * e y = e _
  rw [he, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_left_comm]

theorem coefficientAbs_extend (x : D.base.Mˣ) :
    D.upper.coefficientAbs (Units.map D.coefficientExtend.toMonoidHom x) =
      D.base.coefficientAbs x ^ D.degree := by
  obtain ⟨e, he⟩ := D.exists_coefficientCoordinates
  rw [SimilitudeModel.coefficientAbs_eq, SimilitudeModel.coefficientAbs_eq,
    addEquivAddHaarChar_eq_prod_of_coordinates e _ (fun _ => D.base.coefficientMul x) (he x)]
  simp

theorem coefficientAbs_action (x : D.upper.Mˣ) :
    D.upper.coefficientAbs (Units.map D.coefficientAction.toMonoidHom x) =
      D.upper.coefficientAbs x := by
  let e : D.upper.M ≃ₜ+ D.upper.M := ⟨D.coefficientAction.toAddEquiv,
    D.continuous_coefficientAction, D.continuous_coefficientAction_symm⟩
  rw [SimilitudeModel.coefficientAbs_eq, SimilitudeModel.coefficientAbs_eq]
  exact addEquivAddHaarChar_eq_of_transport e _ _ fun y => (map_mul D.coefficientAction x.val y).symm

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

variable (P : StandardLeviShape C.unitary) (i j : Fin n)

/-- The diagonal ratio above the block diagonal, extended by one in the other factors. -/
def radicalRatio : C.T →* C.Mˣ :=
  MonoidHom.toHomUnits (G := C.T) (M := C.M)
    { toFun := fun (t : C.T) w =>
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          (C.toPi t w).val i i * (C.toPi (t⁻¹ : C.T) w).val j j else 1
      map_one' := by
        funext w
        simp [Matrix.one_apply_eq]
      map_mul' := by
        intro t u
        funext w
        simp only [Pi.mul_apply, mul_inv_rev, C.toPi_diag_mul]
        split <;> ac_rfl }

/-- Idempotent of the factors where the given entry lies above the block diagonal. -/
def radicalIndicator : C.M := fun w =>
  if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then 1 else 0

theorem radicalRatio_val (t : C.T) :
    ↑(C.radicalRatio P i j t) = 1 + C.radicalIndicator P i j *
      (C.linearMatrix t.val i i * C.linearMatrix (t.val)⁻¹ j j - 1) := by
  funext w
  change (if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
      (C.toPi t w).val i i * (C.toPi (t⁻¹ : C.T) w).val j j else 1) = _
  simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, Pi.sub_apply, radicalIndicator]
  split
  · rw [one_mul, add_sub_cancel]
    rfl
  · rw [zero_mul, add_zero]

theorem coefficientAbs_radicalRatio (t : C.T) :
    (C.coefficientAbs (C.radicalRatio P i j t) : ℝ) =
      ∏ w : C.unitary.W, if ((P.blocks w).coordinateBlock i : ℕ) <
        (P.blocks w).coordinateBlock j then C.diagEntryRatioAbs t.val ⟨w, i, j⟩ else 1 := by
  rw [coefficientAbs, MonoidHom.finsetProd_apply, NNReal.coe_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  let a := Units.map (Pi.evalRingHom C.unitary.B w).toMonoidHom (C.radicalRatio P i j t)
  change (((C.unitary.localData w).normalizedAbsUnits a : ℝ≥0) : ℝ) = _
  have ha : a.val = if ((P.blocks w).coordinateBlock i : ℕ) <
      (P.blocks w).coordinateBlock j then (C.toPi t w).val i i *
        (C.toPi (t⁻¹ : C.T) w).val j j else 1 := rfl
  split
  next h =>
    rw [LocalFieldData.normalizedAbsUnits_coe, ha, ite_eq_left h, diagEntryRatioAbs, div_eq_mul_inv,
      ← C.matrixUnit_inv_apply_diag t.2]
    rfl
  next h =>
    have : a = 1 := Units.ext (ha.trans (ite_eq_right h))
    simp [this]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (D : UnramifiedSimilitudeDatum F n)
  (P : StandardLeviShape D.base.unitary) (i j : Fin n)

theorem radicalIndicator_extend :
    D.upper.radicalIndicator (D.extendStandardLeviShape P) i j =
      D.coefficientExtend (D.base.radicalIndicator P i j) := by
  funext w
  rw [D.coefficientExtend_apply]
  simp [SimilitudeModel.radicalIndicator, extendStandardLeviShape, apply_ite]


theorem radicalRatio_extend (t : D.base.T) :
    D.upper.radicalRatio (D.extendStandardLeviShape P) i j
        ⟨D.baseChange t, D.baseChange_mem_T t.2⟩ =
      Units.map D.coefficientExtend.toMonoidHom (D.base.radicalRatio P i j t) := by
  apply Units.ext
  change _ = D.coefficientExtend _
  rw [SimilitudeModel.radicalRatio_val, SimilitudeModel.radicalRatio_val,
    D.radicalIndicator_extend, map_add, map_one, map_mul, map_sub, map_mul, map_one]
  simp only [← map_inv]
  rfl

variable [NeZero n]

set_option maxHeartbeats 600000 in
theorem radicalRatio_action (t : D.upper.T) :
    D.upper.radicalRatio (D.extendStandardLeviShape P) i j
        (PrincipalSeries.restrictMulAut D.action D.upper.T D.action_mem_T_iff t) =
      Units.map D.coefficientAction.toMonoidHom
        (D.upper.radicalRatio (D.extendStandardLeviShape P) i j t) := by
  apply Units.ext
  change _ = D.coefficientAction _
  rw [SimilitudeModel.radicalRatio_val, SimilitudeModel.radicalRatio_val,
    D.radicalIndicator_extend, map_add D.coefficientAction, map_one D.coefficientAction,
    map_mul D.coefficientAction, map_sub D.coefficientAction, map_mul D.coefficientAction,
    map_one D.coefficientAction,
    D.coefficientAction_extend]
  change 1 + _ * (D.upper.linearMatrix (D.action t.val) i i *
    D.upper.linearMatrix (D.action t.val)⁻¹ j j - 1) = _
  rw [← map_inv]
  rfl

private theorem invariant_orderedNorm {A B : Type*} [Group A] [Monoid B]
    (f : A →* B) (σ : MulAut A) (hf : ∀ a, f (σ a) = f a) (d : ℕ) (t : A) :
    f (orderedNorm σ d t) = f t ^ d := by
  have hp (k : ℕ) : f ((σ ^ k) t) = f t := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', MulAut.mul_apply, hf, ih]
  induction d with
  | zero => simp
  | succ d ih => rw [orderedNorm_succ, map_mul, hp, ih, pow_succ]

/-- The product of the absolute values of a diagonal ratio above the block diagonal
is the product for the descended norm. -/
theorem coefficientAbs_radicalRatio_norm (t : D.upper.T) :
    D.upper.coefficientAbs (D.upper.radicalRatio (D.extendStandardLeviShape P) i j t) =
      D.base.coefficientAbs (D.base.radicalRatio P i j (D.torusNorm t)) := by
  let σ := PrincipalSeries.restrictMulAut D.action D.upper.T D.action_mem_T_iff
  let f := D.upper.coefficientAbs.comp (D.upper.radicalRatio (D.extendStandardLeviShape P) i j)
  have hf (a : D.upper.T) : f (σ a) = f a := by
    rw [MonoidHom.comp_apply, D.radicalRatio_action, D.coefficientAbs_action]
    rfl
  have ht : (⟨D.baseChange (D.torusNorm t), D.baseChange_mem_T (D.torusNorm t).2⟩ : D.upper.T) =
      orderedNorm σ D.degree t := by
    apply Subtype.ext
    exact (D.baseChange_torusNorm t).trans
      (orderedNorm_hom D.upper.T.subtype σ D.action (fun _ => rfl) D.degree t).symm
  apply (pow_left_inj₀ zero_le zero_le D.cyclic.pos.ne').mp
  change f t ^ D.degree = _
  rw [← invariant_orderedNorm f σ hf, ← D.coefficientAbs_extend, ← D.radicalRatio_extend, ht]
  rfl

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem radicalModulus_sq (N : Subgroup C.G) (hN : IsClosed (N : Set C.G))
    (P : StandardLeviShape C.unitary) (hNP : N = C.standardRadical P)
    (hTN : C.T ≤ Subgroup.normalizer (N : Set C.G)) (t : C.T) :
    ((HaarModulus.closedRestrictCharacter N hN C.T hTN t : ℝ≥0ˣ) : ℝ) ^ 2 =
      ∏ i : Fin n, ∏ j : Fin n, (C.coefficientAbs (C.radicalRatio P i j t) : ℝ) := by
  subst hNP
  rw [C.closedRestrictCharacter_sq P C.T hTN le_rfl t, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => (C.coefficientAbs_radicalRatio P i j t).symm

end SimilitudeModel

end Coefficients

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The half-modulus for a standard radical agrees with the base half-modulus
at the torus norm. -/
theorem radicalHalfModulus_norm (P : StandardLeviShape D.base.unitary)
    (N : Subgroup D.upper.G) (N₀ : Subgroup D.base.G)
    (hN : IsClosed (N : Set D.upper.G)) (hN₀ : IsClosed (N₀ : Set D.base.G))
    (hNP : N = D.upper.standardRadical (D.extendStandardLeviShape P))
    (hN₀P : N₀ = D.base.standardRadical P)
    (hTN : D.upper.T ≤ Subgroup.normalizer (N : Set D.upper.G))
    (hTN₀ : D.base.T ≤ Subgroup.normalizer (N₀ : Set D.base.G)) (t : D.upper.T) :
    HaarModulus.closedHalfCharacter N hN D.upper.T hTN t =
      HaarModulus.closedHalfCharacter N₀ hN₀ D.base.T hTN₀ (D.torusNorm t) := by
  let a := (HaarModulus.closedRestrictCharacter N hN D.upper.T hTN t : ℝ≥0)
  let b := (HaarModulus.closedRestrictCharacter N₀ hN₀ D.base.T hTN₀ (D.torusNorm t) : ℝ≥0)
  have he : a = b := by
    apply NNReal.coe_injective
    apply (pow_left_inj₀ a.coe_nonneg b.coe_nonneg two_ne_zero).mp
    unfold a b
    rw [D.upper.radicalModulus_sq N hN _ hNP, D.base.radicalModulus_sq N₀ hN₀ _ hN₀P]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
      congrArg NNReal.toReal (D.coefficientAbs_radicalRatio_norm P i j t)
  exact Units.ext (congrArg (fun x : ℝ≥0 => ((NNReal.sqrt x : ℝ) : ℂ)) he)

theorem halfModulus_torusNorm (t : D.upper.T) :
    D.upper.principalSeriesBorel.borel.halfModulus t =
      D.base.principalSeriesBorel.borel.halfModulus (D.torusNorm t) :=
  D.radicalHalfModulus_norm D.base.singletonShape D.upper.N D.base.N
    D.upper.principalSeriesBorel.borel.closed_U D.base.principalSeriesBorel.borel.closed_U
    D.upper.N_eq_standardRadical_singletonShape D.base.N_eq_standardRadical_singletonShape
    D.upper.principalSeriesBorel.borel.normalizes D.base.principalSeriesBorel.borel.normalizes t

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The factorization of the half-modulus on the torus of a standard Levi. -/
theorem standardLevi_halfModulus_mul (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) :
    (C.standardLeviPrincipalSeriesBorel P).borel.halfModulus t *
      HaarModulus.closedHalfCharacter (C.standardRadical P) (C.isClosed_standardRadical P) C.T
        ((C.torus_le_standardLevi P).trans (C.standardLevi_le_normalizer P))
        (C.standardLeviTorusInclusion P t) =
      C.principalSeriesBorel.borel.halfModulus (C.standardLeviTorusInclusion P t) :=
  Units.ext (C.standardLevi_sqrt_closedRestrictCharacter h2 P t)

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

set_option maxHeartbeats 600000 in
theorem standardLevi_halfModulus_norm (P : StandardLeviShape D.base.unitary)
    (Q : StandardLeviShape D.upper.unitary) (hQ : Q = D.extendStandardLeviShape P)
    (t : (D.upper.standardLeviPrincipalSeriesBorel Q).borel.M) :
    (D.upper.standardLeviPrincipalSeriesBorel Q).borel.halfModulus.toFun t =
      (D.base.standardLeviPrincipalSeriesBorel P).borel.halfModulus.toFun
        ((D.leviNormComparison P Q hQ).norm.toFun t) := by
  have h2 := IsUnit.mk0 (2 : F) two_ne_zero
  have h2' : IsUnit (2 : D.extension.L) := by
    simpa only [map_ofNat] using h2.map (algebraMap F D.extension.L)
  have he := D.radicalHalfModulus_norm P (D.upper.standardRadical Q) (D.base.standardRadical P)
    (D.upper.isClosed_standardRadical Q) (D.base.isClosed_standardRadical P)
    (congrArg D.upper.standardRadical hQ) rfl
    ((D.upper.torus_le_standardLevi Q).trans (D.upper.standardLevi_le_normalizer Q))
    ((D.base.torus_le_standardLevi P).trans (D.base.standardLevi_le_normalizer P))
    ((D.upper.standardLeviTorusInclusion Q).toFun t)
  exact mul_right_cancel (((D.upper.standardLevi_halfModulus_mul h2' Q t).trans
    (D.halfModulus_torusNorm ((D.upper.standardLeviTorusInclusion Q).toFun t))).trans
    ((D.base.standardLevi_halfModulus_mul h2 P ((D.leviNormComparison P Q hQ).norm.toFun t)).symm.trans
      (congrArg (fun x => (D.base.standardLeviPrincipalSeriesBorel P).borel.halfModulus.toFun
        ((D.leviNormComparison P Q hQ).norm.toFun t) * x) he.symm)))

set_option maxHeartbeats 600000 in
/-- The elementary density with its half-modulus factor evaluates to the base elementary
factor at the norm. -/
theorem elementaryTraceDensity_mul_halfModulus_norm
    {T : PrincipalSeries.TorusCoordinates D.base.principalSeriesBorel}
    (R : PrincipalSeries.RootData T) (hR : D.base.HasMatrixRootData T R (MonoidHom.id D.base.T) none)
    (t : D.upper.principalSeriesBorel.borel.M) :
    Jacquet.elementaryTraceDensity D.upper.principalSeriesBorel.borel.U
        D.upper.principalSeriesBorel.borel.M D.upper.principalSeriesBorel.borel.closed_U
        D.upper.principalSeriesBorel.borel.normalizes t *
      (D.upper.principalSeriesBorel.borel.halfModulus.toFun t : ℂ) =
      PrincipalSeries.elementaryFactor R (D.normComparison.norm.toFun t) := by
  refine (ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus D.upper.principalSeriesBorel.borel t).trans ?_
  refine Eq.trans ?_ (D.base.elementaryTraceDensity_mul_halfModulus R hR (D.torusNorm t))
  exact (congrArg (fun x : ℂˣ => (x : ℂ)⁻¹) (D.halfModulus_torusNorm t)).trans
    (ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus D.base.principalSeriesBorel.borel (D.torusNorm t)).symm

set_option maxHeartbeats 600000 in
/-- The corresponding density identity on any extended standard Levi. -/
theorem standardLevi_elementaryTraceDensity_mul_halfModulus_norm
    (P : StandardLeviShape D.base.unitary) (Q : StandardLeviShape D.upper.unitary)
    (hQ : Q = D.extendStandardLeviShape P)
    {T : PrincipalSeries.TorusCoordinates (D.base.standardLeviPrincipalSeriesBorel P)}
    (R : PrincipalSeries.RootData T)
    (hR : D.base.HasMatrixRootData T R (D.base.standardLeviTorusInclusion P) (some P))
    (t : (D.upper.standardLeviPrincipalSeriesBorel Q).borel.M) :
    Jacquet.elementaryTraceDensity (D.upper.standardLeviPrincipalSeriesBorel Q).borel.U
        (D.upper.standardLeviPrincipalSeriesBorel Q).borel.M
        (D.upper.standardLeviPrincipalSeriesBorel Q).borel.closed_U
        (D.upper.standardLeviPrincipalSeriesBorel Q).borel.normalizes t *
      (((D.upper.standardLeviPrincipalSeriesBorel Q).borel.halfModulus.toFun t : ℂˣ).val) =
      PrincipalSeries.elementaryFactor R ((D.leviNormComparison P Q hQ).norm.toFun t) := by
  let s := (D.leviNormComparison P Q hQ).norm.toFun t
  refine (ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus (D.upper.standardLeviPrincipalSeriesBorel Q).borel t).trans ?_
  refine Eq.trans ?_ (D.base.standardLevi_elementaryTraceDensity_mul_halfModulus
    (IsUnit.mk0 (2 : F) two_ne_zero) P R hR s)
  exact (congrArg (fun x : ℂˣ => (x : ℂ)⁻¹) (D.standardLevi_halfModulus_norm P Q hQ t)).trans
    (ClosedSemidirect.Triple.elementaryTraceDensity_mul_halfModulus (D.base.standardLeviPrincipalSeriesBorel P).borel s).symm

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
