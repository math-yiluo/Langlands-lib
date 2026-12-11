import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DiscriminantFactorization
import Langlands.BaseChange.RegularLeviNormRepresentative
import Langlands.BaseChange.LeviNormDescent
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Langlands.LocalField.LocalFieldArithmetic

/-! # Matrices commuting with a regular standard Levi element

A matrix commuting with a component of a regular semisimple standard Levi element of a
similitude model is block diagonal. Consequently the centralizer of such an element lies
in the standard Levi, the relative discriminant operator is invertible, and the relative
discriminant is positive. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

theorem _root_.Langlands.GeneralLinear.BlockShape.offBlock_eq_zero_of_mem_leviSubgroup
    {n : ℕ} (B : BlockShape n) {K : Type*} [Field K] {g : GeneralLinear n K}
    (hg : g ∈ B.leviSubgroup K) (i j : Fin n) (hij : B.coordinateBlock i ≠ B.coordinateBlock j) :
    g.val i j = 0 := by
  rw [Langlands.BaseChange.mem_leviSubgroup_iff_offBlock_eq_zero] at hg
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
  change g.val (B.index k a) (B.index l b) = 0
  apply hg k l a b
  simpa only [GeneralLinear.BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hij

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n) (P : StandardLeviShape C.unitary)

/-- A matrix commuting with a component of a regular semisimple standard Levi element has no
entries outside the diagonal blocks. Adding a suitable scalar makes it invertible, and an
invertible matrix commuting with a regular element of a block Levi lies in that Levi. -/
theorem offBlock_eq_zero_of_commute [CharZero F] {γ : C.G} (hγ : γ ∈ C.standardLevi P)
    (hreg : C.IsRegularSemisimple γ) (w : C.unitary.W)
    {Y : Matrix (Fin n) (Fin n) (C.unitary.B w)}
    (hY : Y * (C.matrixUnit γ).val w = (C.matrixUnit γ).val w * Y) (i j : Fin n)
    (hij : P.blockOf w i ≠ P.blockOf w j) : Y i j = 0 := by
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : Infinite (C.unitary.B w) :=
    Infinite.of_injective ((Pi.evalRingHom _ w).comp C.scalar) (RingHom.injective _)
  obtain ⟨s, hs⟩ : ∃ s : C.unitary.B w, (-Y).charpoly.eval s ≠ 0 := by
    by_contra h
    push Not at h
    apply (Matrix.charpoly_monic (-Y)).ne_zero
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := C.unitary.B w)
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact h t
  rw [Matrix.eval_charpoly, sub_neg_eq_add] at hs
  let Z : Matrix (Fin n) (Fin n) (C.unitary.B w) := Matrix.scalar (Fin n) s + Y
  let U : GeneralLinear n (C.unitary.B w) := Matrix.nonsingInvUnit Z (isUnit_iff_ne_zero.mpr hs)
  obtain ⟨m, hm⟩ := (C.mem_standardLevi_iff P γ).mp hγ w
  have hreg' : JacquetLanglands.IsRegularSemisimple ((P.blocks w).leviEmbedding _ m) := by
    unfold JacquetLanglands.IsRegularSemisimple
    rw [hm]
    exact hreg w
  have hcomm : Commute U ((P.blocks w).leviEmbedding _ m) := by
    rw [hm]
    apply Units.ext
    change Z * (C.matrixUnit γ).val w = (C.matrixUnit γ).val w * Z
    rw [add_mul, mul_add, hY, (Matrix.scalar_commute s (fun _ => Commute.all _ _) _).eq]
  have hU := mem_leviSubgroup_of_commute_regular (P.blocks w) hreg' hcomm
  have hZ : Z i j = 0 := (P.blocks w).offBlock_eq_zero_of_mem_leviSubgroup hU i j hij
  have hne : i ≠ j := fun h => hij (congrArg _ h)
  change (Matrix.scalar (Fin n) s + Y) i j = 0 at hZ
  rwa [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne, zero_add] at hZ

/-- The centralizer of a regular semisimple standard Levi element lies in the standard Levi. -/
theorem mem_standardLevi_of_commute [CharZero F] {γ : C.G} (hγ : γ ∈ C.standardLevi P)
    (hreg : C.IsRegularSemisimple γ) {g : C.G} (hg : g * γ = γ * g) : g ∈ C.standardLevi P := by
  rw [C.mem_standardLevi_iff_offBlock_eq_zero]
  intro w i j hij
  refine C.offBlock_eq_zero_of_commute P hγ hreg w ?_ i j hij
  have h := congrArg (fun z : C.G => (C.matrixUnit z).val w) hg
  simpa only [map_mul, Units.val_mul, Pi.mul_apply] using h

/-- The centralizer of a regular semisimple standard Levi element is the same in the Levi
and in the ambient group. -/
theorem map_twistedCentralizer_eq [CharZero F] (x : C.standardLevi P)
    (hreg : C.IsRegularSemisimple x.val) :
    (TraceFormula.twistedCentralizer (MonoidHom.id (C.standardLevi P)) x).map
        (C.standardLevi P).subtype =
      TraceFormula.twistedCentralizer (MonoidHom.id C.G) x.val := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, TraceFormula.mem_twistedCentralizer, MonoidHom.id_apply] at hy
    rw [TraceFormula.mem_twistedCentralizer, MonoidHom.id_apply]
    simpa only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv] using
      congrArg Subtype.val hy
  · intro g hg
    rw [TraceFormula.mem_twistedCentralizer, MonoidHom.id_apply] at hg
    have hc : g * x.val = x.val * g := by
      calc g * x.val = g * (g⁻¹ * x.val * g) := by rw [hg]
        _ = x.val * g := by group
    refine ⟨⟨g, C.mem_standardLevi_of_commute P x.property hreg hc⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, TraceFormula.mem_twistedCentralizer, MonoidHom.id_apply]
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hg

/-- A matrix supported on a layer of blocks above the diagonal and commuting with a regular
semisimple standard Levi element vanishes. -/
theorem eq_zero_of_commute_of_mem_layerBlocks [CharZero F] {γ : C.G}
    (hγ : γ ∈ C.standardLevi P) (hreg : C.IsRegularSemisimple γ) (k : ℕ) {Y : C.unitary.R}
    (hY : Y ∈ C.layerBlocks P k) (hc : (C.matrixUnit γ).val * Y = Y * (C.matrixUnit γ).val) :
    Y = 0 := by
  funext w i j
  by_cases hij : P.blockOf w i = P.blockOf w j
  · refine (C.mem_blockSupport P).mp hY w i j fun h => ?_
    have h' : ((P.blockOf w j : ℕ)) = P.blockOf w i + k + 1 := h
    rw [hij] at h'
    omega
  · refine C.offBlock_eq_zero_of_commute P hγ hreg w ?_ i j hij
    have h := congrArg (fun z : C.unitary.R => z w) hc.symm
    simpa only [Pi.mul_apply] using h

theorem matrixUnit_inv_standardLevi (x : C.standardLevi P) :
    C.matrixUnit (x⁻¹ : C.standardLevi P).val = (C.matrixUnit x.val)⁻¹ := by
  rw [Subgroup.coe_inv, map_inv]

/-- Conjugation by the inverse of a regular semisimple standard Levi element has no nonzero
fixed vector on a skew-adjoint layer. -/
theorem det_id_sub_layerConj_ne_zero [CharZero F] [FiniteDimensional F C.unitary.R]
    (x : C.standardLevi P) (hreg : C.IsRegularSemisimple x.val) (k : ℕ) :
    LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ k) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    eq_bot_iff]
  intro Y hY
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hY
  rw [Submodule.mem_bot]
  apply Subtype.ext
  have hfix : C.conjLinear (C.matrixUnit (x⁻¹ : C.standardLevi P).val) Y = Y :=
    (congrArg Subtype.val hY).symm
  have hc : (C.matrixUnit x.val).val * Y = Y * (C.matrixUnit x.val).val := by
    conv_lhs => rw [← hfix]
    rw [C.matrixUnit_inv_standardLevi P, C.conjLinear_apply, inv_inv, ← mul_assoc, ← mul_assoc,
      Units.mul_inv, one_mul]
  exact C.eq_zero_of_commute_of_mem_layerBlocks P x.property hreg k Y.property.1 hc

/-- Conjugation by a standard Levi element is invertible on each skew-adjoint layer. -/
theorem det_layerConj_ne_zero [FiniteDimensional F C.unitary.R] (x : C.standardLevi P)
    (k : ℕ) : LinearMap.det (C.layerConj P x k) ≠ 0 := by
  have h : C.layerConj P x k ∘ₗ C.layerConj P x⁻¹ k = LinearMap.id := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.id_apply, C.layerConj_apply, C.layerConj_apply,
      C.conjLinear_apply, C.conjLinear_apply, C.matrixUnit_inv_standardLevi P, inv_inv]
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  intro h0
  have h1 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at h1
  exact zero_ne_one h1

/-- The relative discriminant operator of a regular semisimple standard Levi element is
invertible. -/
theorem det_discOperator_ne_zero [CharZero F] [FiniteDimensional F C.unitary.R]
    (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a) (x : C.standardLevi P)
    (hreg : C.IsRegularSemisimple x.val) : LinearMap.det (C.discOperator P x.val) ≠ 0 := by
  rw [C.det_discOperator P he x]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact mul_ne_zero (pow_ne_zero _ (C.det_layerConj_ne_zero P x k))
    (pow_ne_zero _ (C.det_id_sub_layerConj_ne_zero P x hreg k))

/-- The relative discriminant of a regular semisimple standard Levi element is positive. -/
theorem relativeDiscriminantAbs_pos [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F C.unitary.R] (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a)
    (x : C.standardLevi P) (hreg : C.IsRegularSemisimple x.val) :
    0 < C.relativeDiscriminantAbs P x := by
  rw [C.relativeDiscriminantAbs_eq]
  exact Real.sqrt_pos.mpr ((LocalFieldData.ofInstances F).normalizedAbs_pos
    (C.det_discOperator_ne_zero P he x hreg))

/-- If the coefficient algebra has rank two over the scalars, the coefficient conjugation is
not the identity. -/
theorem exists_coefficientConjugation_ne
    (hM : letI := C.scalar.toAlgebra; Module.finrank F C.M = 2) :
    ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a := by
  let := C.scalar.toAlgebra
  have hM' : Module.finrank F C.M = 2 := hM
  by_contra h
  push Not at h
  have hle : Module.finrank F C.M ≤ 1 := by
    apply finrank_le_one (1 : C.M)
    intro a
    obtain ⟨c, hc⟩ := (C.fixedCoefficients a).mp (h a)
    exact ⟨c, by rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, hc]⟩
  omega

/-- If the coefficient algebra has finite rank over the scalars, so does the matrix algebra. -/
theorem finiteDimensional_matrixAlgebra
    (hM : letI := C.scalar.toAlgebra; Module.finrank F C.M = 2) :
    FiniteDimensional F C.unitary.R := by
  let := C.scalar.toAlgebra
  have hM' : Module.finrank F C.M = 2 := hM
  have : FiniteDimensional F C.M := Module.finite_of_finrank_pos (by rw [hM']; norm_num)
  let e : C.unitary.R ≃ₗ[F] (Fin n → Fin n → C.M) :=
    { toFun := fun Y i j w => Y w i j
      invFun := fun Z w i j => Z i j w
      map_add' := fun _ _ => rfl
      map_smul' := fun s Y => by
        funext i j w
        rw [C.smul_entry]
        rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.symm.finiteDimensional

end SimilitudeModel

end Langlands.BaseChange.Unitary
