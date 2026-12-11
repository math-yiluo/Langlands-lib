import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalFiltration
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ParabolicModulus
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Layers of the parabolic radical

Every skew-adjoint matrix at block distance exactly `r + 1` is the layer vector of an element
of the `r`-th step of the block-distance filtration of the parabolic radical: the Cayley
element `(1 + Y/2)(1 - Y/2)⁻¹` is a unitary element whose layer vector is `Y`. -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n) (P : StandardLeviShape C.unitary)

/-! ### Powers of block-nilpotent matrices -/

theorem pow_succ_mem_upperBlocks {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r)
    (m : ℕ) : X ^ (m + 1) ∈ C.upperBlocks P (m * (r + 1) + r) := by
  induction m with
  | zero => simpa using hX
  | succ m ih =>
    rw [pow_succ, show (m + 1) * (r + 1) + r = m * (r + 1) + r + r + 1 by ring]
    exact C.upperBlocks_mul_mem P ih hX

theorem pow_succ_mem_upperBlocks_self {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r)
    (m : ℕ) : X ^ (m + 1) ∈ C.upperBlocks P r :=
  C.upperBlocks_anti P (Nat.le_add_left r _) (C.pow_succ_mem_upperBlocks P hX m)

theorem pow_eq_zero_of_mem_upperBlocks {r : ℕ} {X : C.unitary.R}
    (hX : X ∈ C.upperBlocks P r) : X ^ (n + 1) = 0 := by
  have hle : n ≤ n * (r + 1) + r :=
    le_add_right (Nat.le_mul_of_pos_right n (Nat.succ_pos r))
  have h := C.upperBlocks_anti P hle (C.pow_succ_mem_upperBlocks P hX n)
  rwa [C.upperBlocks_eq_bot, Submodule.mem_bot] at h

/-- The finite geometric series `∑_{k ≤ n} X^k`. -/
def geomInv (X : C.unitary.R) : C.unitary.R := ∑ k ∈ Finset.range (n + 1), X ^ k

theorem mul_geomInv {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r) :
    (1 - X) * C.geomInv X = 1 := by
  rw [geomInv, mul_neg_geom_sum, C.pow_eq_zero_of_mem_upperBlocks P hX, sub_zero]

theorem geomInv_mul {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r) :
    C.geomInv X * (1 - X) = 1 := by
  rw [geomInv, geom_sum_mul_neg, C.pow_eq_zero_of_mem_upperBlocks P hX, sub_zero]

theorem mul_geomInv_mem_upperBlocks {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r) :
    X * C.geomInv X ∈ C.upperBlocks P r := by
  rw [geomInv, Finset.mul_sum]
  exact Submodule.sum_mem _ fun k _ => by
    rw [← pow_succ']
    exact C.pow_succ_mem_upperBlocks_self P hX k

theorem commute_geomInv (X : C.unitary.R) : Commute X (C.geomInv X) :=
  Commute.sum_right _ _ _ fun k _ => (Commute.refl X).pow_right k

/-- The unit `1 - X` for a matrix `X` supported strictly above the diagonal blocks. -/
def oneSubUnit {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r) : C.H :=
  ⟨1 - X, C.geomInv X, C.mul_geomInv P hX, C.geomInv_mul P hX⟩

theorem oneSubUnit_val {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r) :
    (C.oneSubUnit P hX).val = 1 - X := rfl

theorem oneSubUnit_inv_val {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P r) :
    ((C.oneSubUnit P hX)⁻¹).val = C.geomInv X := rfl

/-! ### The adjoint of polynomial expressions -/

theorem adjoint_pow (X : C.unitary.R) (k : ℕ) : C.adjoint (X ^ k) = C.adjoint X ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, C.adjoint.apply_one]
  | succ k ih => rw [pow_succ, C.adjoint.apply_mul, ih, ← pow_succ']

theorem adjoint_geomInv (X : C.unitary.R) : C.adjoint (C.geomInv X) = C.geomInv (C.adjoint X) := by
  change C.adjoint.linear (∑ k ∈ Finset.range (n + 1), X ^ k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => C.adjoint_pow X k

/-! ### The Cayley element of a skew-adjoint layer matrix -/

theorem half_smul_mem_upperBlocks {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.upperBlocks P r) :
    (2 : F)⁻¹ • Y ∈ C.upperBlocks P r :=
  Submodule.smul_mem _ _ hY

theorem neg_half_smul_mem_upperBlocks {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.upperBlocks P r) :
    -((2 : F)⁻¹ • Y) ∈ C.upperBlocks P r :=
  neg_mem (C.half_smul_mem_upperBlocks P hY)

/-- The unit `(1 + Y/2)(1 - Y/2)⁻¹`. -/
def cayleyUnit {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.upperBlocks P r) : C.H :=
  C.oneSubUnit P (C.neg_half_smul_mem_upperBlocks P hY) *
    (C.oneSubUnit P (C.half_smul_mem_upperBlocks P hY))⁻¹

variable [CharZero F]

theorem half_add_half (Y : C.unitary.R) : (2 : F)⁻¹ • Y + (2 : F)⁻¹ • Y = Y := by
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

theorem cayleyUnit_val_sub_one {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.upperBlocks P r) :
    (C.cayleyUnit P hY).val - 1 = Y * C.geomInv ((2 : F)⁻¹ • Y) := by
  have h := C.mul_geomInv P (C.half_smul_mem_upperBlocks P hY)
  rw [cayleyUnit, Units.val_mul, oneSubUnit_val, oneSubUnit_inv_val]
  calc (1 - -((2 : F)⁻¹ • Y)) * C.geomInv ((2 : F)⁻¹ • Y) - 1
      = (1 - -((2 : F)⁻¹ • Y)) * C.geomInv ((2 : F)⁻¹ • Y) -
          (1 - (2 : F)⁻¹ • Y) * C.geomInv ((2 : F)⁻¹ • Y) := by rw [h]
    _ = Y * C.geomInv ((2 : F)⁻¹ • Y) := by
      rw [← sub_mul, sub_sub_sub_cancel_left, sub_neg_eq_add, C.half_add_half]

theorem cayleyUnit_sub_one_mem {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.upperBlocks P r) :
    (C.cayleyUnit P hY).val - 1 - Y ∈ C.upperBlocks P (r + 1) := by
  have hN := C.half_smul_mem_upperBlocks P hY
  have hS : C.geomInv ((2 : F)⁻¹ • Y) = 1 + (2 : F)⁻¹ • Y * C.geomInv ((2 : F)⁻¹ • Y) := by
    have h := C.mul_geomInv P hN
    rw [sub_mul, one_mul] at h
    exact eq_add_of_sub_eq h
  rw [C.cayleyUnit_val_sub_one P hY, hS, mul_add, mul_one, add_sub_cancel_left]
  exact C.upperBlocks_anti P (by omega)
    (C.upperBlocks_mul_mem P hY (C.mul_geomInv_mem_upperBlocks P hN))

omit [CharZero F] in
theorem cayleyUnit_mul_adjoint {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.upperBlocks P r)
    (hskew : C.adjoint Y = -Y) :
    (C.cayleyUnit P hY).val * C.adjoint (C.cayleyUnit P hY).val = 1 := by
  set N : C.unitary.R := (2 : F)⁻¹ • Y with hNdef
  have hN : C.adjoint N = -N := by
    rw [hNdef, C.adjoint.apply_smul, hskew, smul_neg]
  have h1 : C.adjoint (1 - -N) = 1 - N := by
    rw [show C.adjoint (1 - -N) = C.adjoint 1 - C.adjoint (-N) from
        C.adjoint.linear.map_sub _ _, C.adjoint.apply_one,
      show C.adjoint (-N) = -C.adjoint N from C.adjoint.linear.map_neg _, hN, neg_neg]
  have hadj : C.adjoint (C.cayleyUnit P hY).val = C.geomInv (-N) * (1 - N) := by
    rw [cayleyUnit, Units.val_mul, oneSubUnit_val, oneSubUnit_inv_val, C.adjoint.apply_mul,
      C.adjoint_geomInv, hN, h1]
  have hc : Commute (1 - N) (C.geomInv (-N)) := by
    rw [sub_eq_add_neg]
    exact (Commute.one_left _).add_left (C.commute_geomInv (-N))
  have hinv : ((C.cayleyUnit P hY)⁻¹).val = (1 - N) * C.geomInv (-N) := by
    rw [cayleyUnit, mul_inv_rev, inv_inv, Units.val_mul, oneSubUnit_val, oneSubUnit_inv_val]
  rw [hadj, ← hc.eq, ← hinv, Units.mul_inv]

omit [CharZero F] in
theorem layerBlocks_le_upperBlocks_self (r : ℕ) : C.layerBlocks P r ≤ C.upperBlocks P r := by
  rw [C.upperBlocks_eq_layer_sup P r]
  exact le_sup_left

omit [CharZero F] in
theorem upperBlocks_of_mem_skewLayer {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.skewLayer P r) :
    Y ∈ C.upperBlocks P r :=
  C.layerBlocks_le_upperBlocks_self P r hY.1

omit [CharZero F] in
/-- The similitude with matrix component `(1 + Y/2)(1 - Y/2)⁻¹` and multiplier one, for a
skew-adjoint layer matrix `Y`. -/
def cayley {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.skewLayer P r) : C.G :=
  ⟨(C.cayleyUnit P (C.upperBlocks_of_mem_skewLayer P hY), 1),
    (C.adjoint.mem_similitudes_iff _).mpr (by
      change (C.cayleyUnit P (C.upperBlocks_of_mem_skewLayer P hY)).val *
          C.adjoint (C.cayleyUnit P (C.upperBlocks_of_mem_skewLayer P hY)).val =
        algebraMap F C.unitary.R ((1 : Fˣ) : F)
      rw [C.cayleyUnit_mul_adjoint P _ (C.mem_skewSubmodule.mp hY.2), Units.val_one, map_one])⟩

omit [CharZero F] in
theorem matrixUnit_cayley {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.skewLayer P r) :
    C.matrixUnit (C.cayley P hY) = C.cayleyUnit P (C.upperBlocks_of_mem_skewLayer P hY) := rfl

theorem cayley_mem_radicalFiltration {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.skewLayer P r) :
    C.cayley P hY ∈ C.radicalFiltration P r := by
  rw [C.mem_radicalFiltration_iff, C.matrixUnit_cayley]
  have h := add_mem (C.upperBlocks_anti P (Nat.le_succ r)
    (C.cayleyUnit_sub_one_mem P (C.upperBlocks_of_mem_skewLayer P hY)))
    (C.upperBlocks_of_mem_skewLayer P hY)
  rwa [sub_add_cancel] at h

theorem layerVector_cayley {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.skewLayer P r) :
    C.layerVector P r (C.cayley P hY) = Y := by
  unfold layerVector
  rw [C.matrixUnit_cayley, ← sub_add_cancel
      ((C.cayleyUnit P (C.upperBlocks_of_mem_skewLayer P hY)).val - 1) Y, map_add,
    C.layerPart_eq_zero P (C.cayleyUnit_sub_one_mem P _), zero_add, C.layerPart_of_mem P hY.1]

/-! ### Layer coordinates -/

variable [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R]

/-- The dimension of the `r`-th skew-adjoint layer. -/
abbrev layerDim (r : ℕ) : ℕ := Module.finrank F (C.skewLayer P r)

/-- The fixed basis of the `r`-th skew-adjoint layer. -/
abbrev layerBasis (r : ℕ) : Module.Basis (Fin (C.layerDim P r)) F (C.skewLayer P r) :=
  Module.finBasis F (C.skewLayer P r)

/-- The coordinates of the layer vector of an element of the `r`-th filtration step. -/
def layerCoord (r : ℕ) (g : C.radicalFiltration P r) : Fin (C.layerDim P r) → F :=
  (C.layerBasis P r).equivFun ⟨C.layerVector P r g, C.layerVector_mem_skewLayer P g.2⟩

omit [CharZero F] in
theorem layerCoord_mul (r : ℕ) (x y : C.radicalFiltration P r) :
    C.layerCoord P r (x * y) = C.layerCoord P r x + C.layerCoord P r y := by
  unfold layerCoord
  rw [← map_add]
  congr 1
  exact Subtype.ext (C.layerVector_mul P x.2 y.2)

omit [CharZero F] in
theorem layerCoord_eq_zero_iff (r : ℕ) (x : C.radicalFiltration P r) :
    C.layerCoord P r x = 0 ↔ (x : C.G) ∈ C.radicalFiltration P (r + 1) := by
  unfold layerCoord
  rw [LinearEquiv.map_eq_zero_iff, ← C.layerVector_eq_zero_iff P x.2]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The section of the layer coordinates given by Cayley elements. -/
def layerSection (r : ℕ) (v : Fin (C.layerDim P r) → F) : C.radicalFiltration P r :=
  ⟨C.cayley P ((C.layerBasis P r).equivFun.symm v).2,
    C.cayley_mem_radicalFiltration P ((C.layerBasis P r).equivFun.symm v).2⟩

theorem layerCoord_layerSection (r : ℕ) (v : Fin (C.layerDim P r) → F) :
    C.layerCoord P r (C.layerSection P r v) = v :=
  (congrArg (C.layerBasis P r).equivFun
    (Subtype.ext (C.layerVector_cayley P ((C.layerBasis P r).equivFun.symm v).2))).trans
    (LinearEquiv.apply_symm_apply _ v)

theorem layerCoord_surjective (r : ℕ) : Function.Surjective (C.layerCoord P r) :=
  fun v => ⟨C.layerSection P r v, C.layerCoord_layerSection P r v⟩

omit [CharZero F] in
theorem layerCoord_conj (r : ℕ) (x : C.standardLevi P) (g : C.radicalFiltration P r)
    (h : x.val * g.val * x.val⁻¹ ∈ C.radicalFiltration P r) :
    C.layerCoord P r ⟨_, h⟩ = (C.layerBasis P r).equivFun
      (C.layerConj P x r ((C.layerBasis P r).equivFun.symm (C.layerCoord P r g))) := by
  unfold layerCoord
  rw [LinearEquiv.symm_apply_apply]
  congr 1
  exact Subtype.ext (C.layerVector_conj P x.2 r g)

/-! ### Compact open subgroups of the radical -/

omit [CharZero F] [FiniteDimensional F C.unitary.R] in
/-- Every element of the parabolic radical lies in a compact open subgroup of it: a
contracting diagonal element conjugates it into the hyperspecial level. -/
theorem exists_isCompact_openSubgroup (y : Fˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Fˣ) : F)) atTop (𝓝 0))
    (x : C.radicalFiltration P 0) :
    ∃ U : OpenSubgroup (C.radicalFiltration P 0),
      IsCompact (U : Set (C.radicalFiltration P 0)) ∧ x ∈ U := by
  have hclosed : IsClosed (C.radicalFiltration P 0 : Set C.G) := by
    rw [C.radicalFiltration_zero P]
    exact C.isClosed_parabolicRadical P
  have hxN : (x : C.G) ∈ C.N :=
    C.parabolicRadical_le_N P (by rw [← C.radicalFiltration_zero P]; exact x.2)
  obtain ⟨k, hk⟩ := (C.eventually_contractingDiagonal_conj_mem_K y hy hxN).exists
  have ht : C.contractingDiagonal (y ^ k) ∈ C.standardLevi P :=
    C.torus_le_standardLevi P (C.contractingDiagonal_mem_T _)
  let φ := normalizerConj (C.radicalFiltration P 0)
    ⟨C.contractingDiagonal (y ^ k), C.mem_normalizer_radicalFiltration P ht 0⟩
  let V := levelOfClosedSubgroup C.K (C.radicalFiltration P 0) hclosed
  refine ⟨V.openSubgroup.comap φ.toMonoidHom φ.continuous, ?_, hk⟩
  exact φ.toHomeomorph.isCompact_preimage.mpr V.isCompact

/-! ### Continuity and openness of the layer coordinates -/

omit [CharZero F] [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem continuous_scalarMatrix : Continuous (C.scalarMatrix : F → C.unitary.R) := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simp only [scalarMatrix_apply, h, ite_true]
    exact (continuous_apply w).comp C.scalar_closedEmbedding.continuous
  · simp [h, continuous_const]

omit [CharZero F] [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem continuousSMul : ContinuousSMul F C.unitary.R := by
  constructor
  have h : (fun p : F × C.unitary.R => p.1 • p.2) = fun p => C.scalarMatrix p.1 * p.2 :=
    funext fun p => Algebra.smul_def p.1 p.2
  rw [h]
  exact (C.continuous_scalarMatrix.comp continuous_fst).mul continuous_snd

omit [CharZero F] [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem continuous_layerPart (k : ℕ) : Continuous (C.layerPart P k) := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  change Continuous fun X : C.unitary.R =>
    if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · simpa [h] using (continuous_apply w).matrix_elem i j
  · simp [h, continuous_const]

omit [CharZero F] [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem continuous_layerVector (r : ℕ) : Continuous (C.layerVector P r) :=
  (C.continuous_layerPart P r).comp
    ((Units.continuous_val.comp C.continuous_matrixUnit).sub continuous_const)

omit [CharZero F] [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem continuous_geomInv : Continuous (C.geomInv : C.unitary.R → C.unitary.R) :=
  continuous_finsetSum _ fun k _ => continuous_id.pow k

omit [CharZero F] [IsTopologicalRing F] [T2Space F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem continuous_cayley (r : ℕ) :
    Continuous fun Y : C.skewLayer P r => C.cayley P Y.2 := by
  have hN : Continuous fun Y : C.skewLayer P r => (2 : F)⁻¹ • (Y : C.unitary.R) := by
    have h : Continuous fun Y : C.skewLayer P r => C.scalarMatrix (2 : F)⁻¹ * (Y : C.unitary.R) :=
      continuous_const.mul continuous_subtype_val
    exact h.congr fun Y => (Algebra.smul_def _ _).symm
  have hu : Continuous fun Y : C.skewLayer P r =>
      C.cayleyUnit P (C.upperBlocks_of_mem_skewLayer P Y.2) := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun Y : C.skewLayer P r =>
        (1 - -((2 : F)⁻¹ • (Y : C.unitary.R))) * C.geomInv ((2 : F)⁻¹ • (Y : C.unitary.R))
      exact (continuous_const.sub hN.neg).mul (C.continuous_geomInv.comp hN)
    · change Continuous fun Y : C.skewLayer P r =>
        (1 - (2 : F)⁻¹ • (Y : C.unitary.R)) * C.geomInv (-((2 : F)⁻¹ • (Y : C.unitary.R)))
      exact (continuous_const.sub hN).mul (C.continuous_geomInv.comp hN.neg)
  exact continuous_induced_rng.mpr (hu.prodMk continuous_const)

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

omit [CharZero F] in
theorem continuous_layerCoord (r : ℕ) : Continuous (C.layerCoord P r) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let := C.continuousSMul
  have hv : Continuous fun g : C.radicalFiltration P r =>
      (⟨C.layerVector P r g, C.layerVector_mem_skewLayer P g.2⟩ : C.skewLayer P r) :=
    ((C.continuous_layerVector P r).comp continuous_subtype_val).subtype_mk _
  exact (LinearMap.continuous_of_finiteDimensional
    (C.layerBasis P r).equivFun.toLinearMap).comp hv

omit [NeZero n] in
theorem continuous_layerSection (r : ℕ) : Continuous (C.layerSection P r) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let := C.continuousSMul
  have he : Continuous (C.layerBasis P r).equivFun.symm :=
    LinearMap.continuous_of_finiteDimensional (C.layerBasis P r).equivFun.symm.toLinearMap
  exact continuous_induced_rng.mpr ((C.continuous_cayley P r).comp he)

theorem isOpenMap_layerCoord (r : ℕ) : IsOpenMap (C.layerCoord P r) :=
  GroupScheme.Dynamic.GradedCoordinates.isOpenMap_of_continuous_section (C.layerCoord P r)
    (C.layerCoord_mul P r) (C.layerSection P r) (C.continuous_layerSection P r)
    (C.layerCoord_layerSection P r)

end SimilitudeModel

end Langlands.BaseChange.Unitary
