import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingFiltration
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ParabolicModulus
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Layers of the parabolic radical over a commutative ring

For a similitude model over a commutative multiplier ring `S` in which `2` is invertible,
every skew-adjoint matrix at block distance exactly `r + 1` is the layer vector of an element
of the `r`-th step of the block-distance filtration of the parabolic radical: the Cayley
element `(1 + Y/2)(1 - Y/2)⁻¹` is a unitary element whose layer vector is `Y`. For a
non-archimedean local field `k` mapping continuously to `S`, with the matrix algebra finite
dimensional over `k`, the layer vectors have continuous, open, additive `k`-coordinates. -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

/-! ### Powers of block-nilpotent matrices -/

theorem pow_succ_mem_ringUpperBlocks {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r)
    (m : ℕ) : X ^ (m + 1) ∈ C.ringUpperBlocks P (m * (r + 1) + r) := by
  induction m with
  | zero => simpa using hX
  | succ m ih =>
    rw [pow_succ, show (m + 1) * (r + 1) + r = m * (r + 1) + r + r + 1 by ring]
    exact C.ringUpperBlocks_mul_mem P ih hX

theorem pow_succ_mem_ringUpperBlocks_self {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r)
    (m : ℕ) : X ^ (m + 1) ∈ C.ringUpperBlocks P r :=
  C.ringUpperBlocks_anti P (Nat.le_add_left r _) (C.pow_succ_mem_ringUpperBlocks P hX m)

theorem pow_eq_zero_of_mem_ringUpperBlocks {r : ℕ} {X : C.unitary.R}
    (hX : X ∈ C.ringUpperBlocks P r) : X ^ (n + 1) = 0 := by
  have hle : n ≤ n * (r + 1) + r :=
    le_add_right (Nat.le_mul_of_pos_right n (Nat.succ_pos r))
  have h := C.ringUpperBlocks_anti P hle (C.pow_succ_mem_ringUpperBlocks P hX n)
  rwa [C.ringUpperBlocks_eq_bot, Submodule.mem_bot] at h

/-- The finite geometric series `∑_{k ≤ n} X^k`. -/
def ringGeomInv (X : C.unitary.R) : C.unitary.R := ∑ k ∈ Finset.range (n + 1), X ^ k

theorem mul_ringGeomInv {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r) :
    (1 - X) * C.ringGeomInv X = 1 := by
  rw [ringGeomInv, mul_neg_geom_sum, C.pow_eq_zero_of_mem_ringUpperBlocks P hX, sub_zero]

theorem ringGeomInv_mul {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r) :
    C.ringGeomInv X * (1 - X) = 1 := by
  rw [ringGeomInv, geom_sum_mul_neg, C.pow_eq_zero_of_mem_ringUpperBlocks P hX, sub_zero]

theorem mul_ringGeomInv_mem_ringUpperBlocks {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r) :
    X * C.ringGeomInv X ∈ C.ringUpperBlocks P r := by
  rw [ringGeomInv, Finset.mul_sum]
  exact Submodule.sum_mem _ fun k _ => by
    rw [← pow_succ']
    exact C.pow_succ_mem_ringUpperBlocks_self P hX k

theorem commute_ringGeomInv (X : C.unitary.R) : Commute X (C.ringGeomInv X) :=
  Commute.sum_right _ _ _ fun k _ => (Commute.refl X).pow_right k

/-- The unit `1 - X` for a matrix `X` supported strictly above the diagonal blocks. -/
def ringOneSubUnit {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r) : C.H :=
  ⟨1 - X, C.ringGeomInv X, C.mul_ringGeomInv P hX, C.ringGeomInv_mul P hX⟩

theorem ringOneSubUnit_val {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r) :
    (C.ringOneSubUnit P hX).val = 1 - X := rfl

theorem ringOneSubUnit_inv_val {r : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P r) :
    ((C.ringOneSubUnit P hX)⁻¹).val = C.ringGeomInv X := rfl

/-! ### The adjoint of polynomial expressions -/

theorem ring_adjoint_pow (X : C.unitary.R) (k : ℕ) : C.adjoint (X ^ k) = C.adjoint X ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, C.adjoint.apply_one]
  | succ k ih => rw [pow_succ, C.adjoint.apply_mul, ih, ← pow_succ']

theorem adjoint_ringGeomInv (X : C.unitary.R) : C.adjoint (C.ringGeomInv X) = C.ringGeomInv (C.adjoint X) := by
  change C.adjoint.linear (∑ k ∈ Finset.range (n + 1), X ^ k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => C.ring_adjoint_pow X k

/-! ### The Cayley element of a skew-adjoint layer matrix -/

variable [Invertible (2 : S)]

theorem half_smul_mem_ringUpperBlocks {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringUpperBlocks P r) :
    (⅟2 : S) • Y ∈ C.ringUpperBlocks P r :=
  Submodule.smul_mem _ _ hY

theorem neg_half_smul_mem_ringUpperBlocks {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringUpperBlocks P r) :
    -((⅟2 : S) • Y) ∈ C.ringUpperBlocks P r :=
  neg_mem (C.half_smul_mem_ringUpperBlocks P hY)

/-- The unit `(1 + Y/2)(1 - Y/2)⁻¹`. -/
def ringCayleyUnit {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringUpperBlocks P r) : C.H :=
  C.ringOneSubUnit P (C.neg_half_smul_mem_ringUpperBlocks P hY) *
    (C.ringOneSubUnit P (C.half_smul_mem_ringUpperBlocks P hY))⁻¹

theorem ring_half_add_half (Y : C.unitary.R) : (⅟2 : S) • Y + (⅟2 : S) • Y = Y := by
  rw [← add_smul, invOf_two_add_invOf_two, one_smul]

theorem ringCayleyUnit_val_sub_one {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringUpperBlocks P r) :
    (C.ringCayleyUnit P hY).val - 1 = Y * C.ringGeomInv ((⅟2 : S) • Y) := by
  have h := C.mul_ringGeomInv P (C.half_smul_mem_ringUpperBlocks P hY)
  rw [ringCayleyUnit, Units.val_mul, ringOneSubUnit_val, ringOneSubUnit_inv_val]
  calc (1 - -((⅟2 : S) • Y)) * C.ringGeomInv ((⅟2 : S) • Y) - 1
      = (1 - -((⅟2 : S) • Y)) * C.ringGeomInv ((⅟2 : S) • Y) -
          (1 - (⅟2 : S) • Y) * C.ringGeomInv ((⅟2 : S) • Y) := by rw [h]
    _ = Y * C.ringGeomInv ((⅟2 : S) • Y) := by
      rw [← sub_mul, sub_sub_sub_cancel_left, sub_neg_eq_add, C.ring_half_add_half]

theorem ringCayleyUnit_sub_one_mem {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringUpperBlocks P r) :
    (C.ringCayleyUnit P hY).val - 1 - Y ∈ C.ringUpperBlocks P (r + 1) := by
  have hN := C.half_smul_mem_ringUpperBlocks P hY
  have hS : C.ringGeomInv ((⅟2 : S) • Y) = 1 + (⅟2 : S) • Y * C.ringGeomInv ((⅟2 : S) • Y) := by
    have h := C.mul_ringGeomInv P hN
    rw [sub_mul, one_mul] at h
    exact eq_add_of_sub_eq h
  rw [C.ringCayleyUnit_val_sub_one P hY, hS, mul_add, mul_one, add_sub_cancel_left]
  exact C.ringUpperBlocks_anti P (by omega)
    (C.ringUpperBlocks_mul_mem P hY (C.mul_ringGeomInv_mem_ringUpperBlocks P hN))

theorem ringCayleyUnit_mul_adjoint {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringUpperBlocks P r)
    (hskew : C.adjoint Y = -Y) :
    (C.ringCayleyUnit P hY).val * C.adjoint (C.ringCayleyUnit P hY).val = 1 := by
  set N : C.unitary.R := (⅟2 : S) • Y with hNdef
  have hN : C.adjoint N = -N := by
    rw [hNdef, C.adjoint.apply_smul, hskew, smul_neg]
  have h1 : C.adjoint (1 - -N) = 1 - N := by
    rw [show C.adjoint (1 - -N) = C.adjoint 1 - C.adjoint (-N) from
        C.adjoint.linear.map_sub _ _, C.adjoint.apply_one,
      show C.adjoint (-N) = -C.adjoint N from C.adjoint.linear.map_neg _, hN, neg_neg]
  have hadj : C.adjoint (C.ringCayleyUnit P hY).val = C.ringGeomInv (-N) * (1 - N) := by
    rw [ringCayleyUnit, Units.val_mul, ringOneSubUnit_val, ringOneSubUnit_inv_val, C.adjoint.apply_mul,
      C.adjoint_ringGeomInv, hN, h1]
  have hc : Commute (1 - N) (C.ringGeomInv (-N)) := by
    rw [sub_eq_add_neg]
    exact (Commute.one_left _).add_left (C.commute_ringGeomInv (-N))
  have hinv : ((C.ringCayleyUnit P hY)⁻¹).val = (1 - N) * C.ringGeomInv (-N) := by
    rw [ringCayleyUnit, mul_inv_rev, inv_inv, Units.val_mul, ringOneSubUnit_val, ringOneSubUnit_inv_val]
  rw [hadj, ← hc.eq, ← hinv, Units.mul_inv]

omit [Invertible (2 : S)] in
theorem ringLayerBlocks_le_ringUpperBlocks_self (r : ℕ) : C.ringLayerBlocks P r ≤ C.ringUpperBlocks P r := by
  rw [C.ringUpperBlocks_eq_layer_sup P r]
  exact le_sup_left

omit [Invertible (2 : S)] in
theorem ringUpperBlocks_of_mem_ringSkewLayer {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringSkewLayer P r) :
    Y ∈ C.ringUpperBlocks P r :=
  C.ringLayerBlocks_le_ringUpperBlocks_self P r hY.1

/-- The similitude with matrix component `(1 + Y/2)(1 - Y/2)⁻¹` and multiplier one, for a
skew-adjoint layer matrix `Y`. -/
def ringCayley {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringSkewLayer P r) : C.G :=
  ⟨(C.ringCayleyUnit P (C.ringUpperBlocks_of_mem_ringSkewLayer P hY), 1),
    (C.adjoint.mem_similitudes_iff _).mpr (by
      change (C.ringCayleyUnit P (C.ringUpperBlocks_of_mem_ringSkewLayer P hY)).val *
          C.adjoint (C.ringCayleyUnit P (C.ringUpperBlocks_of_mem_ringSkewLayer P hY)).val =
        algebraMap S C.unitary.R ((1 : Sˣ) : S)
      rw [C.ringCayleyUnit_mul_adjoint P _ (C.mem_ringSkewSubmodule.mp hY.2), Units.val_one, map_one])⟩

theorem matrixUnit_ringCayley {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringSkewLayer P r) :
    C.matrixUnit (C.ringCayley P hY) = C.ringCayleyUnit P (C.ringUpperBlocks_of_mem_ringSkewLayer P hY) := rfl

theorem ringCayley_mem_ringRadicalFiltration {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringSkewLayer P r) :
    C.ringCayley P hY ∈ C.ringRadicalFiltration P r := by
  rw [C.mem_ringRadicalFiltration_iff, C.matrixUnit_ringCayley]
  have h := add_mem (C.ringUpperBlocks_anti P (Nat.le_succ r)
    (C.ringCayleyUnit_sub_one_mem P (C.ringUpperBlocks_of_mem_ringSkewLayer P hY)))
    (C.ringUpperBlocks_of_mem_ringSkewLayer P hY)
  rwa [sub_add_cancel] at h

theorem ringLayerVector_ringCayley {r : ℕ} {Y : C.unitary.R} (hY : Y ∈ C.ringSkewLayer P r) :
    C.ringLayerVector P r (C.ringCayley P hY) = Y := by
  unfold ringLayerVector
  rw [C.matrixUnit_ringCayley, ← sub_add_cancel
      ((C.ringCayleyUnit P (C.ringUpperBlocks_of_mem_ringSkewLayer P hY)).val - 1) Y, map_add,
    C.ringLayerPart_eq_zero P (C.ringCayleyUnit_sub_one_mem P _), zero_add, C.ringLayerPart_of_mem P hY.1]


/-! ### Compact open subgroups of the radical -/

section Topology

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

omit [Invertible (2 : S)] in
/-- Every element of the parabolic radical lies in a compact open subgroup of it: a
contracting diagonal element conjugates it into the hyperspecial level. -/
theorem ring_exists_isCompact_openSubgroup (y : Sˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Sˣ) : S)) atTop (𝓝 0))
    (x : C.ringRadicalFiltration P 0) :
    ∃ U : OpenSubgroup (C.ringRadicalFiltration P 0),
      IsCompact (U : Set (C.ringRadicalFiltration P 0)) ∧ x ∈ U := by
  have hclosed : IsClosed (C.ringRadicalFiltration P 0 : Set C.G) := by
    rw [C.ringRadicalFiltration_zero P]
    exact C.isClosed_parabolicRadical P
  have hxN : (x : C.G) ∈ C.N :=
    C.parabolicRadical_le_N P (by rw [← C.ringRadicalFiltration_zero P]; exact x.2)
  obtain ⟨k, hk⟩ := (C.eventually_contractingDiagonal_conj_mem_K y hy hxN).exists
  have ht : C.contractingDiagonal (y ^ k) ∈ C.standardLevi P :=
    C.torus_le_standardLevi P (C.contractingDiagonal_mem_T _)
  let φ := normalizerConj (C.ringRadicalFiltration P 0)
    ⟨C.contractingDiagonal (y ^ k), C.mem_normalizer_ringRadicalFiltration P ht 0⟩
  let V := levelOfClosedSubgroup C.K (C.ringRadicalFiltration P 0) hclosed
  refine ⟨V.openSubgroup.comap φ.toMonoidHom φ.continuous, ?_, hk⟩
  exact φ.toHomeomorph.isCompact_preimage.mpr V.isCompact

end Topology

/-! ### Continuity of the layer vectors and of the Cayley elements -/

omit [Invertible (2 : S)] in
theorem ring_continuous_scalarMatrix : Continuous (C.scalarMatrix : S → C.unitary.R) := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simp only [scalarMatrix_apply, h, ite_true]
    exact (continuous_apply w).comp C.scalar_closedEmbedding.continuous
  · simp [h, continuous_const]

omit [Invertible (2 : S)] in
theorem continuous_ringLayerPart (k : ℕ) : Continuous (C.ringLayerPart P k) := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  change Continuous fun X : C.unitary.R =>
    if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · simpa [h] using (continuous_apply w).matrix_elem i j
  · simp [h, continuous_const]

omit [Invertible (2 : S)] in
theorem continuous_ringLayerVector [IsTopologicalRing S] [T2Space S] [NeZero n] (r : ℕ) :
    Continuous (C.ringLayerVector P r) :=
  (C.continuous_ringLayerPart P r).comp
    ((Units.continuous_val.comp C.continuous_matrixUnit).sub continuous_const)

omit [Invertible (2 : S)] in
theorem continuous_ringGeomInv : Continuous (C.ringGeomInv : C.unitary.R → C.unitary.R) :=
  continuous_finsetSum _ fun k _ => continuous_id.pow k

theorem continuous_ringCayley [IsTopologicalRing S] (r : ℕ) :
    Continuous fun Y : C.ringSkewLayer P r => C.ringCayley P Y.2 := by
  have hN : Continuous fun Y : C.ringSkewLayer P r => (⅟2 : S) • (Y : C.unitary.R) := by
    have h : Continuous fun Y : C.ringSkewLayer P r => C.scalarMatrix (⅟2 : S) * (Y : C.unitary.R) :=
      continuous_const.mul continuous_subtype_val
    exact h.congr fun Y => (Algebra.smul_def _ _).symm
  have hu : Continuous fun Y : C.ringSkewLayer P r =>
      C.ringCayleyUnit P (C.ringUpperBlocks_of_mem_ringSkewLayer P Y.2) := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun Y : C.ringSkewLayer P r =>
        (1 - -((⅟2 : S) • (Y : C.unitary.R))) * C.ringGeomInv ((⅟2 : S) • (Y : C.unitary.R))
      exact (continuous_const.sub hN.neg).mul (C.continuous_ringGeomInv.comp hN)
    · change Continuous fun Y : C.ringSkewLayer P r =>
        (1 - (⅟2 : S) • (Y : C.unitary.R)) * C.ringGeomInv (-((⅟2 : S) • (Y : C.unitary.R)))
      exact (continuous_const.sub hN).mul (C.continuous_ringGeomInv.comp hN.neg)
  exact continuous_induced_rng.mpr (hu.prodMk continuous_const)

/-! ### Layer coordinates over a subfield of scalars -/

section Coordinates

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  (k : Type*) [Field k] [Algebra k S] [Module k C.unitary.R] [IsScalarTower k S C.unitary.R]

/-- The `r`-th skew-adjoint layer as a `k`-vector space. -/
abbrev ringSkewLayerScalars (r : ℕ) : Submodule k C.unitary.R :=
  (C.ringSkewLayer P r).restrictScalars k

/-- The `k`-dimension of the `r`-th skew-adjoint layer. -/
abbrev ringLayerDim (r : ℕ) : ℕ := Module.finrank k (C.ringSkewLayerScalars P k r)

variable [FiniteDimensional k C.unitary.R]

/-- The fixed `k`-basis of the `r`-th skew-adjoint layer. -/
abbrev ringLayerBasis (r : ℕ) :
    Module.Basis (Fin (C.ringLayerDim P k r)) k (C.ringSkewLayerScalars P k r) :=
  Module.finBasis k (C.ringSkewLayerScalars P k r)

/-- The `k`-coordinates of the layer vector of an element of the `r`-th filtration step. -/
def ringLayerCoord (r : ℕ) (g : C.ringRadicalFiltration P r) : Fin (C.ringLayerDim P k r) → k :=
  (C.ringLayerBasis P k r).equivFun ⟨C.ringLayerVector P r g, C.ringLayerVector_mem_ringSkewLayer P g.2⟩

omit [Invertible (2 : S)] in
theorem ringLayerCoord_mul (r : ℕ) (x y : C.ringRadicalFiltration P r) :
    C.ringLayerCoord P k r (x * y) = C.ringLayerCoord P k r x + C.ringLayerCoord P k r y := by
  unfold ringLayerCoord
  rw [← map_add]
  congr 1
  exact Subtype.ext (C.ringLayerVector_mul P x.2 y.2)

omit [Invertible (2 : S)] in
theorem ringLayerCoord_eq_zero_iff (r : ℕ) (x : C.ringRadicalFiltration P r) :
    C.ringLayerCoord P k r x = 0 ↔ (x : C.G) ∈ C.ringRadicalFiltration P (r + 1) := by
  unfold ringLayerCoord
  rw [LinearEquiv.map_eq_zero_iff, ← C.ringLayerVector_eq_zero_iff P x.2]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The section of the layer coordinates given by Cayley elements. -/
def ringLayerSection (r : ℕ) (v : Fin (C.ringLayerDim P k r) → k) : C.ringRadicalFiltration P r :=
  ⟨C.ringCayley P ((C.ringLayerBasis P k r).equivFun.symm v).2,
    C.ringCayley_mem_ringRadicalFiltration P ((C.ringLayerBasis P k r).equivFun.symm v).2⟩

theorem ringLayerCoord_ringLayerSection (r : ℕ) (v : Fin (C.ringLayerDim P k r) → k) :
    C.ringLayerCoord P k r (C.ringLayerSection P k r v) = v :=
  (congrArg (C.ringLayerBasis P k r).equivFun
    (Subtype.ext (C.ringLayerVector_ringCayley P ((C.ringLayerBasis P k r).equivFun.symm v).2))).trans
    (LinearEquiv.apply_symm_apply _ v)

theorem ringLayerCoord_surjective (r : ℕ) : Function.Surjective (C.ringLayerCoord P k r) :=
  fun v => ⟨C.ringLayerSection P k r v, C.ringLayerCoord_ringLayerSection P k r v⟩

omit [Invertible (2 : S)] [IsTopologicalRing S] [T2Space S] [NeZero n]
  [FiniteDimensional k C.unitary.R] in
/-- The scalar action of `k` on the matrix algebra is continuous when `k → S` is. -/
theorem ringContinuousSMul [TopologicalSpace k] (hk : Continuous (algebraMap k S)) :
    ContinuousSMul k C.unitary.R := by
  constructor
  have h : (fun p : k × C.unitary.R => p.1 • p.2) =
      fun p => C.scalarMatrix (algebraMap k S p.1) * p.2 :=
    funext fun p => by rw [← algebraMap_smul S p.1 p.2, Algebra.smul_def]; rfl
  rw [h]
  exact ((C.ring_continuous_scalarMatrix.comp hk).comp continuous_fst).mul continuous_snd

variable [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k]

omit [Invertible (2 : S)] in
theorem continuous_ringLayerCoord (hk : Continuous (algebraMap k S)) (r : ℕ) :
    Continuous (C.ringLayerCoord P k r) := by
  let : NontriviallyNormedField k := LocalGalois.localNormedField k
  let : CompleteSpace k := LocalGalois.localNormedField_complete k
  let := C.ringContinuousSMul k hk
  have hv : Continuous fun g : C.ringRadicalFiltration P r =>
      (⟨C.ringLayerVector P r g, C.ringLayerVector_mem_ringSkewLayer P g.2⟩ :
        C.ringSkewLayerScalars P k r) :=
    ((C.continuous_ringLayerVector P r).comp continuous_subtype_val).subtype_mk _
  exact (LinearMap.continuous_of_finiteDimensional
    (C.ringLayerBasis P k r).equivFun.toLinearMap).comp hv

omit [NeZero n] [T2Space S] in
theorem continuous_ringLayerSection (hk : Continuous (algebraMap k S)) (r : ℕ) :
    Continuous (C.ringLayerSection P k r) := by
  let : NontriviallyNormedField k := LocalGalois.localNormedField k
  let : CompleteSpace k := LocalGalois.localNormedField_complete k
  let := C.ringContinuousSMul k hk
  have he : Continuous (C.ringLayerBasis P k r).equivFun.symm :=
    LinearMap.continuous_of_finiteDimensional (C.ringLayerBasis P k r).equivFun.symm.toLinearMap
  have hc : Continuous fun Y : C.ringSkewLayerScalars P k r => C.ringCayley P Y.2 :=
    (C.continuous_ringCayley P r).comp
      (f := fun Y : C.ringSkewLayerScalars P k r => (⟨Y.1, Y.2⟩ : C.ringSkewLayer P r))
      (continuous_subtype_val.subtype_mk _)
  exact continuous_induced_rng.mpr (hc.comp he)

theorem isOpenMap_ringLayerCoord (hk : Continuous (algebraMap k S)) (r : ℕ) :
    IsOpenMap (C.ringLayerCoord P k r) :=
  GroupScheme.Dynamic.GradedCoordinates.isOpenMap_of_continuous_section (C.ringLayerCoord P k r)
    (C.ringLayerCoord_mul P k r) (C.ringLayerSection P k r) (C.continuous_ringLayerSection P k hk r)
    (C.ringLayerCoord_ringLayerSection P k r)

end Coordinates

end SimilitudeModel

end Langlands.BaseChange.Unitary
