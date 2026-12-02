import Langlands.Algebra.LocalDivisionResidue
import Langlands.Algebra.LocalDivisionIntegerLattice
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The valuation lattices of a central division algebra over a local field

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra over
`K`, with the module topology over `K`. Write `v = localReducedNormIntValuation K D` for the
reduced-norm valuation with values in `ℤᵐ⁰`, and `ordD x = -log (v x)` for the corresponding
integer order (with `ordD 0 = 0`). For `j : ℤ` the set `lattice K D j = {x | v x ≤ exp (-j)}`,
consisting of `0` and the nonzero elements of order at least `j`, is an additive subgroup. The module proves that these subgroups are open and compact,
that they decrease to `0` (every neighbourhood of `0` contains one of them), that their product
is contained in the lattice of the summed index, and that the shells `{x ≠ 0 | ordD x = j}` are
open. -/

noncomputable section

open ValuativeRel Topology
open scoped WithZero

namespace Langlands.CentralDivision

universe u

variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- The integer order `-log v(x)` of the reduced-norm valuation `v` of `D` (`0` at `x = 0`). -/
def ordD (x : D) : ℤ := -WithZero.log (localReducedNormIntValuation K D x)

/-- The additive subgroup of the elements `x` of `D` with `v x ≤ exp (-j)`: `0` and the nonzero
elements of order at least `j`. -/
def lattice (j : ℤ) : AddSubgroup D where
  carrier := {x | localReducedNormIntValuation K D x ≤ WithZero.exp (-j)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change localReducedNormIntValuation K D (x + y) ≤ WithZero.exp (-j)
    exact le_trans (Valuation.map_add _ x y) (max_le hx hy)
  neg_mem' {x} hx := by
    change localReducedNormIntValuation K D (-x) ≤ WithZero.exp (-j)
    rw [Valuation.map_neg]
    exact hx

variable {K D}

/-- Membership in a lattice, in terms of the valuation. -/
theorem mem_lattice {j : ℤ} {x : D} :
    x ∈ lattice K D j ↔ localReducedNormIntValuation K D x ≤ WithZero.exp (-j) := Iff.rfl

/-- A nonzero element has valuation `exp (-ordD x)`. -/
theorem localReducedNormIntValuation_eq_exp {x : D} (hx : x ≠ 0) :
    localReducedNormIntValuation K D x = WithZero.exp (-ordD K D x) := by
  rw [ordD, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

/-- A nonzero element lies in the lattice of index `j` exactly when its order is at least `j`. -/
theorem mem_lattice_iff_of_ne_zero {j : ℤ} {x : D} (hx : x ≠ 0) :
    x ∈ lattice K D j ↔ j ≤ ordD K D x := by
  rw [mem_lattice, localReducedNormIntValuation_eq_exp hx, WithZero.exp_le_exp, neg_le_neg_iff]

theorem ordD_mul {x y : D} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordD K D (x * y) = ordD K D x + ordD K D y := by
  have h1 := localReducedNormIntValuation_eq_exp (K := K) hx
  have h2 := localReducedNormIntValuation_eq_exp (K := K) hy
  have h3 := localReducedNormIntValuation_eq_exp (K := K) (mul_ne_zero hx hy)
  rw [map_mul, h1, h2, ← WithZero.exp_add] at h3
  have := WithZero.exp_injective h3
  linarith

theorem ordD_one : ordD K D (1 : D) = 0 := by
  rw [ordD, map_one]
  simp

theorem ordD_inv {x : D} (hx : x ≠ 0) : ordD K D x⁻¹ = -ordD K D x := by
  have h := ordD_mul (K := K) hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ordD_one] at h
  linarith

theorem lattice_antitone {i j : ℤ} (hij : i ≤ j) : lattice K D j ≤ lattice K D i := by
  intro x hx
  exact le_trans hx (WithZero.exp_le_exp.mpr (neg_le_neg hij))

/-- The product of an element of `lattice K D i` and an element of `lattice K D j` lies in
`lattice K D (i + j)`. -/
theorem mul_mem_lattice {i j : ℤ} {x y : D} (hx : x ∈ lattice K D i) (hy : y ∈ lattice K D j) :
    x * y ∈ lattice K D (i + j) := by
  rw [mem_lattice, map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem mem_lattice_ordD (x : D) : x ∈ lattice K D (ordD K D x) := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  · exact (mem_lattice_iff_of_ne_zero hx).mpr le_rfl

theorem not_mem_lattice_ordD_add_one {x : D} (hx : x ≠ 0) :
    x ∉ lattice K D (ordD K D x + 1) := by
  rw [mem_lattice_iff_of_ne_zero hx]
  omega

theorem mem_lattice_zero_iff_le_one {x : D} :
    x ∈ lattice K D 0 ↔ localReducedNormValuation K D x ≤ 1 := by
  rw [mem_lattice, neg_zero, WithZero.exp_zero, ← map_one (localReducedNormIntValuation K D),
    localReducedNormIntValuation_le_iff, map_one]

/-- The `ℤᵐ⁰`-valued reduced-norm valuation of `x`, raised to the reduced degree, is the image of
the base valuation of the regular norm `Algebra.norm K x`. -/
theorem localReducedNormIntValuation_pow (x : D) :
    localReducedNormIntValuation K D x ^ CentralSimple.reducedDegree K D =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (Algebra.norm K x)) := by
  rw [valuation_regularNorm_eq_localReducedNormValuation_pow, map_pow]
  rfl

/-- Adding an element of `lattice K D (ordD x + 1)` to a nonzero `x` does not change its
valuation. -/
theorem valuation_add_of_mem {x t : D} (hx : x ≠ 0) (ht : t ∈ lattice K D (ordD K D x + 1)) :
    localReducedNormIntValuation K D (x + t) = localReducedNormIntValuation K D x := by
  apply Valuation.map_add_eq_of_lt_left
  refine lt_of_le_of_lt ht ?_
  rw [localReducedNormIntValuation_eq_exp hx, WithZero.exp_lt_exp]
  omega

theorem add_ne_zero_of_mem {x t : D} (hx : x ≠ 0) (ht : t ∈ lattice K D (ordD K D x + 1)) :
    x + t ≠ 0 := by
  intro h
  have := valuation_add_of_mem hx ht
  rw [h, map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr hx this.symm

theorem ordD_add_of_mem {x t : D} (hx : x ≠ 0) (ht : t ∈ lattice K D (ordD K D x + 1)) :
    ordD K D (x + t) = ordD K D x := by
  simp only [ordD, valuation_add_of_mem hx ht]

theorem one_mem_lattice_zero : (1 : D) ∈ lattice K D 0 := by
  rw [mem_lattice, map_one, neg_zero, WithZero.exp_zero]

theorem pow_mem_lattice {u : D} (hu : u ∈ lattice K D 1) (m : ℕ) :
    u ^ m ∈ lattice K D m := by
  induction m with
  | zero => simpa using one_mem_lattice_zero (K := K) (D := D)
  | succ k ih =>
    rw [pow_succ]
    have := mul_mem_lattice ih hu
    simpa [Nat.cast_succ] using this

variable (K D) in
/-- The shell of the nonzero elements of order exactly `j` (`mem_shell`). -/
def shell (j : ℤ) : Set D := (lattice K D j : Set D) \ (lattice K D (j + 1) : Set D)

theorem mem_shell {j : ℤ} {x : D} : x ∈ shell K D j ↔ x ≠ 0 ∧ ordD K D x = j := by
  by_cases hx : x = 0
  · subst hx
    simp [shell]
  · simp only [shell, Set.mem_sdiff, SetLike.mem_coe, mem_lattice_iff_of_ne_zero hx, ne_eq, hx,
      not_false_eq_true, true_and]
    omega

theorem valuation_eq_one_of_sub_one_mem {ℓ : ℕ} {u : D}
    (hu : u - 1 ∈ lattice K D ((ℓ : ℤ) + 1)) : localReducedNormIntValuation K D u = 1 := by
  have hlt : localReducedNormIntValuation K D (u - 1) < 1 := by
    refine lt_of_le_of_lt hu ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have := Valuation.map_one_add_of_lt (localReducedNormIntValuation K D) hlt
  simpa using this

variable (K D) in
/-- The principal congruence subgroup `1 + lattice (ℓ + 1)` of `Dˣ`. -/
def unitLattice (ℓ : ℕ) : Subgroup Dˣ where
  carrier := {u | (u : D) - 1 ∈ lattice K D ((ℓ : ℤ) + 1)}
  one_mem' := by
    show ((1 : Dˣ) : D) - 1 ∈ lattice K D ((ℓ : ℤ) + 1)
    simp
  mul_mem' {u v} hu hv := by
    show ((u * v : Dˣ) : D) - 1 ∈ lattice K D ((ℓ : ℤ) + 1)
    have h : ((u * v : Dˣ) : D) - 1 =
        ((u : D) - 1) * ((v : D) - 1) + ((u : D) - 1) + ((v : D) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [h]
    refine add_mem (add_mem ?_ hu) hv
    exact lattice_antitone (by omega) (mul_mem_lattice hu hv)
  inv_mem' {u} hu := by
    show ((u⁻¹ : Dˣ) : D) - 1 ∈ lattice K D ((ℓ : ℤ) + 1)
    have h : ((u⁻¹ : Dˣ) : D) - 1 = -(((u⁻¹ : Dˣ) : D) * ((u : D) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one]; abel
    rw [h]
    refine neg_mem ?_
    have hv : localReducedNormIntValuation K D (u : D) = 1 := valuation_eq_one_of_sub_one_mem hu
    have hinv : ((u⁻¹ : Dˣ) : D) ∈ lattice K D 0 := by
      rw [mem_lattice, neg_zero, WithZero.exp_zero, Units.val_inv_eq_inv_val, map_inv₀, hv,
        inv_one]
    simpa using mul_mem_lattice hinv hu

theorem mem_unitLattice {ℓ : ℕ} {u : Dˣ} :
    u ∈ unitLattice K D ℓ ↔ (u : D) - 1 ∈ lattice K D ((ℓ : ℤ) + 1) := Iff.rfl

theorem unitLattice_antitone {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : unitLattice K D ℓ' ≤ unitLattice K D ℓ :=
  fun _ hu => mem_unitLattice.mpr (lattice_antitone (by omega) (mem_unitLattice.mp hu))

theorem ordD_unit_of_mem_unitLattice {ℓ : ℕ} {u : Dˣ} (hu : u ∈ unitLattice K D ℓ) :
    ordD K D (u : D) = 0 := by
  have hv := valuation_eq_one_of_sub_one_mem (mem_unitLattice.mp hu)
  rw [ordD, hv]
  simp

section Topology

variable [TopologicalSpace D] [IsModuleTopology K D]

omit [Algebra.IsCentral K D] in
/-- The regular norm `x ↦ Algebra.norm K x` is continuous for the module topology. -/
theorem continuous_algebraNorm : Continuous (fun x : D => Algebra.norm K x) := by
  classical
  let b := Module.finBasis K D
  have h : (fun x : D => Algebra.norm K x) = fun x => (Algebra.leftMulMatrix b x).det := by
    funext x
    exact Algebra.norm_eq_matrix_det b x
  rw [h]
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp_rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact IsModuleTopology.continuous_of_linearMap
    ((b.coord i).comp (LinearMap.mulRight K (b j)))

theorem lattice_mem_nhds (j : ℤ) : (lattice K D j : Set D) ∈ 𝓝 (0 : D) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  let n := CentralSimple.reducedDegree K D
  have hn : 0 < n := CentralSimple.reducedDegree_pos K D
  let γ : ValueGroupWithZero K := e.symm (WithZero.exp (-j) ^ n)
  have hγ : γ ≠ 0 := by
    intro h
    have : WithZero.exp (-j) ^ n = 0 := by
      have := congrArg e h
      simp [γ] at this
    exact (pow_ne_zero n WithZero.exp_ne_zero) this
  have hball : {a : K | valuation K a < γ} ∈ 𝓝 (0 : K) :=
    (IsValuativeTopology.mem_nhds_zero_iff _).mpr ⟨Units.mk0 γ hγ, fun a ha => ha⟩
  have hcont : Filter.Tendsto (fun x : D => Algebra.norm K x) (𝓝 0) (𝓝 0) := by
    have := (continuous_algebraNorm (K := K) (D := D)).tendsto 0
    simpa only [Algebra.norm_zero] using this
  refine Filter.mem_of_superset (hcont hball) ?_
  intro x hx
  change valuation K (Algebra.norm K x) < γ at hx
  have h1 : e (valuation K (Algebra.norm K x)) < WithZero.exp (-j) ^ n := by
    have := (OrderIso.lt_symm_apply e.toOrderIso).mp hx
    exact this
  rw [← localReducedNormIntValuation_pow] at h1
  change localReducedNormIntValuation K D x ≤ WithZero.exp (-j)
  by_contra hlt
  exact absurd h1 (not_lt.mpr (pow_le_pow_left₀ zero_le (not_le.mp hlt).le n))

/-- The lattices are open. -/
theorem isOpen_lattice (j : ℤ) : IsOpen (lattice K D j : Set D) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  exact AddSubgroup.isOpen_of_mem_nhds _ (lattice_mem_nhds j)

theorem isClosed_lattice (j : ℤ) : IsClosed (lattice K D j : Set D) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  exact AddSubgroup.isClosed_of_isOpen _ (isOpen_lattice j)

/-- The integers `lattice K D 0` form a compact set: they are the image of a finite power of the
compact integers of `K` under a continuous linear map. -/
theorem isCompact_lattice_zero : IsCompact (lattice K D 0 : Set D) := by
  classical
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  let : Algebra 𝒪[K] D := Algebra.compHom D (algebraMap 𝒪[K] K)
  have hfin := localDivisionIntegerLattice_finite K D
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' 𝒪[K] (localDivisionIntegerLattice K D)
  let g : (Fin m → 𝒪[K]) → D := fun c => (f c : D)
  have hg : g = fun c => ∑ i, ((c i : 𝒪[K]) : K) •
      ((f fun j => if i = j then 1 else 0 : localDivisionIntegerLattice K D) : D) := by
    funext c
    simp only [g]
    rw [LinearMap.pi_apply_eq_sum_univ f c, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]
    rfl
  have hgc : Continuous g := by
    rw [hg]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_subtype_val.comp (continuous_apply i)).smul continuous_const)
  have hrange : Set.range g = (lattice K D 0 : Set D) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact mem_lattice_zero_iff_le_one.mpr (f c).2
    · intro hx
      obtain ⟨c, hc⟩ := hf ⟨x, mem_lattice_zero_iff_le_one.mp hx⟩
      exact ⟨c, by simp only [g, hc]⟩
  rw [← hrange]
  exact isCompact_range hgc

omit [TopologicalSpace D] [IsModuleTopology K D] in
/-- `lattice K D 1` has a nonzero element: the image of a scalar of valuation less than one. -/
theorem exists_ne_zero_mem_lattice_one : ∃ u : D, u ≠ 0 ∧ u ∈ lattice K D 1 := by
  obtain ⟨a, ha, hlt⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  refine ⟨algebraMap K D a, (map_ne_zero _).mpr ha, ?_⟩
  have hne : algebraMap K D a ≠ 0 := (map_ne_zero _).mpr ha
  have hlt' : localReducedNormIntValuation K D (algebraMap K D a) < 1 := by
    rw [localReducedNormIntValuation_algebraMap]
    have h1 : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K a) < 1 := by
      rw [← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)]
      exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).strictMono hlt
    exact pow_lt_one₀ zero_le h1 (CentralSimple.reducedDegree_pos K D).ne'
  rw [mem_lattice_iff_of_ne_zero hne]
  rw [localReducedNormIntValuation_eq_exp hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt'
  omega

/-- Every lattice is compact. -/
theorem isCompact_lattice (j : ℤ) : IsCompact (lattice K D j : Set D) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  obtain ⟨u, hu0, hu⟩ := exists_ne_zero_mem_lattice_one (K := K) (D := D)
  let m : ℕ := j.natAbs
  have hsub : (lattice K D j : Set D) ⊆
      (fun x => (u ^ m)⁻¹ * x) '' (lattice K D 0 : Set D) := by
    intro x hx
    refine ⟨u ^ m * x, ?_, ?_⟩
    · have := mul_mem_lattice (pow_mem_lattice hu m) hx
      exact lattice_antitone (show (0 : ℤ) ≤ m + j by omega) this
    · exact inv_mul_cancel_left₀ (pow_ne_zero m hu0) x
  exact (isCompact_lattice_zero.image (continuous_const.mul continuous_id)).of_isClosed_subset
    (isClosed_lattice j) hsub

omit [TopologicalSpace D] [IsModuleTopology K D] in
/-- The lattices of nonnegative index meet in `0`. -/
theorem iInter_lattice : (⋂ j : ℕ, (lattice K D j : Set D)) = {0} := by
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    have := h (ordD K D x + 1).toNat
    rw [mem_lattice_iff_of_ne_zero hx] at this
    omega
  · rintro rfl j
    exact zero_mem _

/-- Every neighbourhood of `0` contains a lattice. -/
theorem exists_lattice_subset {V : Set D} (hV : V ∈ 𝓝 (0 : D)) :
    ∃ j : ℕ, (lattice K D j : Set D) ⊆ V := by
  have hdir : Directed (· ⊇ ·) (fun j : ℕ => (lattice K D j : Set D)) := by
    intro i j
    refine ⟨max i j, fun x hx => ?_, fun x hx => ?_⟩
    · exact lattice_antitone (by exact_mod_cast le_max_left i j) hx
    · exact lattice_antitone (by exact_mod_cast le_max_right i j) hx
  have hU : V ∈ 𝓝ˢ (⋂ j : ℕ, (lattice K D j : Set D)) := by
    rw [iInter_lattice, nhdsSet_singleton]
    exact hV
  exact exists_subset_nhds_of_isCompact' hdir (fun j => isCompact_lattice j)
    (fun j => isClosed_lattice j) hU

/-- Every compact set lies in a lattice. -/
theorem exists_lattice_superset {S : Set D} (hS : IsCompact S) :
    ∃ j : ℕ, S ⊆ (lattice K D (-(j : ℤ)) : Set D) := by
  refine hS.elim_directed_cover (fun j : ℕ => (lattice K D (-(j : ℤ)) : Set D))
    (fun j => isOpen_lattice _) (fun x _ => ?_) ?_
  · refine Set.mem_iUnion.mpr ⟨(ordD K D x).natAbs, ?_⟩
    exact lattice_antitone (show -((ordD K D x).natAbs : ℤ) ≤ ordD K D x by omega)
      (mem_lattice_ordD x)
  · intro i j
    refine ⟨max i j, fun x hx => ?_, fun x hx => ?_⟩
    · exact lattice_antitone (by push_cast; omega) hx
    · exact lattice_antitone (by push_cast; omega) hx

theorem isOpen_shell (j : ℤ) : IsOpen (shell K D j) :=
  (isOpen_lattice j).sdiff (isClosed_lattice (j + 1))

theorem isOpen_unitLattice (ℓ : ℕ) : IsOpen (unitLattice K D ℓ : Set Dˣ) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  have h : (unitLattice K D ℓ : Set Dˣ) =
      (fun u : Dˣ => (u : D) - 1) ⁻¹' (lattice K D ((ℓ : ℤ) + 1) : Set D) := rfl
  rw [h]
  exact (isOpen_lattice _).preimage (Units.continuous_val.sub continuous_const)

/-- The principal congruence subgroups form a basis of neighbourhoods of `1` in `Dˣ`. -/
theorem exists_unitLattice_subset {W : Set Dˣ} (hW : W ∈ 𝓝 (1 : Dˣ)) :
    ∃ ℓ : ℕ, (unitLattice K D ℓ : Set Dˣ) ⊆ W := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  rw [nhds_induced, Filter.mem_comap] at hW
  obtain ⟨U, hU, hUW⟩ := hW
  let G : D × D → D × Dᵐᵒᵖ := fun y => (1 + y.1, MulOpposite.op (1 + y.2))
  have hG : Continuous G :=
    (continuous_const.add continuous_fst).prodMk
      (MulOpposite.continuous_op.comp (continuous_const.add continuous_snd))
  have hG0 : G (0, 0) = Units.embedProduct D 1 := by
    simp [G, Units.embedProduct]
  have hpre : G ⁻¹' U ∈ 𝓝 ((0 : D), (0 : D)) := by
    apply hG.continuousAt.preimage_mem_nhds
    rw [hG0]
    exact hU
  obtain ⟨V1, hV1, V2, hV2, hV⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨ℓ, hℓ⟩ := exists_lattice_subset (K := K) (Filter.inter_mem hV1 hV2)
  refine ⟨ℓ, fun u hu => hUW ?_⟩
  have hu' : u⁻¹ ∈ unitLattice K D ℓ := inv_mem hu
  have h1 : (u : D) - 1 ∈ (V1 ∩ V2) :=
    hℓ (lattice_antitone (show (ℓ : ℤ) ≤ ℓ + 1 by omega) (mem_unitLattice.mp hu))
  have h2 : ((u⁻¹ : Dˣ) : D) - 1 ∈ (V1 ∩ V2) :=
    hℓ (lattice_antitone (show (ℓ : ℤ) ≤ ℓ + 1 by omega) (mem_unitLattice.mp hu'))
  have hmem : ((u : D) - 1, ((u⁻¹ : Dˣ) : D) - 1) ∈ G ⁻¹' U := hV ⟨h1.1, h2.2⟩
  simpa [G, Units.embedProduct] using hmem

end Topology

end Langlands.CentralDivision
