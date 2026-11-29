import Langlands.Geometry.Building.LatticeHomothetyClasses
import Langlands.GroupScheme.IntegralModel.GeneralLinearLatticeProof
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.NumberTheory.LocalField.Basic
import Langlands.LocalField.ResidueNormalization

/-! # The tree of homothety classes of lattices in `F²`

For a nonarchimedean local field `F` with valuation ring `𝒪[F]`, maximal ideal `𝔪` and residue
field `𝓀[F]` of cardinality `q`, this module studies the homothety classes `LatticeClass F (Fin 2)`
of `𝒪[F]`-lattices in `F²` (Serre, *Trees*, Chapter II, §1.1).

* `LatticeTree.latticeGraph F`: the simple graph on the classes in which `[L]` and `[L']` are
  adjacent when `𝔪 L ⊊ L' ⊊ L` for some representatives `L`, `L'`.
* `LatticeTree.latticeGraph_isTree`: this graph is a tree (Serre, Chapter II, §1.1, Theorem 1).
* `LatticeTree.encard_neighborSet`: every vertex has exactly `q + 1` neighbours, in bijection with
  the lines of `𝓀[F]²`.
* `LatticeTree.mk_eq_mk_iff_stabilizer_eq`: two lattices are homothetic exactly when their
  stabilizers in `GL_2(F)` agree; `LatticeTree.smul_stdLattice_eq_iff`: the stabilizer of
  `𝒪[F]²` is the image of `GL_2(𝒪[F])`.
* `LatticeTree.exists_smul_stdLattice` and `LatticeTree.exists_smul_eq_of_lt`: `GL_2(F)` acts
  transitively on the lattices and on the pairs `𝔪 L ⊊ L' ⊊ L`; each such pair is a translate of
  `(𝒪[F]², δ 𝒪[F]²)` for `δ = diag(1, ϖ)` and any generator `ϖ` of `𝔪`.
* `LatticeTree.latticeGraph_adj_smul_iff`: `GL_2(F)` acts on the graph by automorphisms.

The proofs use a uniformizer `LatticeTree.unif F` chosen with
`IsDiscreteValuationRing.exists_irreducible`; `LatticeTree.uniformizerInt F` is the order-one
element `Langlands.LocalField.uniformizer F` (from `Langlands.LocalField.ResidueNormalization`)
as an element of `𝒪[F]`, and
`LatticeTree.uniformizerInt_irreducible` shows that it also generates `𝔪`. -/

noncomputable section

universe u

open scoped Pointwise ValuativeRel Matrix

namespace Langlands.Geometry.Building

namespace LatticeTree

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "𝔪" => IsLocalRing.maximalIdeal 𝒪[F]

/-! ### Scaling submodules by units of `F` -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_units_smul {a : Fˣ} {N : Submodule 𝒪[F] (Fin 2 → F)} {x : Fin 2 → F} :
    x ∈ a • N ↔ a⁻¹ • x ∈ N := by
  rw [Units.smul_def, ← SetLike.mem_coe, Submodule.coe_pointwise_smul,
    Set.mem_smul_set_iff_inv_smul_mem₀ a.ne_zero, Units.smul_def a⁻¹, Units.val_inv_eq_inv_val]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem smul_mem_units_smul {a : Fˣ} {N : Submodule 𝒪[F] (Fin 2 → F)} {x : Fin 2 → F}
    (hx : x ∈ N) : a • x ∈ a • N :=
  mem_units_smul.2 (by rwa [inv_smul_smul])

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem units_smul_mono {a : Fˣ} {N N' : Submodule 𝒪[F] (Fin 2 → F)} (h : N ≤ N') :
    a • N ≤ a • N' :=
  fun _ hx => mem_units_smul.2 (h (mem_units_smul.1 hx))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem units_smul_le_iff {a : Fˣ} {N N' : Submodule 𝒪[F] (Fin 2 → F)} :
    a • N ≤ a • N' ↔ N ≤ N' :=
  ⟨fun h => by simpa using units_smul_mono (a := a⁻¹) h, units_smul_mono⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem units_smul_lt_iff {a : Fˣ} {N N' : Submodule 𝒪[F] (Fin 2 → F)} :
    a • N < a • N' ↔ N < N' := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, units_smul_le_iff, units_smul_le_iff]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Scaling by a unit of `F` lying in `𝒪[F]` shrinks a submodule. -/
theorem units_smul_le_of_mem {a : Fˣ} (ha : (a : F) ∈ 𝒪[F]) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    a • N ≤ N := by
  intro x hx
  rw [mem_units_smul] at hx
  have h := N.smul_mem (⟨a, ha⟩ : 𝒪[F]) hx
  have e : (⟨a, ha⟩ : 𝒪[F]) • (a⁻¹ • x) = x := by
    rw [Subring.smul_def, Units.smul_def, smul_smul]
    simp
  rwa [e] at h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Scaling by a unit of `𝒪[F]` fixes every submodule. -/
theorem units_smul_eq_of_mem {a : Fˣ} (ha : (a : F) ∈ 𝒪[F]) (ha' : ((a⁻¹ : Fˣ) : F) ∈ 𝒪[F])
    (N : Submodule 𝒪[F] (Fin 2 → F)) : a • N = N := by
  refine le_antisymm (units_smul_le_of_mem ha N) ?_
  have h := units_smul_mono (a := a) (units_smul_le_of_mem ha' N)
  rwa [smul_inv_smul] at h

/-! ### A uniformizer -/

variable (F) in
/-- A uniformizer of the discrete valuation ring `𝒪[F]`. -/
def unif : 𝒪[F] :=
  (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose

variable (F) in
theorem unif_irreducible : Irreducible (unif F) :=
  (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose_spec

variable (F) in
theorem maximalIdeal_eq_span : 𝔪 = Ideal.span {unif F} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (unif_irreducible F)

variable (F) in
theorem unif_ne_zero : (unif F : F) ≠ 0 := fun h =>
  (unif_irreducible F).ne_zero (Subtype.ext h)

variable (F) in
/-- The uniformizer as a unit of `F`. -/
def unifF : Fˣ :=
  Units.mk0 (unif F : F) (unif_ne_zero F)

variable (F) in
@[simp] theorem unifF_val : (unifF F : F) = unif F := rfl

variable (F) in
theorem unifF_mem : ((unifF F : Fˣ) : F) ∈ 𝒪[F] := (unif F).2

variable (F) in
theorem unifF_pow_mem (n : ℕ) : (((unifF F) ^ n : Fˣ) : F) ∈ 𝒪[F] := by
  rw [Units.val_pow_eq_pow_val]
  exact pow_mem (unifF_mem F) n

/-- `𝔪 N = ϖ N`. -/
theorem maximalIdeal_smul (N : Submodule 𝒪[F] (Fin 2 → F)) : 𝔪 • N = unifF F • N := by
  rw [maximalIdeal_eq_span, Submodule.ideal_span_singleton_smul]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, mem_units_smul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    rw [Subring.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, unifF_val, smul_smul,
      inv_mul_cancel₀ (unif_ne_zero F), one_smul]
  · intro hx
    refine ⟨_, hx, ?_⟩
    rw [Subring.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, unifF_val, smul_smul,
      mul_inv_cancel₀ (unif_ne_zero F), one_smul]

/-- Every unit of `F` is a unit of `𝒪[F]` times an integral power of the uniformizer. -/
theorem exists_eq_unit_mul_zpow (a : Fˣ) :
    ∃ n : ℤ, ((a * (unifF F) ^ (-n) : Fˣ) : F) ∈ 𝒪[F] ∧
      (((a * (unifF F) ^ (-n))⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
  obtain ⟨n, v, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := F)
    (unif_irreducible F) a.ne_zero
  have hϖ : (unif F : F) ≠ 0 := unif_ne_zero F
  have key : ((a * (unifF F) ^ (-n) : Fˣ) : F) = (v : 𝒪[F]) := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, unifF_val, h, Units.smul_def,
      Algebra.smul_def, zpow_neg, mul_assoc]
    change (v : 𝒪[F]).val * (((unif F : F)) ^ n * ((unif F : F) ^ n)⁻¹) = _
    rw [mul_inv_cancel₀ (zpow_ne_zero n hϖ), mul_one]
  refine ⟨n, ?_, ?_⟩
  · rw [key]
    exact (v : 𝒪[F]).2
  · rw [Units.val_inv_eq_inv_val, key]
    have : ((v : 𝒪[F]) : F)⁻¹ = (((v⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀]
      · rw [← Subring.coe_mul, Units.inv_mul]
        rfl
      · intro h0
        exact v.ne_zero (Subtype.ext h0)
    rw [this]
    exact (v⁻¹ : 𝒪[F]ˣ).val.2

/-- Every homothety is an integral power of the uniformizer. -/
theorem exists_units_smul_eq_zpow (a : Fˣ) :
    ∃ n : ℤ, ∀ N : Submodule 𝒪[F] (Fin 2 → F), a • N = unifF F ^ n • N := by
  obtain ⟨n, h1, h2⟩ := exists_eq_unit_mul_zpow (F := F) a
  refine ⟨n, fun N => ?_⟩
  have e : a = (a * unifF F ^ (-n)) * unifF F ^ n := by group
  rw [e, mul_smul, units_smul_eq_of_mem h1 h2]

theorem unifF_pow_smul_le (n : ℕ) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    unifF F ^ n • N ≤ N :=
  units_smul_le_of_mem (unifF_pow_mem F n) N

theorem unifF_zpow_smul_anti {m n : ℤ} (h : m ≤ n) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    unifF F ^ n • N ≤ unifF F ^ m • N := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have e : n = m + k := by omega
  rw [e, zpow_add, mul_smul, zpow_natCast]
  exact units_smul_mono (unifF_pow_smul_le k N)

/-! ### Lattices -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem lattice_ne_bot {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) : L ≠ ⊥ := by
  intro h
  have := hL.span_eq_top
  rw [h, Submodule.bot_coe, Submodule.span_singleton_eq_bot.2 rfl] at this
  exact bot_ne_top this

/-- Nakayama: a lattice is not contained in `ϖ` times itself. -/
theorem lattice_not_le_unifF_smul {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    ¬ L ≤ unifF F • L := by
  intro h
  rw [← maximalIdeal_smul] at h
  exact lattice_ne_bot hL (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 L hL.fg h
    (IsLocalRing.maximalIdeal_le_jacobson _))

theorem lattice_zpow_smul_le_iff {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    {m n : ℤ} : unifF F ^ n • L ≤ unifF F ^ m • L ↔ m ≤ n := by
  refine ⟨fun h => ?_, fun h => unifF_zpow_smul_anti h L⟩
  by_contra hmn
  push Not at hmn
  apply lattice_not_le_unifF_smul hL
  have h' := units_smul_mono (a := unifF F ^ (-n)) h
  rw [← mul_smul, ← mul_smul, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h'
  have h'' := le_trans h' (unifF_zpow_smul_anti (by omega : (1 : ℤ) ≤ -n + m) L)
  rwa [zpow_one] at h''

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_units_smul' {a : Fˣ} {N : Submodule 𝒪[F] (Fin 2 → F)} {x : Fin 2 → F} :
    x ∈ a • N ↔ ∃ y ∈ N, a • y = x :=
  ⟨fun h => ⟨a⁻¹ • x, mem_units_smul.1 h, smul_inv_smul a x⟩,
    by rintro ⟨y, hy, rfl⟩; exact smul_mem_units_smul hy⟩

theorem pow_mul_mem_of_le {m n : ℕ} (h : m ≤ n) {x : F} (hx : (unif F : F) ^ m * x ∈ 𝒪[F]) :
    (unif F : F) ^ n * x ∈ 𝒪[F] := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc]
  exact mul_mem (pow_mem (unif F).2 _) hx

theorem exists_pow_mul_mem (x : F) : ∃ n : ℕ, (unif F : F) ^ n * x ∈ 𝒪[F] := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, mul_zero]; exact zero_mem _⟩
  obtain ⟨n, h1, -⟩ := exists_eq_unit_mul_zpow (F := F) (Units.mk0 x hx)
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, unifF_val] at h1
  have hϖ : (unif F : F) ≠ 0 := unif_ne_zero F
  refine ⟨n.natAbs, ?_⟩
  have e : (unif F : F) ^ n.natAbs * x =
      (x * (unif F : F) ^ (-n)) * (unif F : F) ^ ((n.natAbs : ℤ) + n).toNat := by
    rw [← zpow_natCast (unif F : F) ((n.natAbs : ℤ) + n).toNat,
      Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ hϖ, ← zpow_natCast,
      show -n + ((n.natAbs : ℤ) + n) = (n.natAbs : ℤ) by ring, mul_comm]
  rw [e]
  exact mul_mem h1 (pow_mem (unif F).2 _)

/-! ### The standard lattice and the action of `GL_2(F)` -/

variable (F) in
/-- The standard lattice `𝒪[F]² ⊆ F²`. -/
def std : Submodule 𝒪[F] (Fin 2 → F) where
  carrier := {v | ∀ i, v i ∈ 𝒪[F]}
  add_mem' ha hb i := add_mem (ha i) (hb i)
  zero_mem' _ := zero_mem _
  smul_mem' c v hv i := by
    change (c : F) * v i ∈ 𝒪[F]
    exact mul_mem c.2 (hv i)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_std {v : Fin 2 → F} : v ∈ std F ↔ ∀ i, v i ∈ 𝒪[F] := Iff.rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_glImage {g : GL (Fin 2) F} {N : Submodule 𝒪[F] (Fin 2 → F)} {v : Fin 2 → F} :
    v ∈ glImage F (Fin 2) g N ↔ ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ N := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    change _ *ᵥ ((g : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ∈ N
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · intro h
    refine ⟨_, h, ?_⟩
    change (g : Matrix (Fin 2) (Fin 2) F) *ᵥ (_ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_inv_glImage (g : GL (Fin 2) F) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    glImage F (Fin 2) g⁻¹ (glImage F (Fin 2) g N) = N := by
  rw [← glImage_mul, inv_mul_cancel, glImage_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_glImage_inv (g : GL (Fin 2) F) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    glImage F (Fin 2) g (glImage F (Fin 2) g⁻¹ N) = N := by
  rw [← glImage_mul, mul_inv_cancel, glImage_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_mono (g : GL (Fin 2) F) {N N' : Submodule 𝒪[F] (Fin 2 → F)} (h : N ≤ N') :
    glImage F (Fin 2) g N ≤ glImage F (Fin 2) g N' :=
  Submodule.map_mono h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_le_iff (g : GL (Fin 2) F) {N N' : Submodule 𝒪[F] (Fin 2 → F)} :
    glImage F (Fin 2) g N ≤ glImage F (Fin 2) g N' ↔ N ≤ N' :=
  ⟨fun h => by simpa only [glImage_inv_glImage] using glImage_mono g⁻¹ h, glImage_mono g⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_lt_iff (g : GL (Fin 2) F) {N N' : Submodule 𝒪[F] (Fin 2 → F)} :
    glImage F (Fin 2) g N < glImage F (Fin 2) g N' ↔ N < N' := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, glImage_le_iff, glImage_le_iff]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_injective (g : GL (Fin 2) F) :
    Function.Injective (glImage F (Fin 2) g) := fun N N' h => by
  rw [← glImage_inv_glImage g N, h, glImage_inv_glImage]

theorem glImage_maximalIdeal_smul (g : GL (Fin 2) F) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    glImage F (Fin 2) g (𝔪 • N) = 𝔪 • glImage F (Fin 2) g N := by
  rw [maximalIdeal_smul, maximalIdeal_smul, glImage_smul]

/-- Every lattice in `F²` is the image of the standard lattice under some `g ∈ GL_2(F)`. -/
theorem exists_glImage_std {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    ∃ g : GL (Fin 2) F, glImage F (Fin 2) g (std F) = L := by
  have := hL
  have hr : Module.finrank 𝒪[F] L = 2 :=
    (Submodule.IsLattice.finrank_of_pi F L).trans (Fintype.card_fin 2)
  let b : Module.Basis (Fin 2) 𝒪[F] L := Module.finBasisOfFinrankEq 𝒪[F] L hr
  refine ⟨GroupScheme.GeneralLinear.latticeMatrix b, ?_⟩
  ext v
  rw [GroupScheme.GeneralLinear.mem_lattice_iff b]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun i => ⟨w i, hw i⟩, ?_⟩
    rw [← GroupScheme.GeneralLinear.latticeMatrix_mulVec]
    rfl
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => algebraMap 𝒪[F] F (c i), fun i => (c i).2, ?_⟩
    rw [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply]
    exact GroupScheme.GeneralLinear.latticeMatrix_mulVec b _

theorem exists_pow_smul_glImage_le (g : GL (Fin 2) F) :
    ∃ n : ℕ, unifF F ^ n • glImage F (Fin 2) g (std F) ≤ std F := by
  have : ∀ i j, ∃ n : ℕ, (unif F : F) ^ n * (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] :=
    fun i j => exists_pow_mul_mem _
  choose n hn using this
  refine ⟨∑ i, ∑ j, n i j, fun v hv => ?_⟩
  obtain ⟨y, ⟨w, hw, rfl⟩, rfl⟩ := mem_units_smul'.1 hv
  intro i
  change (((unifF F ^ (∑ i, ∑ j, n i j) : Fˣ) : F) • ((g : Matrix (Fin 2) (Fin 2) F) *ᵥ w)) i
    ∈ 𝒪[F]
  rw [Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum, Units.val_pow_eq_pow_val,
    unifF_val]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [smul_eq_mul, ← mul_assoc]
  refine mul_mem (pow_mul_mem_of_le ?_ (hn i j)) (hw j)
  calc n i j ≤ ∑ j, n i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, n i j :=
      Finset.single_le_sum (f := fun i => ∑ j, n i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)

theorem exists_unifF_pow_smul_le_std {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    ∃ n : ℕ, unifF F ^ n • L ≤ std F := by
  obtain ⟨g, rfl⟩ := exists_glImage_std hL
  exact exists_pow_smul_glImage_le g

theorem exists_unifF_pow_smul_std_le {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    ∃ n : ℕ, unifF F ^ n • std F ≤ L := by
  obtain ⟨g, rfl⟩ := exists_glImage_std hL
  obtain ⟨n, hn⟩ := exists_pow_smul_glImage_le g⁻¹
  refine ⟨n, ?_⟩
  have h := glImage_mono g hn
  rwa [glImage_smul, glImage_glImage_inv] at h

theorem exists_unifF_pow_smul_le {M L : Submodule 𝒪[F] (Fin 2 → F)} (hM : M.IsLattice F)
    (hL : L.IsLattice F) : ∃ n : ℕ, unifF F ^ n • M ≤ L := by
  obtain ⟨m, hm⟩ := exists_unifF_pow_smul_le_std hM
  obtain ⟨k, hk⟩ := exists_unifF_pow_smul_std_le hL
  refine ⟨k + m, ?_⟩
  rw [pow_add, mul_smul]
  exact le_trans (units_smul_mono hm) hk

/-! ### Normalized representatives -/

/-- Every lattice has a homothetic copy contained in `L` but not in `𝔪 L`. -/
theorem exists_normalized {M L : Submodule 𝒪[F] (Fin 2 → F)} (hM : M.IsLattice F)
    (hL : L.IsLattice F) : ∃ n : ℤ, unifF F ^ n • M ≤ L ∧ ¬ unifF F ^ n • M ≤ 𝔪 • L := by
  classical
  obtain ⟨k, hk⟩ := exists_unifF_pow_smul_le hM hL
  obtain ⟨j, hj⟩ := exists_unifF_pow_smul_le hL hM
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, unifF F ^ z • M ≤ L → b ≤ z := ⟨-j, fun z hz => by
    have h1 : unifF F ^ (z + j) • L ≤ unifF F ^ (0 : ℤ) • L := by
      rw [zpow_add, mul_smul, zpow_zero, one_smul, zpow_natCast]
      exact le_trans (units_smul_mono hj) hz
    have := (lattice_zpow_smul_le_iff hL).1 h1
    omega⟩
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨k, by rw [zpow_natCast]; exact hk⟩
  refine ⟨n, hn, fun h => ?_⟩
  rw [maximalIdeal_smul] at h
  have := hmin (n - 1) (by
    have h' := units_smul_mono (a := (unifF F)⁻¹) h
    rwa [inv_smul_smul, ← mul_smul, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub] at h')
  omega

theorem normalized_zpow_eq_zero {N L : Submodule 𝒪[F] (Fin 2 → F)} {n : ℤ} (hN : N ≤ L)
    (hN' : ¬ N ≤ 𝔪 • L) (h : unifF F ^ n • N ≤ L) (h' : ¬ unifF F ^ n • N ≤ 𝔪 • L) :
    n = 0 := by
  rw [maximalIdeal_smul] at hN' h'
  rcases lt_trichotomy n 0 with hn | hn | hn
  · exfalso
    apply hN'
    have e : N = unifF F ^ (-n) • (unifF F ^ n • N) := by
      rw [← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
    rw [e]
    calc _ ≤ unifF F ^ (1 : ℤ) • (unifF F ^ n • N) := unifF_zpow_smul_anti (by omega) _
      _ ≤ _ := by rw [zpow_one]; exact units_smul_mono h
  · exact hn
  · exfalso
    apply h'
    calc _ ≤ unifF F ^ (1 : ℤ) • N := unifF_zpow_smul_anti (by omega) _
      _ ≤ _ := by rw [zpow_one]; exact units_smul_mono hN

/-- Two homothetic submodules contained in `L` but not in `𝔪 L` are equal. -/
theorem normalized_eq {N L : Submodule 𝒪[F] (Fin 2 → F)} (a : Fˣ) (hN : N ≤ L)
    (hN' : ¬ N ≤ 𝔪 • L) (h : a • N ≤ L) (h' : ¬ a • N ≤ 𝔪 • L) : a • N = N := by
  obtain ⟨n, hn⟩ := exists_units_smul_eq_zpow (F := F) a
  rw [hn] at h h' ⊢
  rw [normalized_zpow_eq_zero hN hN' h h', zpow_zero, one_smul]

/-! ### Reduction modulo `𝔪` -/

variable (F) in
/-- The inclusion `𝒪[F]² → F²`. -/
def incl : (Fin 2 → 𝒪[F]) →ₗ[𝒪[F]] (Fin 2 → F) :=
  (Algebra.linearMap 𝒪[F] F).compLeft (Fin 2)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem incl_apply (c : Fin 2 → 𝒪[F]) (i : Fin 2) : incl F c i = c i := rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem incl_injective : Function.Injective (incl F) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_std_iff_exists {v : Fin 2 → F} : v ∈ std F ↔ ∃ c, incl F c = v :=
  ⟨fun h => ⟨fun i => ⟨v i, h i⟩, rfl⟩, by rintro ⟨c, rfl⟩ i; exact (c i).2⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem std_eq_range : std F = LinearMap.range (incl F) := by
  ext v
  rw [mem_std_iff_exists, LinearMap.mem_range]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem single_mem_std (i : Fin 2) : (Pi.single i 1 : Fin 2 → F) ∈ std F := by
  intro j
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same]
    exact one_mem _
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem std_isLattice : (std F).IsLattice F where
  fg := by
    rw [std_eq_range, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  span_eq_top := by
    rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : (Pi.single i (v i) : Fin 2 → F) = v i • (Pi.single i 1 : Fin 2 → F) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (single_mem_std i))

variable (F) in
/-- Reduction `𝒪[F]² → 𝓀[F]²`. -/
def red : (Fin 2 → 𝒪[F]) →ₗ[𝒪[F]] (Fin 2 → 𝓀[F]) :=
  (Algebra.linearMap 𝒪[F] 𝓀[F]).compLeft (Fin 2)

theorem red_apply (c : Fin 2 → 𝒪[F]) (i : Fin 2) :
    red F c i = IsLocalRing.residue 𝒪[F] (c i) := rfl

theorem red_surjective : Function.Surjective (red F) := fun w => by
  choose c hc using fun i => IsLocalRing.residue_surjective (w i)
  exact ⟨c, funext fun i => hc i⟩

theorem mem_maximalIdeal_iff_inv_mul_mem (x : 𝒪[F]) :
    x ∈ 𝔪 ↔ (unif F : F)⁻¹ * x ∈ 𝒪[F] := by
  have hϖ : (unif F : F) ≠ 0 := unif_ne_zero F
  rw [maximalIdeal_eq_span, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨d, rfl⟩
    rw [Subring.coe_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hϖ, mul_one]
    exact d.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul]
    change (unif F : F)⁻¹ * x * unif F = x
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hϖ, one_mul]

theorem incl_mem_maximalIdeal_smul_std_iff (c : Fin 2 → 𝒪[F]) :
    incl F c ∈ 𝔪 • std F ↔ red F c = 0 := by
  rw [maximalIdeal_smul, mem_units_smul, funext_iff]
  refine forall_congr' fun i => ?_
  rw [red_apply, Pi.zero_apply, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff_inv_mul_mem]
  change (((unifF F)⁻¹ : Fˣ) : F) * c i ∈ 𝒪[F] ↔ _
  rw [Units.val_inv_eq_inv_val, unifF_val]

theorem maximalIdeal_smul_std_le : 𝔪 • std F ≤ std F :=
  Submodule.smul_le_right

variable (F) in
/-- The reduction modulo `𝔪` of an `𝒪[F]`-submodule of `F²`, as a subspace of `𝓀[F]²`. -/
def theta (A : Submodule 𝒪[F] (Fin 2 → F)) : Submodule 𝓀[F] (Fin 2 → 𝓀[F]) :=
  Submodule.span 𝓀[F] (red F '' (incl F ⁻¹' A))

theorem mem_theta {A : Submodule 𝒪[F] (Fin 2 → F)} {w : Fin 2 → 𝓀[F]} :
    w ∈ theta F A ↔ ∃ c, incl F c ∈ A ∧ red F c = w := by
  constructor
  · intro hw
    let T : Submodule 𝓀[F] (Fin 2 → 𝓀[F]) :=
      { carrier := {w | ∃ c, incl F c ∈ A ∧ red F c = w}
        add_mem' := by
          rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
          exact ⟨c + c', by rw [map_add]; exact A.add_mem hc hc', map_add _ _ _⟩
        zero_mem' := ⟨0, by rw [map_zero]; exact A.zero_mem, map_zero _⟩
        smul_mem' := by
          rintro k _ ⟨c, hc, rfl⟩
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective k
          refine ⟨r • c, by rw [map_smul]; exact A.smul_mem r hc, ?_⟩
          rw [map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul] }
    have hle : theta F A ≤ T :=
      Submodule.span_le.2 (by rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩)
    exact hle hw
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.subset_span ⟨c, hc, rfl⟩

theorem theta_mono {A B : Submodule 𝒪[F] (Fin 2 → F)} (h : A ≤ B) : theta F A ≤ theta F B :=
  Submodule.span_mono (Set.image_mono (Set.preimage_mono h))

theorem le_of_theta_le {A B : Submodule 𝒪[F] (Fin 2 → F)} (hA : 𝔪 • std F ≤ A)
    (hB : B ≤ std F) (h : theta F B ≤ theta F A) : B ≤ A := by
  intro b hb
  obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 (hB hb)
  obtain ⟨c', hc', hcc'⟩ := mem_theta.1 (h (mem_theta.2 ⟨c, hb, rfl⟩))
  have h0 : incl F (c - c') ∈ 𝔪 • std F :=
    (incl_mem_maximalIdeal_smul_std_iff _).2 (by rw [map_sub, hcc', sub_self])
  have := A.add_mem hc' (hA h0)
  rwa [← map_add, add_sub_cancel] at this

theorem theta_std : theta F (std F) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨c, rfl⟩ := red_surjective w
  exact mem_theta.2 ⟨c, mem_std_iff_exists.2 ⟨c, rfl⟩, rfl⟩

theorem theta_maximalIdeal_smul_std : theta F (𝔪 • std F) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  obtain ⟨c, hc, rfl⟩ := mem_theta.1 hw
  rw [(incl_mem_maximalIdeal_smul_std_iff c).1 hc]
  exact zero_mem _

/-- Between `𝔪 𝒪[F]²` and `𝒪[F]²` there are no chains of length three. -/
theorem length_two_std {A B : Submodule 𝒪[F] (Fin 2 → F)} (h1 : 𝔪 • std F ≤ A) (h2 : A ≤ B)
    (h3 : B ≤ std F) : A = 𝔪 • std F ∨ A = B ∨ B = std F := by
  by_contra hne
  push Not at hne
  obtain ⟨n1, n2, n3⟩ := hne
  have l1 : theta F (𝔪 • std F) < theta F A := lt_of_le_of_ne (theta_mono h1) fun e =>
    n1 (le_antisymm (le_of_theta_le le_rfl (h2.trans h3) e.ge) h1)
  have l2 : theta F A < theta F B := lt_of_le_of_ne (theta_mono h2) fun e =>
    n2 (le_antisymm h2 (le_of_theta_le h1 h3 e.ge))
  have l3 : theta F B < theta F (std F) := lt_of_le_of_ne (theta_mono h3) fun e =>
    n3 (le_antisymm h3 (le_of_theta_le (h1.trans h2) le_rfl e.ge))
  have f1 := Submodule.finrank_lt_finrank_of_lt l1
  have f2 := Submodule.finrank_lt_finrank_of_lt l2
  have f3 := Submodule.finrank_lt_finrank_of_lt l3
  have f4 := Submodule.finrank_le (theta F (std F))
  rw [Module.finrank_fin_fun] at f4
  omega

/-- **Length two.** If `L` is a lattice and `𝔪 L ≤ A ≤ B ≤ L`, then `A = 𝔪 L`, `A = B` or
`B = L`: the module `L / 𝔪 L ≅ 𝓀[F]²` has length two. -/
theorem length_two {L A B : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (h1 : 𝔪 • L ≤ A) (h2 : A ≤ B) (h3 : B ≤ L) : A = 𝔪 • L ∨ A = B ∨ B = L := by
  obtain ⟨g, rfl⟩ := exists_glImage_std hL
  have key := length_two_std (A := glImage F (Fin 2) g⁻¹ A) (B := glImage F (Fin 2) g⁻¹ B)
    (by
      rw [← glImage_inv_glImage g (𝔪 • std F), glImage_maximalIdeal_smul]
      exact glImage_mono _ h1)
    (glImage_mono _ h2)
    (by rw [← glImage_inv_glImage g (std F)]; exact glImage_mono _ h3)
  rcases key with e | e | e
  · left
    rw [← glImage_glImage_inv g A, e, glImage_maximalIdeal_smul]
  · right; left
    rw [← glImage_glImage_inv g A, e, glImage_glImage_inv]
  · right; right
    rw [← glImage_glImage_inv g B, e]

/-! ### Homothety classes -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem isLattice_units_smul {N : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F) (a : Fˣ) :
    (a • N).IsLattice F := by
  have := hN
  infer_instance

theorem isLattice_maximalIdeal_smul {N : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F) :
    (𝔪 • N).IsLattice F := by
  rw [maximalIdeal_smul]
  exact isLattice_units_smul hN _

/-- An `𝒪[F]`-submodule between `𝔪 L` and a lattice `L` is a lattice. -/
theorem isLattice_of_le {L A : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (h1 : 𝔪 • L ≤ A) (h2 : A ≤ L) : A.IsLattice F := by
  have := isLattice_maximalIdeal_smul hL
  exact Submodule.IsLattice.of_le_of_isLattice_of_fg F h1 (Submodule.FG.of_le hL.fg h2)

/-- The homothety class of a lattice given as a submodule. -/
abbrev cls (N : Submodule 𝒪[F] (Fin 2 → F)) (hN : N.IsLattice F) : LatticeClass F (Fin 2) :=
  LatticeClass.mk ⟨N, hN⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cls_eq_cls_iff {N M : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F)
    (hM : M.IsLattice F) : cls N hN = cls M hM ↔ ∃ a : Fˣ, M = a • N :=
  LatticeClass.mk_eq_mk_iff

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cls_congr {N M : Submodule 𝒪[F] (Fin 2 → F)} (h : N = M) (hN : N.IsLattice F)
    (hM : M.IsLattice F) : cls N hN = cls M hM := by
  subst h
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cls_units_smul {N : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F) (a : Fˣ) :
    cls (a • N) (isLattice_units_smul hN a) = cls N hN :=
  (cls_eq_cls_iff _ _).2 ⟨a⁻¹, (inv_smul_smul a N).symm⟩

theorem cls_maximalIdeal_smul {N : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F) :
    cls (𝔪 • N) (isLattice_maximalIdeal_smul hN) = cls N hN := by
  rw [cls_congr (maximalIdeal_smul N) _ (isLattice_units_smul hN (unifF F)), cls_units_smul]

/-- A lattice `N ≤ L` with `N ⊄ 𝔪 L` is the unique such representative of its class. -/
theorem eq_of_cls_eq_of_normalized {L N M : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F)
    (hM : M.IsLattice F) (h : cls N hN = cls M hM) (hNL : N ≤ L) (hNL' : ¬ N ≤ 𝔪 • L)
    (hML : M ≤ L) (hML' : ¬ M ≤ 𝔪 • L) : N = M := by
  obtain ⟨a, rfl⟩ := (cls_eq_cls_iff hN hM).1 h
  exact (normalized_eq a hNL hNL' hML hML').symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem not_le_of_lt_of_le {A B C : Submodule 𝒪[F] (Fin 2 → F)} (h : A < B) (h' : B ≤ C) :
    ¬ C ≤ A := fun h'' => lt_irrefl _ (lt_of_lt_of_le h (h'.trans h''))

theorem lattice_not_le_maximalIdeal_smul {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    ¬ L ≤ 𝔪 • L := by
  rw [maximalIdeal_smul]
  exact lattice_not_le_unifF_smul hL

/-! ### The graph -/

variable (F) in
/-- Adjacency of homothety classes of lattices in `F²`: `[L]` and `[L']` are adjacent when
`𝔪 L ⊊ L' ⊊ L` for some representatives. -/
def LatticeAdj (X Y : LatticeClass F (Fin 2)) : Prop :=
  ∃ L L' : ValuationRingLattice F (Fin 2), X = LatticeClass.mk L ∧ Y = LatticeClass.mk L' ∧
    𝔪 • L.carrier < L'.carrier ∧ L'.carrier < L.carrier

theorem latticeAdj_symm {X Y : LatticeClass F (Fin 2)} (h : LatticeAdj F X Y) :
    LatticeAdj F Y X := by
  obtain ⟨L, L', rfl, rfl, h1, h2⟩ := h
  refine ⟨L', ⟨unifF F • L.carrier, isLattice_units_smul L.isLattice _⟩, rfl,
    (cls_units_smul L.isLattice _).symm, ?_, ?_⟩
  · rw [maximalIdeal_smul]
    exact units_smul_lt_iff.2 h2
  · change unifF F • L.carrier < L'.carrier
    rw [← maximalIdeal_smul]
    exact h1

theorem latticeAdj_irrefl (X : LatticeClass F (Fin 2)) : ¬ LatticeAdj F X X := by
  rintro ⟨L, L', hX, hX', h1, h2⟩
  have e := eq_of_cls_eq_of_normalized (L := L.carrier) L.isLattice L'.isLattice
    (hX.symm.trans hX') le_rfl (lattice_not_le_maximalIdeal_smul L.isLattice) h2.le
    (not_le_of_lt_of_le h1 le_rfl)
  exact lt_irrefl _ (e ▸ h2)

variable (F) in
/-- The graph on the homothety classes of `𝒪[F]`-lattices in `F²` in which `[L]` and `[L']`
are adjacent when `𝔪 L ⊊ L' ⊊ L` for some representatives. -/
def latticeGraph : SimpleGraph (LatticeClass F (Fin 2)) where
  Adj := LatticeAdj F
  symm := ⟨fun _ _ => latticeAdj_symm⟩
  loopless := ⟨latticeAdj_irrefl⟩

theorem latticeGraph_adj {X Y : LatticeClass F (Fin 2)} :
    (latticeGraph F).Adj X Y ↔ ∃ L L' : ValuationRingLattice F (Fin 2), X = LatticeClass.mk L ∧
      Y = LatticeClass.mk L' ∧ 𝔪 • L.carrier < L'.carrier ∧ L'.carrier < L.carrier :=
  Iff.rfl

theorem latticeGraph_adj_cls {L L' : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (hL' : L'.IsLattice F) (h1 : 𝔪 • L < L') (h2 : L' < L) :
    (latticeGraph F).Adj (cls L hL) (cls L' hL') :=
  ⟨⟨L, hL⟩, ⟨L', hL'⟩, rfl, rfl, h1, h2⟩

/-- If `𝔪 L ≤ L' ≤ L`, then `[L'] = [L]` or `[L]` and `[L']` are adjacent. -/
theorem cls_eq_or_adj {L L' : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (hL' : L'.IsLattice F) (h1 : 𝔪 • L ≤ L') (h2 : L' ≤ L) :
    cls L' hL' = cls L hL ∨ (latticeGraph F).Adj (cls L hL) (cls L' hL') := by
  by_cases e2 : L' = L
  · exact Or.inl (cls_congr e2 _ _)
  by_cases e1 : 𝔪 • L = L'
  · left
    rw [← cls_maximalIdeal_smul hL]
    exact cls_congr e1.symm _ _
  exact Or.inr (latticeGraph_adj_cls hL hL' (lt_of_le_of_ne h1 e1) (lt_of_le_of_ne h2 e2))

/-! ### Connectedness -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem units_smul_sup (a : Fˣ) (S T : Submodule 𝒪[F] (Fin 2 → F)) :
    a • (S ⊔ T) = a • S ⊔ a • T := by
  simp only [Units.smul_def]
  exact Submodule.smul_sup' _ _ _

theorem reachable_of_le_std {M : Submodule 𝒪[F] (Fin 2 → F)} (hM : M.IsLattice F)
    (hle : M ≤ std F) : (latticeGraph F).Reachable (cls (std F) std_isLattice) (cls M hM) := by
  have := hM
  have := std_isLattice (F := F)
  have hk : ∀ k : ℕ, (M ⊔ unifF F ^ k • std F).IsLattice F := fun k => inferInstance
  have step : ∀ k : ℕ, (latticeGraph F).Reachable (cls (std F) std_isLattice)
      (cls (M ⊔ unifF F ^ k • std F) (hk k)) := by
    intro k
    induction k with
    | zero =>
      rw [cls_congr (show M ⊔ unifF F ^ 0 • std F = std F by
        rw [pow_zero, one_smul, sup_eq_right.2 hle]) _ std_isLattice]
    | succ k ih =>
      refine ih.trans ?_
      have h1 : 𝔪 • (M ⊔ unifF F ^ k • std F) ≤ M ⊔ unifF F ^ (k + 1) • std F := by
        rw [maximalIdeal_smul, units_smul_sup, ← mul_smul, ← pow_succ']
        exact sup_le_sup_right (units_smul_le_of_mem (unifF_mem F) M) _
      have h2 : M ⊔ unifF F ^ (k + 1) • std F ≤ M ⊔ unifF F ^ k • std F := by
        rw [pow_succ, mul_smul]
        exact sup_le_sup_left (units_smul_mono (units_smul_le_of_mem (unifF_mem F) _)) _
      rcases cls_eq_or_adj (hk k) (hk (k + 1)) h1 h2 with e | e
      · rw [e]
      · exact e.reachable
  obtain ⟨k, hk'⟩ := exists_unifF_pow_smul_std_le hM
  have := step k
  rwa [cls_congr (sup_eq_left.2 hk') _ hM] at this

theorem reachable_std (X : LatticeClass F (Fin 2)) :
    (latticeGraph F).Reachable (cls (std F) std_isLattice) X := by
  obtain ⟨L, rfl⟩ := LatticeClass.mk_surjective X
  obtain ⟨n, hn⟩ := exists_unifF_pow_smul_le_std L.isLattice
  have := reachable_of_le_std (isLattice_units_smul L.isLattice _) hn
  rwa [cls_units_smul] at this

theorem latticeGraph_connected : (latticeGraph F).Connected where
  preconnected X Y := (reachable_std X).symm.trans (reachable_std Y)
  nonempty := ⟨cls (std F) std_isLattice⟩

/-! ### Acyclicity -/

/-- The core of acyclicity: let `𝔪 L ⊊ L' ⊊ L`, and let `𝔪 P ≤ P' ≤ P ≤ L` with `P' ⊄ 𝔪 L`.
If `P' ≤ L'` but `P ⊄ L'`, then `P = L` and `P' = L'`. -/
theorem eq_of_crossing {L L' P P' : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (h1 : 𝔪 • L < L') (h2 : L' < L) (hP : P ≤ L) (hP'm : ¬ P' ≤ 𝔪 • L)
    (hPP' : 𝔪 • P ≤ P') (hP'P : P' ≤ P) (hP'L' : P' ≤ L') (hPL' : ¬ P ≤ L') :
    P = L ∧ P' = L' := by
  have hPL : P = L := by
    by_contra hne
    have hQL : P ⊔ 𝔪 • L ≠ L := fun e =>
      hne (le_antisymm hP (Submodule.le_of_le_smul_of_le_jacobson_bot hL.fg
        (IsLocalRing.maximalIdeal_le_jacobson _) e.ge))
    have hQ'Q : P' ⊔ 𝔪 • L ≤ P ⊔ 𝔪 • L := sup_le_sup_right hP'P _
    rcases length_two hL le_sup_right hQ'Q (sup_le hP Submodule.smul_le_right) with e | e | e
    · exact hP'm (e ▸ le_sup_left)
    · exact hPL' (le_sup_left.trans (e.symm ▸ sup_le hP'L' h1.le))
    · exact hQL e
  subst hPL
  refine ⟨rfl, ?_⟩
  rcases length_two hL hPP' hP'L' h2.le with e | e | e
  · exact absurd (e ▸ le_rfl) hP'm
  · exact e
  · exact absurd e h2.ne

/-- Normalizing an edge relative to a lattice `L`: for `𝔪 M ≤ M' ≤ M` there are representatives
`P`, `P'` of the two classes (in one order or the other) with `𝔪 P ≤ P' ≤ P ≤ L`, both not
contained in `𝔪 L`. -/
theorem exists_normalized_pair {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    {M M' : Submodule 𝒪[F] (Fin 2 → F)} (hM : M.IsLattice F) (hM' : M'.IsLattice F)
    (h1 : 𝔪 • M ≤ M') (h2 : M' ≤ M) :
    ∃ (P P' : Submodule 𝒪[F] (Fin 2 → F)) (hP : P.IsLattice F) (hP' : P'.IsLattice F),
      P ≤ L ∧ ¬ P ≤ 𝔪 • L ∧ ¬ P' ≤ 𝔪 • L ∧ 𝔪 • P ≤ P' ∧ P' ≤ P ∧
      ((cls P hP = cls M hM ∧ cls P' hP' = cls M' hM') ∨
        (cls P hP = cls M' hM' ∧ cls P' hP' = cls M hM)) := by
  obtain ⟨n, hn1, hn2⟩ := exists_normalized hM hL
  set a := unifF F ^ n
  have hN1 : 𝔪 • (a • M) ≤ a • M' := by
    rw [maximalIdeal_smul, smul_comm, ← maximalIdeal_smul]
    exact units_smul_mono h1
  have hN2 : a • M' ≤ a • M := units_smul_mono h2
  by_cases h : a • M' ≤ 𝔪 • L
  · refine ⟨(unifF F)⁻¹ • (a • M'), a • M, isLattice_units_smul (isLattice_units_smul hM' _) _,
      isLattice_units_smul hM _, ?_, ?_, hn2, ?_, ?_, Or.inr ⟨?_, cls_units_smul hM _⟩⟩
    · rw [maximalIdeal_smul] at h
      have := units_smul_mono (a := (unifF F)⁻¹) h
      rwa [inv_smul_smul] at this
    · intro h'
      apply hn2
      refine le_trans ?_ h'
      rw [maximalIdeal_smul] at hN1
      have := units_smul_mono (a := (unifF F)⁻¹) hN1
      rwa [inv_smul_smul] at this
    · rw [maximalIdeal_smul, smul_inv_smul]
      exact hN2
    · rw [maximalIdeal_smul] at hN1
      have := units_smul_mono (a := (unifF F)⁻¹) hN1
      rwa [inv_smul_smul] at this
    · rw [cls_units_smul (isLattice_units_smul hM' a), cls_units_smul hM']
  · exact ⟨a • M, a • M', isLattice_units_smul hM _, isLattice_units_smul hM' _, hn1, hn2, h,
      hN1, hN2, Or.inl ⟨cls_units_smul hM _, cls_units_smul hM' _⟩⟩

/-- The side of the edge `[L] — [L']` containing a class `Z`: the representative of `Z`
contained in `L` but not in `𝔪 L` is contained in `L'`. -/
def Side (L L' : Submodule 𝒪[F] (Fin 2 → F)) (Z : LatticeClass F (Fin 2)) : Prop :=
  ∃ (N : Submodule 𝒪[F] (Fin 2 → F)) (hN : N.IsLattice F), Z = cls N hN ∧ N ≤ L ∧
    ¬ N ≤ 𝔪 • L ∧ N ≤ L'

theorem side_cls_iff {L L' N : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F) (hNL : N ≤ L)
    (hNL' : ¬ N ≤ 𝔪 • L) : Side L L' (cls N hN) ↔ N ≤ L' := by
  constructor
  · rintro ⟨N₀, hN₀, e, h1, h2, h3⟩
    rwa [eq_of_cls_eq_of_normalized hN hN₀ e hNL hNL' h1 h2]
  · exact fun h => ⟨N, hN, rfl, hNL, hNL', h⟩

/-- An edge whose endpoints lie on different sides of the edge `[L] — [L']` is that edge. -/
theorem eq_of_adj_of_side {L L' : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (hL' : L'.IsLattice F) (h1 : 𝔪 • L < L') (h2 : L' < L) {Z Z' : LatticeClass F (Fin 2)}
    (h : (latticeGraph F).Adj Z Z') (hs : ¬ (Side L L' Z ↔ Side L L' Z')) :
    s(Z, Z') = s(cls L hL, cls L' hL') := by
  obtain ⟨M, M', rfl, rfl, hM1, hM2⟩ := h
  obtain ⟨P, P', hP, hP', hPL, hPm, hP'm, hPP', hP'P, hcls⟩ :=
    exists_normalized_pair hL M.isLattice M'.isLattice hM1.le hM2.le
  have hP'L : P' ≤ L := hP'P.trans hPL
  have sP := side_cls_iff (L' := L') hP hPL hPm
  have sP' := side_cls_iff (L' := L') hP' hP'L hP'm
  have hdiff : ¬ (P ≤ L' ↔ P' ≤ L') := by
    rcases hcls with ⟨e, e'⟩ | ⟨e, e'⟩
    · change ¬ (Side L L' (cls M.carrier M.isLattice) ↔ Side L L' (cls M'.carrier M'.isLattice))
        at hs
      rwa [← e, ← e', sP, sP'] at hs
    · change ¬ (Side L L' (cls M.carrier M.isLattice) ↔ Side L L' (cls M'.carrier M'.isLattice))
        at hs
      rwa [← e, ← e', sP, sP', iff_comm] at hs
  have hP'L' : P' ≤ L' := by
    by_contra hc
    exact hdiff ⟨fun h => absurd (hP'P.trans h) hc, fun h => absurd h hc⟩
  have hPL' : ¬ P ≤ L' := fun h => hdiff ⟨fun _ => hP'L', fun _ => h⟩
  obtain ⟨rfl, rfl⟩ := eq_of_crossing hL h1 h2 hPL hP'm hPP' hP'P hP'L' hPL'
  rcases hcls with ⟨e, e'⟩ | ⟨e, e'⟩
  · change s(cls M.carrier M.isLattice, cls M'.carrier M'.isLattice) = _
    rw [← e, ← e']
  · change s(cls M.carrier M.isLattice, cls M'.carrier M'.isLattice) = _
    rw [← e, ← e', Sym2.eq_swap]

theorem mem_edges_of_side {L L' : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (hL' : L'.IsLattice F) (h1 : 𝔪 • L < L') (h2 : L' < L) :
    ∀ {u v : LatticeClass F (Fin 2)} (p : (latticeGraph F).Walk u v), ¬ Side L L' u →
      Side L L' v → s(cls L hL, cls L' hL') ∈ p.edges
  | _, _, .nil, hu, hv => absurd hv hu
  | _, _, @SimpleGraph.Walk.cons _ _ _ w _ h q, hu, hv => by
    rw [SimpleGraph.Walk.edges_cons]
    by_cases hw : Side L L' w
    · rw [← eq_of_adj_of_side hL hL' h1 h2 h (fun e => hu (e.2 hw))]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_edges_of_side hL hL' h1 h2 q hw hv)

theorem latticeGraph_isAcyclic : (latticeGraph F).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro X Y ⟨L, L', rfl, rfl, h1, h2⟩
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  intro p
  refine mem_edges_of_side L.isLattice L'.isLattice h1 h2 p ?_ ?_
  · change ¬ Side L.carrier L'.carrier (cls L.carrier L.isLattice)
    rw [side_cls_iff L.isLattice le_rfl (lattice_not_le_maximalIdeal_smul L.isLattice)]
    exact not_le_of_lt_of_le h2 le_rfl
  · exact ⟨L'.carrier, L'.isLattice, rfl, h2.le, not_le_of_lt_of_le h1 le_rfl, le_rfl⟩

/-- **The lattice graph is a tree.** -/
theorem latticeGraph_isTree : (latticeGraph F).IsTree :=
  ⟨latticeGraph_connected, latticeGraph_isAcyclic⟩

/-! ### Counting neighbours -/

variable (F) in
/-- The `𝒪[F]`-submodules strictly between `𝔪 L` and `L`. -/
def between (L : Submodule 𝒪[F] (Fin 2 → F)) : Set (Submodule 𝒪[F] (Fin 2 → F)) :=
  {A | 𝔪 • L < A ∧ A < L}

variable (F) in
/-- The `𝒪[F]`-submodule of `𝒪[F]² ⊆ F²` of vectors whose reduction lies in `W`. -/
def thetaInv (W : Submodule 𝓀[F] (Fin 2 → 𝓀[F])) : Submodule 𝒪[F] (Fin 2 → F) :=
  ((W.restrictScalars 𝒪[F]).comap (red F)).map (incl F)

theorem incl_mem_thetaInv {W : Submodule 𝓀[F] (Fin 2 → 𝓀[F])} {c : Fin 2 → 𝒪[F]} :
    incl F c ∈ thetaInv F W ↔ red F c ∈ W := by
  constructor
  · rintro ⟨c', hc', e⟩
    rwa [← incl_injective e]
  · exact fun h => ⟨c, h, rfl⟩

theorem theta_thetaInv (W : Submodule 𝓀[F] (Fin 2 → 𝓀[F])) : theta F (thetaInv F W) = W := by
  ext w
  rw [mem_theta]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact incl_mem_thetaInv.1 hc
  · intro hw
    obtain ⟨c, rfl⟩ := red_surjective w
    exact ⟨c, incl_mem_thetaInv.2 hw, rfl⟩

theorem maximalIdeal_smul_std_le_thetaInv (W : Submodule 𝓀[F] (Fin 2 → 𝓀[F])) :
    𝔪 • std F ≤ thetaInv F W := by
  intro v hv
  obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 (maximalIdeal_smul_std_le hv)
  rw [incl_mem_thetaInv, (incl_mem_maximalIdeal_smul_std_iff c).1 hv]
  exact W.zero_mem

theorem thetaInv_le_std (W : Submodule 𝓀[F] (Fin 2 → 𝓀[F])) : thetaInv F W ≤ std F := by
  rintro _ ⟨c, -, rfl⟩
  exact mem_std_iff_exists.2 ⟨c, rfl⟩

theorem theta_injOn : Set.InjOn (theta F) (between F (std F)) := fun _ hA _ hB e =>
  le_antisymm (le_of_theta_le hB.1.le hA.2.le e.le) (le_of_theta_le hA.1.le hB.2.le e.ge)

theorem theta_image_between :
    theta F '' between F (std F) = {W | W ≠ ⊥ ∧ W ≠ ⊤} := by
  ext W
  constructor
  · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
    refine ⟨fun e => h1.ne ?_, fun e => h2.ne ?_⟩
    · refine le_antisymm h1.le (le_of_theta_le le_rfl h2.le ?_)
      rw [e, theta_maximalIdeal_smul_std]
    · refine le_antisymm h2.le (le_of_theta_le h1.le le_rfl ?_)
      rw [e, theta_std]
  · rintro ⟨h1, h2⟩
    refine ⟨thetaInv F W, ⟨lt_of_le_of_ne (maximalIdeal_smul_std_le_thetaInv W) fun e => h1 ?_,
      lt_of_le_of_ne (thetaInv_le_std W) fun e => h2 ?_⟩, theta_thetaInv W⟩
    · rw [← theta_thetaInv W, ← e, theta_maximalIdeal_smul_std]
    · rw [← theta_thetaInv W, e, theta_std]

theorem ne_bot_ne_top_iff_finrank_eq_one (W : Submodule 𝓀[F] (Fin 2 → 𝓀[F])) :
    (W ≠ ⊥ ∧ W ≠ ⊤) ↔ Module.finrank 𝓀[F] W = 1 := by
  have h2 : Module.finrank 𝓀[F] (Fin 2 → 𝓀[F]) = 2 := Module.finrank_fin_fun _
  have hle := Submodule.finrank_le W
  rw [h2] at hle
  rw [Ne, ← Submodule.finrank_eq_zero, Ne]
  constructor
  · rintro ⟨h0, htop⟩
    have : Module.finrank 𝓀[F] W ≠ 2 := fun e =>
      htop (Submodule.eq_top_of_finrank_eq (e.trans h2.symm))
    omega
  · intro h
    refine ⟨by omega, fun e => ?_⟩
    rw [e, finrank_top, h2] at h
    omega

theorem encard_between_std : (between F (std F)).encard = ((Nat.card 𝓀[F] + 1 : ℕ) : ℕ∞) := by
  rw [← theta_injOn.encard_image, theta_image_between]
  simp_rw [ne_bot_ne_top_iff_finrank_eq_one]
  change ENat.card {W : Submodule 𝓀[F] (Fin 2 → 𝓀[F]) // Module.finrank 𝓀[F] W = 1} = _
  rw [← ENat.card_congr (Projectivization.equivSubmodule 𝓀[F] (Fin 2 → 𝓀[F])),
    ENat.card_eq_coe_natCard,
    Projectivization.card_of_finrank_two _ _ (Module.finrank_fin_fun _)]

theorem between_glImage (g : GL (Fin 2) F) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    between F (glImage F (Fin 2) g N) = glImage F (Fin 2) g '' between F N := by
  ext A
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨glImage F (Fin 2) g⁻¹ A, ⟨?_, ?_⟩, glImage_glImage_inv g A⟩
    · rw [← glImage_lt_iff g, glImage_glImage_inv, glImage_maximalIdeal_smul]
      exact h1
    · rw [← glImage_lt_iff g, glImage_glImage_inv]
      exact h2
  · rintro ⟨B, ⟨h1, h2⟩, rfl⟩
    exact ⟨by rw [← glImage_maximalIdeal_smul, glImage_lt_iff]; exact h1,
      (glImage_lt_iff g).2 h2⟩

theorem encard_between {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    (between F L).encard = ((Nat.card 𝓀[F] + 1 : ℕ) : ℕ∞) := by
  obtain ⟨g, rfl⟩ := exists_glImage_std hL
  rw [between_glImage, (glImage_injective g).encard_image, encard_between_std]

theorem units_smul_maximalIdeal_smul (a : Fˣ) (N : Submodule 𝒪[F] (Fin 2 → F)) :
    a • (𝔪 • N) = 𝔪 • (a • N) := by
  rw [maximalIdeal_smul, maximalIdeal_smul, smul_comm]

/-- The neighbours of `[L]` are the classes of the submodules strictly between `𝔪 L` and `L`,
each of them counted once. -/
theorem encard_neighborSet_cls {L : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F) :
    ((latticeGraph F).neighborSet (cls L hL)).encard = (between F L).encard := by
  let f : between F L → (latticeGraph F).neighborSet (cls L hL) := fun A =>
    ⟨cls A.1 (isLattice_of_le hL A.2.1.le A.2.2.le), latticeGraph_adj_cls hL _ A.2.1 A.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩ e
      have e' := congrArg Subtype.val e
      exact Subtype.ext (eq_of_cls_eq_of_normalized _ _ e' hA2.le (not_le_of_lt_of_le hA1 le_rfl)
        hB2.le (not_le_of_lt_of_le hB1 le_rfl))
    · rintro ⟨Y, L₀, L₀', hX, rfl, h1, h2⟩
      obtain ⟨a, ha⟩ := (cls_eq_cls_iff hL L₀.isLattice).1 hX
      have hL₀ : L = a⁻¹ • L₀.carrier := by rw [ha, inv_smul_smul]
      have hB1 : 𝔪 • L < a⁻¹ • L₀'.carrier := by
        rw [hL₀, ← units_smul_maximalIdeal_smul, units_smul_lt_iff]
        exact h1
      have hB2 : a⁻¹ • L₀'.carrier < L := by
        rw [hL₀, units_smul_lt_iff]
        exact h2
      refine ⟨⟨_, hB1, hB2⟩, Subtype.ext ?_⟩
      exact cls_units_smul L₀'.isLattice _
  exact (Set.encard_congr (Equiv.ofBijective f hf)).symm

/-- **Every vertex of the lattice graph has `q + 1` neighbours**, `q = |𝓀[F]|`. -/
theorem encard_neighborSet (X : LatticeClass F (Fin 2)) :
    ((latticeGraph F).neighborSet X).encard = ((Nat.card 𝓀[F] + 1 : ℕ) : ℕ∞) := by
  obtain ⟨L, rfl⟩ := LatticeClass.mk_surjective X
  exact (encard_neighborSet_cls L.isLattice).trans (encard_between L.isLattice)

/-! ### Stabilizers and the action of `GL_2(𝒪[F])` -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_stabilizer_iff {g : GL (Fin 2) F} {L : ValuationRingLattice F (Fin 2)} :
    g ∈ MulAction.stabilizer (GL (Fin 2) F) L ↔ glImage F (Fin 2) g L.carrier = L.carrier := by
  rw [MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg ValuationRingLattice.carrier h, fun h => ValuationRingLattice.ext h⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cls_glImage (g : GL (Fin 2) F) {N : Submodule 𝒪[F] (Fin 2 → F)} (hN : N.IsLattice F) :
    cls (glImage F (Fin 2) g N) (isLattice_glImage g hN) = g • cls N hN :=
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_std_le_iff (g : GL (Fin 2) F) :
    glImage F (Fin 2) g (std F) ≤ std F ↔ ∀ i j, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] := by
  constructor
  · intro h i j
    have hm : (g : Matrix (Fin 2) (Fin 2) F) *ᵥ Pi.single j 1 ∈ glImage F (Fin 2) g (std F) :=
      ⟨_, single_mem_std j, rfl⟩
    have := h hm i
    rwa [Matrix.mulVec_single_one] at this
  · rintro h _ ⟨w, hw, rfl⟩ i
    change ((g : Matrix (Fin 2) (Fin 2) F) *ᵥ w) i ∈ 𝒪[F]
    rw [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ fun j _ => mul_mem (h i j) (hw j)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `g ∈ GL_2(F)` stabilizes `𝒪[F]²` exactly when the entries of `g` and `g⁻¹` lie in `𝒪[F]`. -/
theorem glImage_std_eq_iff (g : GL (Fin 2) F) :
    glImage F (Fin 2) g (std F) = std F ↔ (∀ i j, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]) ∧
      ∀ i j, ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] := by
  rw [← glImage_std_le_iff, ← glImage_std_le_iff]
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    conv_lhs => rw [← h]
    rw [glImage_inv_glImage]
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    have := glImage_mono g h2
    rwa [glImage_glImage_inv] at this

variable (F) in
/-- The inclusion `GL_2(𝒪[F]) → GL_2(F)`. -/
abbrev glO : GL (Fin 2) 𝒪[F] →* GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glO_mulVec_incl (k : GL (Fin 2) 𝒪[F]) (c : Fin 2 → 𝒪[F]) :
    ((glO F k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ incl F c =
      incl F ((k : Matrix (Fin 2) (Fin 2) 𝒪[F]) *ᵥ c) := by
  funext i
  exact (RingHom.map_mulVec (algebraMap 𝒪[F] F) (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) c i).symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem incl_mem_glImage_glO {N : Submodule 𝒪[F] (Fin 2 → F)} (k : GL (Fin 2) 𝒪[F])
    {c : Fin 2 → 𝒪[F]} (hc : incl F c ∈ N) :
    incl F ((k : Matrix (Fin 2) (Fin 2) 𝒪[F]) *ᵥ c) ∈ glImage F (Fin 2) (glO F k) N :=
  ⟨incl F c, hc, glO_mulVec_incl k c⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem glImage_glO_std (k : GL (Fin 2) 𝒪[F]) : glImage F (Fin 2) (glO F k) (std F) = std F := by
  have key : ∀ k : GL (Fin 2) 𝒪[F], glImage F (Fin 2) (glO F k) (std F) ≤ std F := by
    intro k
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 hv
    exact mem_std_iff_exists.2 ⟨_, (glO_mulVec_incl k c).symm⟩
  refine le_antisymm (key k) ?_
  have h := glImage_mono (glO F k) (key k⁻¹)
  rwa [map_inv, glImage_glImage_inv] at h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem incl_single (i : Fin 2) : incl F (Pi.single i 1) = Pi.single i (1 : F) := by
  funext j
  rw [incl_apply]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    rfl

theorem exists_isUnit_of_red_ne_zero {c : Fin 2 → 𝒪[F]} (hc : red F c ≠ 0) :
    ∃ i, IsUnit (c i) := by
  by_contra h
  push Not at h
  apply hc
  funext i
  rw [red_apply, Pi.zero_apply]
  exact (IsLocalRing.residue_eq_zero_iff _).2
    ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (h i)))

/-- A vector of `𝒪[F]²` with nonzero reduction is the first column of a matrix in
`GL_2(𝒪[F])`. -/
theorem exists_mulVec_single_eq {c : Fin 2 → 𝒪[F]} (hc : red F c ≠ 0) :
    ∃ k : GL (Fin 2) 𝒪[F], (k : Matrix (Fin 2) (Fin 2) 𝒪[F]) *ᵥ Pi.single 0 1 = c := by
  obtain ⟨i, hi⟩ := exists_isUnit_of_red_ne_zero hc
  fin_cases i
  · refine ⟨Matrix.GeneralLinearGroup.mk'' !![c 0, 0; c 1, 1] ?_, ?_⟩
    · simpa [Matrix.det_fin_two_of] using hi
    · funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨Matrix.GeneralLinearGroup.mk'' !![c 0, 1; c 1, 0] ?_, ?_⟩
    · simpa [Matrix.det_fin_two_of] using hi.neg
    · funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

variable (F) in
/-- The swap of the two coordinates, as an element of `GL_2(𝒪[F])`. -/
def swapO : GL (Fin 2) 𝒪[F] :=
  Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two_of])

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem swapO_mulVec_single :
    ((swapO F : GL (Fin 2) 𝒪[F]) : Matrix (Fin 2) (Fin 2) 𝒪[F]) *ᵥ Pi.single 0 1 =
      Pi.single 1 1 := by
  funext j
  fin_cases j <;> simp [swapO, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A `GL_2(𝒪[F])`-stable submodule of `𝒪[F]²` not contained in `𝔪 𝒪[F]²` is `𝒪[F]²`. -/
theorem eq_std_of_glO_stable {N : Submodule 𝒪[F] (Fin 2 → F)}
    (hN : ∀ k : GL (Fin 2) 𝒪[F], glImage F (Fin 2) (glO F k) N = N) (h1 : N ≤ std F)
    (h2 : ¬ N ≤ 𝔪 • std F) : N = std F := by
  have mem : ∀ (k : GL (Fin 2) 𝒪[F]) (c : Fin 2 → 𝒪[F]), incl F c ∈ N →
      incl F ((k : Matrix (Fin 2) (Fin 2) 𝒪[F]) *ᵥ c) ∈ N := fun k c hc => by
    rw [← hN k]
    exact incl_mem_glImage_glO k hc
  obtain ⟨v, hvN, hv⟩ := Set.not_subset.1 h2
  obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 (h1 hvN)
  have hc : red F c ≠ 0 := fun e => hv ((incl_mem_maximalIdeal_smul_std_iff c).2 e)
  obtain ⟨k, hk⟩ := exists_mulVec_single_eq hc
  have e0 : incl F (Pi.single 0 1) ∈ N := by
    have := mem k⁻¹ c hvN
    rwa [← hk, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
  have e1 : incl F (Pi.single 1 1) ∈ N := by
    have := mem (swapO F) _ e0
    rwa [swapO_mulVec_single] at this
  refine le_antisymm h1 fun v hv => ?_
  obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 hv
  have e : c = c 0 • Pi.single 0 1 + c 1 • Pi.single 1 1 := by
    funext j
    fin_cases j <;> simp
  rw [e, map_add, map_smul, map_smul]
  exact N.add_mem (N.smul_mem _ e0) (N.smul_mem _ e1)

theorem cls_eq_std_of_glO_stable {M : Submodule 𝒪[F] (Fin 2 → F)} (hM : M.IsLattice F)
    (h : ∀ k : GL (Fin 2) 𝒪[F], glImage F (Fin 2) (glO F k) M = M) :
    cls M hM = cls (std F) std_isLattice := by
  obtain ⟨n, hn1, hn2⟩ := exists_normalized hM (std_isLattice (F := F))
  have := eq_std_of_glO_stable (N := unifF F ^ n • M)
    (fun k => by rw [glImage_smul, h k]) hn1 hn2
  rw [← cls_units_smul hM (unifF F ^ n)]
  exact cls_congr this _ _

/-- **Lattices with the same stabilizer are homothetic.** -/
theorem mk_eq_mk_of_stabilizer_le {L M : ValuationRingLattice F (Fin 2)}
    (h : MulAction.stabilizer (GL (Fin 2) F) L ≤ MulAction.stabilizer (GL (Fin 2) F) M) :
    LatticeClass.mk L = LatticeClass.mk M := by
  obtain ⟨g, hg⟩ := exists_glImage_std L.isLattice
  have hM' : ∀ k : GL (Fin 2) 𝒪[F],
      glImage F (Fin 2) (glO F k) (glImage F (Fin 2) g⁻¹ M.carrier) =
        glImage F (Fin 2) g⁻¹ M.carrier := by
    intro k
    have hk : g * glO F k * g⁻¹ ∈ MulAction.stabilizer (GL (Fin 2) F) L := by
      rw [mem_stabilizer_iff, ← hg, glImage_mul, glImage_mul, glImage_inv_glImage,
        glImage_glO_std]
    have := mem_stabilizer_iff.1 (h hk)
    rw [glImage_mul, glImage_mul] at this
    calc _ = glImage F (Fin 2) g⁻¹ (glImage F (Fin 2) g (glImage F (Fin 2) (glO F k)
          (glImage F (Fin 2) g⁻¹ M.carrier))) := (glImage_inv_glImage g _).symm
      _ = _ := by rw [this]
  have e := congrArg (g • ·) (cls_eq_std_of_glO_stable (isLattice_glImage g⁻¹ M.isLattice) hM')
  rw [← cls_glImage, ← cls_glImage, cls_congr (glImage_glImage_inv g _) _ M.isLattice,
    cls_congr hg _ L.isLattice] at e
  exact e.symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Homothetic lattices have the same stabilizer. -/
theorem stabilizer_eq_of_mk_eq {L M : ValuationRingLattice F (Fin 2)}
    (h : LatticeClass.mk L = LatticeClass.mk M) :
    MulAction.stabilizer (GL (Fin 2) F) L = MulAction.stabilizer (GL (Fin 2) F) M := by
  obtain ⟨a, ha⟩ := LatticeClass.mk_eq_mk_iff.1 h
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ha, glImage_smul, smul_left_cancel_iff]

/-- **Lattices with the same stabilizer are homothetic**, and conversely. -/
theorem mk_eq_mk_iff_stabilizer_eq {L M : ValuationRingLattice F (Fin 2)} :
    LatticeClass.mk L = LatticeClass.mk M ↔
      MulAction.stabilizer (GL (Fin 2) F) L = MulAction.stabilizer (GL (Fin 2) F) M :=
  ⟨stabilizer_eq_of_mk_eq, fun h => mk_eq_mk_of_stabilizer_le h.le⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of `GL_2(F)` stabilizes `𝒪[F]²` exactly when it lies in the image of
`GL_2(𝒪[F])`. -/
theorem glImage_std_eq_iff_mem_range (g : GL (Fin 2) F) :
    glImage F (Fin 2) g (std F) = std F ↔ g ∈ (glO F).range := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (glImage_std_eq_iff g).1 h
    let M : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨_, h1 i j⟩
    let M' : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨_, h2 i j⟩
    have hM : (algebraMap 𝒪[F] F).mapMatrix M = (g : Matrix (Fin 2) (Fin 2) F) := rfl
    have hM' : (algebraMap 𝒪[F] F).mapMatrix M' =
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := rfl
    have inj : Function.Injective
        ((algebraMap 𝒪[F] F).mapMatrix : Matrix (Fin 2) (Fin 2) 𝒪[F] → _) := fun A B e =>
      Matrix.ext fun i j => Subtype.ext (congrFun (congrFun e i) j)
    refine ⟨⟨M, M', inj ?_, inj ?_⟩, ?_⟩
    · rw [map_mul, hM, hM', map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    · rw [map_mul, hM, hM', map_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · exact Matrix.GeneralLinearGroup.ext fun i j => rfl
  · rintro ⟨k, rfl⟩
    exact glImage_glO_std k

/-! ### Edges and the lattice `𝒪[F] ⊕ 𝔪` -/

variable (F) in
/-- The lattice `𝒪[F] ⊕ 𝔪 ⊆ F²` of vectors of `𝒪[F]²` whose second coordinate lies in `𝔪`. -/
def std₁ : Submodule 𝒪[F] (Fin 2 → F) :=
  thetaInv F (LinearMap.ker (LinearMap.proj (1 : Fin 2) : (Fin 2 → 𝓀[F]) →ₗ[𝓀[F]] 𝓀[F]))

theorem incl_mem_std₁_iff (c : Fin 2 → 𝒪[F]) : incl F c ∈ std₁ F ↔ c 1 ∈ 𝔪 := by
  rw [std₁, incl_mem_thetaInv, LinearMap.mem_ker, LinearMap.proj_apply, red_apply,
    IsLocalRing.residue_eq_zero_iff]

theorem std₁_le_std : std₁ F ≤ std F :=
  thetaInv_le_std _

theorem maximalIdeal_smul_std_le_std₁ : 𝔪 • std F ≤ std₁ F :=
  maximalIdeal_smul_std_le_thetaInv _

/-- `𝔪 𝒪[F]² ⊊ 𝒪[F] ⊕ 𝔪 ⊊ 𝒪[F]²`. -/
theorem std₁_mem_between : std₁ F ∈ between F (std F) := by
  refine ⟨lt_of_le_of_ne maximalIdeal_smul_std_le_std₁ fun e => ?_,
    lt_of_le_of_ne std₁_le_std fun e => ?_⟩
  · have h0 : incl F (Pi.single 0 1) ∈ std₁ F := by
      rw [incl_mem_std₁_iff, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact zero_mem _
    rw [← e, incl_mem_maximalIdeal_smul_std_iff] at h0
    have h00 := congrFun h0 0
    rw [red_apply, Pi.single_eq_same, map_one, Pi.zero_apply] at h00
    exact one_ne_zero h00
  · have h1 : incl F (Pi.single 1 1) ∈ std₁ F := by
      rw [e]
      exact mem_std_iff_exists.2 ⟨_, rfl⟩
    rw [incl_mem_std₁_iff, Pi.single_eq_same] at h1
    exact IsLocalRing.notMem_maximalIdeal.2 isUnit_one h1

/-- `GL_2(𝒪[F])` acts transitively on the submodules strictly between `𝔪 𝒪[F]²` and `𝒪[F]²`:
each of them is the image of `𝒪[F] ⊕ 𝔪`. -/
theorem exists_glO_std₁ {A : Submodule 𝒪[F] (Fin 2 → F)} (hA : A ∈ between F (std F)) :
    ∃ k : GL (Fin 2) 𝒪[F], glImage F (Fin 2) (glO F k) (std₁ F) = A := by
  obtain ⟨v, hvA, hv⟩ := IsConcreteLE.exists_of_lt hA.1
  obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 (hA.2.le hvA)
  have hc : red F c ≠ 0 := fun e => hv ((incl_mem_maximalIdeal_smul_std_iff c).2 e)
  obtain ⟨k, hk⟩ := exists_mulVec_single_eq hc
  refine ⟨k, ?_⟩
  have hB : glImage F (Fin 2) (glO F k) (std₁ F) ∈ between F (std F) := by
    have := between_glImage (glO F k) (std F)
    rw [glImage_glO_std] at this
    rw [this]
    exact ⟨_, std₁_mem_between, rfl⟩
  have hBA : glImage F (Fin 2) (glO F k) (std₁ F) ≤ A := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨d, rfl⟩ := mem_std_iff_exists.1 (std₁_le_std hw)
    have hd1 : d 1 ∈ 𝔪 := (incl_mem_std₁_iff d).1 hw
    have e : d = d 0 • Pi.single 0 1 + Pi.single 1 (d 1) := by
      funext j
      fin_cases j <;> simp
    change ((glO F k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ incl F d ∈ A
    have h𝔪 : incl F (Pi.single 1 (d 1)) ∈ 𝔪 • std F := by
      rw [incl_mem_maximalIdeal_smul_std_iff]
      funext j
      rw [red_apply, Pi.zero_apply, IsLocalRing.residue_eq_zero_iff]
      fin_cases j
      · simp
      · simpa using hd1
    have h𝔪' := incl_mem_glImage_glO k h𝔪
    rw [glImage_maximalIdeal_smul, glImage_glO_std] at h𝔪'
    rw [glO_mulVec_incl, e, Matrix.mulVec_add, Matrix.mulVec_smul, hk, map_add, map_smul]
    exact A.add_mem (A.smul_mem _ hvA) (hA.1.le h𝔪')
  rcases length_two std_isLattice hB.1.le hBA hA.2.le with e | e | e
  · exact absurd e hB.1.ne'
  · exact e
  · exact absurd e hA.2.ne

/-- **Edges are conjugate.** If `L` is a lattice and `𝔪 L ⊊ A ⊊ L`, then some `g ∈ GL_2(F)`
carries `𝒪[F]²` to `L` and `𝒪[F] ⊕ 𝔪` to `A`. -/
theorem exists_glImage_std_std₁ {L A : Submodule 𝒪[F] (Fin 2 → F)} (hL : L.IsLattice F)
    (hA : A ∈ between F L) :
    ∃ g : GL (Fin 2) F, glImage F (Fin 2) g (std F) = L ∧ glImage F (Fin 2) g (std₁ F) = A := by
  obtain ⟨h, rfl⟩ := exists_glImage_std hL
  rw [between_glImage] at hA
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨k, hk⟩ := exists_glO_std₁ hA'
  exact ⟨h * glO F k, by rw [glImage_mul, glImage_glO_std], by rw [glImage_mul, hk]⟩

/-- If `ϖ` generates `𝔪` and `δ = diag(1, ϖ)`, then `δ 𝒪[F]² = 𝒪[F] ⊕ 𝔪`. -/
theorem glImage_diagonal_std {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {δ : GL (Fin 2) F}
    (hδ : (δ : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![1, (ϖ : F)]) :
    glImage F (Fin 2) δ (std F) = std₁ F := by
  have h𝔪 := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have key : ∀ c : Fin 2 → 𝒪[F],
      (δ : Matrix (Fin 2) (Fin 2) F) *ᵥ incl F c = incl F ![c 0, ϖ * c 1] := by
    intro c
    rw [hδ]
    funext j
    rw [Matrix.mulVec_diagonal, incl_apply, incl_apply]
    fin_cases j <;> simp
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := mem_std_iff_exists.1 hw
    change (δ : Matrix (Fin 2) (Fin 2) F) *ᵥ incl F c ∈ std₁ F
    rw [key, incl_mem_std₁_iff, h𝔪]
    exact Ideal.mem_span_singleton'.2 ⟨c 1, mul_comm _ _⟩
  · intro hv
    obtain ⟨d, rfl⟩ := mem_std_iff_exists.1 (std₁_le_std hv)
    have hd := (incl_mem_std₁_iff d).1 hv
    rw [h𝔪, Ideal.mem_span_singleton'] at hd
    obtain ⟨e, he⟩ := hd
    refine ⟨incl F ![d 0, e], mem_std_iff_exists.2 ⟨_, rfl⟩, ?_⟩
    change (δ : Matrix (Fin 2) (Fin 2) F) *ᵥ incl F ![d 0, e] = incl F d
    rw [key]
    congr 1
    funext j
    fin_cases j
    · rfl
    · simp [← he, mul_comm]

/-! ### Statements for `ValuationRingLattice` -/

variable (F) in
/-- The standard lattice `𝒪[F]²`. -/
def stdLattice : ValuationRingLattice F (Fin 2) :=
  ⟨std F, std_isLattice⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem stdLattice_carrier : (stdLattice F).carrier = std F :=
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A vector lies in `𝒪[F]²` exactly when both of its coordinates are integral. -/
theorem mem_stdLattice {v : Fin 2 → F} : v ∈ (stdLattice F).carrier ↔ ∀ i, v i ∈ 𝒪[F] :=
  Iff.rfl

/-- `GL_2(F)` acts transitively on the lattices in `F²`. -/
theorem exists_smul_stdLattice (L : ValuationRingLattice F (Fin 2)) :
    ∃ g : GL (Fin 2) F, g • stdLattice F = L := by
  obtain ⟨g, hg⟩ := exists_glImage_std L.isLattice
  exact ⟨g, ValuationRingLattice.ext hg⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The stabilizer of `𝒪[F]²` in `GL_2(F)` is the image of `GL_2(𝒪[F])`. -/
theorem smul_stdLattice_eq_iff (k : GL (Fin 2) F) :
    k • stdLattice F = stdLattice F ↔ k ∈ (glO F).range := by
  rw [← glImage_std_eq_iff_mem_range]
  exact ⟨fun h => congrArg ValuationRingLattice.carrier h, fun h => ValuationRingLattice.ext h⟩

/-- If `ϖ` generates `𝔪` and `δ = diag(1, ϖ)`, then `𝔪 𝒪[F]² ⊊ δ 𝒪[F]²`. -/
theorem maximalIdeal_smul_lt_smul_stdLattice {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {δ : GL (Fin 2) F}
    (hδ : (δ : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![1, (ϖ : F)]) :
    𝔪 • (stdLattice F).carrier < (δ • stdLattice F).carrier := by
  rw [ValuationRingLattice.carrier_smul, stdLattice_carrier, glImage_diagonal_std hϖ hδ]
  exact std₁_mem_between.1

/-- If `ϖ` generates `𝔪` and `δ = diag(1, ϖ)`, then `δ 𝒪[F]² ⊊ 𝒪[F]²`. -/
theorem smul_stdLattice_lt {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {δ : GL (Fin 2) F}
    (hδ : (δ : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![1, (ϖ : F)]) :
    (δ • stdLattice F).carrier < (stdLattice F).carrier := by
  rw [ValuationRingLattice.carrier_smul, stdLattice_carrier, glImage_diagonal_std hϖ hδ]
  exact std₁_mem_between.2

/-- **Edges are conjugate**, for `ValuationRingLattice`: if `𝔪 L ⊊ L' ⊊ L`, `ϖ` generates `𝔪`
and `δ = diag(1, ϖ)`, then `(L, L') = g (𝒪[F]², δ 𝒪[F]²)` for some `g ∈ GL_2(F)`. -/
theorem exists_smul_eq_of_lt {L L' : ValuationRingLattice F (Fin 2)}
    (h1 : 𝔪 • L.carrier < L'.carrier) (h2 : L'.carrier < L.carrier) {ϖ : 𝒪[F]}
    (hϖ : Irreducible ϖ) {δ : GL (Fin 2) F}
    (hδ : (δ : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![1, (ϖ : F)]) :
    ∃ g : GL (Fin 2) F, g • stdLattice F = L ∧ g • (δ • stdLattice F) = L' := by
  obtain ⟨g, hg, hg'⟩ := exists_glImage_std_std₁ L.isLattice ⟨h1, h2⟩
  refine ⟨g, ValuationRingLattice.ext hg, ValuationRingLattice.ext ?_⟩
  rw [ValuationRingLattice.carrier_smul, ValuationRingLattice.carrier_smul, stdLattice_carrier,
    glImage_diagonal_std hϖ hδ, hg']

/-- `GL_2(F)` acts on the lattice graph by automorphisms. -/
theorem latticeAdj_smul (g : GL (Fin 2) F) {X Y : LatticeClass F (Fin 2)}
    (h : LatticeAdj F X Y) : LatticeAdj F (g • X) (g • Y) := by
  obtain ⟨L, L', rfl, rfl, h1, h2⟩ := h
  refine ⟨g • L, g • L', LatticeClass.smul_mk g L, LatticeClass.smul_mk g L', ?_, ?_⟩
  · rw [ValuationRingLattice.carrier_smul, ValuationRingLattice.carrier_smul,
      ← glImage_maximalIdeal_smul, glImage_lt_iff]
    exact h1
  · rw [ValuationRingLattice.carrier_smul, ValuationRingLattice.carrier_smul, glImage_lt_iff]
    exact h2

theorem latticeGraph_adj_smul_iff (g : GL (Fin 2) F) {X Y : LatticeClass F (Fin 2)} :
    (latticeGraph F).Adj (g • X) (g • Y) ↔ (latticeGraph F).Adj X Y :=
  ⟨fun h => by
    have := latticeAdj_smul g⁻¹ h
    rwa [inv_smul_smul, inv_smul_smul] at this, latticeAdj_smul g⟩

/-! ### The order-one uniformizer -/

variable (F) in
/-- The order-one element `LocalField.uniformizer F`, as an element of `𝒪[F]`. -/
def uniformizerInt : 𝒪[F] :=
  ⟨LocalField.uniformizer F, (FML.ord_nonneg_iff_mem_integer F _).mp (by
    rw [LocalField.ord_uniformizer]
    exact zero_le_one)⟩

variable (F) in
theorem uniformizerInt_coe : (uniformizerInt F : F) = LocalField.uniformizer F :=
  rfl

variable (F) in
/-- The order-one element `LocalField.uniformizer F` generates the maximal ideal of `𝒪[F]`. -/
theorem uniformizerInt_irreducible : Irreducible (uniformizerInt F) := by
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  let v := ValuativeRel.valuation F
  have hPos (z : 𝒪[F]) : z ∈ 𝔪 ↔ 0 < FML.ord F (z : F) := by
    change z ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ _
    rw [Valuation.mem_maximalIdeal_iff _ v, ← v.vlt_one_iff, ← FML.ord_lt_ord_iff, FML.ord_one]
  apply le_antisymm
  · intro z hz
    have hOrd := (hPos z).mp hz
    have hOrd' : 1 ≤ FML.ord F (z : F) := by
      rcases eq_or_ne (FML.ord F (z : F)) ⊤ with h | h
      · rw [h]
        exact le_top
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← hn] at hOrd ⊢
        exact_mod_cast (show 1 ≤ n by exact Int.add_one_le_iff.mpr (by exact_mod_cast hOrd))
    change z ∈ (Ideal.span {uniformizerInt F} : Set 𝒪[F])
    rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
    apply (v.vle_iff_le).mp
    apply (FML.ord_le_ord_iff F (uniformizerInt F : F) (z : F)).mp
    rwa [uniformizerInt_coe, LocalField.ord_uniformizer]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [hPos, uniformizerInt_coe, LocalField.ord_uniformizer]
    exact zero_lt_one

end LatticeTree

end Langlands.Geometry.Building
