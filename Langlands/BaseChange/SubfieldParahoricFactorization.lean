import Langlands.BaseChange.SubfieldStandardChain
import Langlands.BaseChange.RepeatedBlockShape
import Langlands.BushnellKutzko.LatticeChainLayerIntertwining
import Langlands.BushnellKutzko.RelativeSplittingCoordinates

/-! # The parahoric factorization of Waldspurger VI 3

Let `E/F` be a finite extension of non-archimedean local fields with ramification index `e` and
residue degree `f`, acting `F`-linearly on `F^n` so that `E^×` normalizes the composition chain
`L^D` of the block shape `D = (f, …, f)` (the compatibility of the `E`-structure with the
lattice chains, Waldspurger VI 1). For a block shape `α` of `n / e` and `g ∈ GL_n(F)` such that
`E^×` normalizes `g L^{α^e}` (what steps (1) and (4) of the proof of Waldspurger's lemma VI 3
establish), `f` divides every block size of `α` and `g = g' u` with `g'` `E`-linear and
`u ∈ I_{α^e}` (the conclusion of that lemma).

* For `0 ≤ r < t`, `t` the number of blocks, the lattice of index `q t + r` of a composition
  chain depends only on `q` and on the first coordinate of the last `r` blocks.
* If every block boundary of `C` is one of `D`, every lattice of `L^C` is one of `L^D`.
* A shape with all blocks of size `f` is periodic under translation by `k f` coordinates.
* If `E^×` normalizes `L^D`, `D = (f, …, f)`, and `f` divides the block sizes of `α`, then `E^×`
  normalizes `L^{α^e}`: a scalar `a ∈ E^×` moves the lattices of `L^D` as a power of `ζ^{n/e}`
  does, and these powers normalize `L^{α^e}`. -/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe uF uE

namespace SubfieldParahoricFactorization

section Cutoff

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}

/-- For `0 ≤ r < t`, `t` the number of blocks of `C`, a vector lies in the lattice of index
`q t + r` of the composition chain of `C` if and only if its nonzero coordinates have order at
least `q`, and at least `q + 1` from the first coordinate of the last `r` blocks on. -/
theorem mem_compositionChain_add_iff (C : BlockShape (m + 1)) (q : ℤ) {r : ℕ}
    (hr : r < C.length) (v : Fin (m + 1) → F) :
    v ∈ (compositionChain hϖ C).lattice (q * C.length + r) ↔
      ∀ k, v k ≠ 0 → q ≤ ordOf hϖ (v k) ∧
        ((k : ℕ) < C.startN (C.length - r) ∨ q + 1 ≤ ordOf hϖ (v k)) := by
  rw [mem_compositionChain]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  have hj := coe_compositionJump C k
  have hb := (blockIndex C k).isLt
  have hcut : (k : ℕ) < C.startN (C.length - r) ↔ (r : ℤ) ≤ (compositionJump C k : ℕ) := by
    rw [C.lt_startN_iff]
    omega
  rw [hcut]
  have ht : (r : ℤ) < C.length := by exact_mod_cast hr
  have hj0 : (0 : ℤ) ≤ (compositionJump C k : ℕ) := by positivity
  have hjt : ((compositionJump C k : ℕ) : ℤ) < C.length := by
    exact_mod_cast (compositionJump C k).isLt
  constructor
  · intro h
    have hq : q ≤ ordOf hϖ (v k) := by
      by_contra hlt
      push Not at hlt
      have : (C.length : ℤ) * ordOf hϖ (v k) ≤ (C.length : ℤ) * (q - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    refine ⟨hq, ?_⟩
    rcases hq.lt_or_eq with hlt | heq
    · right
      omega
    · left
      rw [← heq] at h
      nlinarith
  · rintro ⟨hq, h | h⟩
    · have : (C.length : ℤ) * q ≤ (C.length : ℤ) * ordOf hϖ (v k) :=
        mul_le_mul_of_nonneg_left hq (by omega)
      nlinarith
    · have : (C.length : ℤ) * (q + 1) ≤ (C.length : ℤ) * ordOf hϖ (v k) :=
        mul_le_mul_of_nonneg_left h (by omega)
      nlinarith

/-- Two composition chains share a lattice when the corresponding block boundaries agree. -/
theorem compositionChain_lattice_eq_of_startN_eq (C D : BlockShape (m + 1)) (q : ℤ) {r r' : ℕ}
    (hr : r < C.length) (hr' : r' < D.length)
    (h : C.startN (C.length - r) = D.startN (D.length - r')) :
    (compositionChain hϖ C).lattice (q * C.length + r) =
      (compositionChain hϖ D).lattice (q * D.length + r') := by
  ext v
  rw [mem_compositionChain_add_iff hϖ C q hr, mem_compositionChain_add_iff hϖ D q hr', h]

/-- If every block boundary of `C` is a block boundary of `D`, every lattice of the composition
chain of `C` is a lattice of the composition chain of `D`. -/
theorem exists_compositionChain_lattice_eq (C D : BlockShape (m + 1))
    (h : ∀ x, 0 < x → x ≤ C.length → ∃ y, 0 < y ∧ y ≤ D.length ∧ C.startN x = D.startN y)
    (i : ℤ) : ∃ j, (compositionChain hϖ C).lattice i = (compositionChain hϖ D).lattice j := by
  have ht : (0 : ℤ) < C.length := by exact_mod_cast (blockIndex C 0).pos
  have h0 := Int.emod_nonneg i ht.ne'
  have h1 := Int.emod_lt_of_pos i ht
  obtain ⟨q, r, hr, rfl⟩ : ∃ (q : ℤ) (r : ℕ), r < C.length ∧ i = q * C.length + r := by
    refine ⟨i / C.length, (i % C.length).toNat, by omega, ?_⟩
    have := Int.emod_def i C.length
    rw [Int.toNat_of_nonneg h0]
    linarith [mul_comm ((C.length : ℤ)) (i / C.length)]
  obtain ⟨y, hy0, hyD, hxy⟩ := h (C.length - r) (by omega) (by omega)
  refine ⟨q * D.length + ((D.length - y : ℕ) : ℤ), ?_⟩
  apply compositionChain_lattice_eq_of_startN_eq hϖ C D q hr (by omega)
  rw [hxy, Nat.sub_sub_self hyD]

end Cutoff

/-! ### Shapes with blocks of equal size -/

section Constant

variable {m : ℕ} (D : BlockShape (m + 1)) {f : ℕ} (hD : ∀ j, D.size j = f)

include hD in
theorem startN_of_size_eq {y : ℕ} (hy : y ≤ D.length) : D.startN y = y * f := by
  induction y with
  | zero => rw [RepeatedBlockShape.startN_zero, zero_mul]
  | succ y ih =>
    have h := D.startN_succ ⟨y, by omega⟩
    change D.startN (y + 1) = D.startN y + D.size ⟨y, _⟩ at h
    rw [h, ih (by omega), hD, add_mul, one_mul]

include hD in
theorem length_mul_of_size_eq : D.length * f = m + 1 := by
  have h := D.sum_eq
  simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

include hD in
theorem size_pos_of_size_eq : 0 < f := by
  have h := D.positive (blockIndex D 0)
  rwa [hD] at h

include hD in
theorem blockIndex_of_size_eq (k : Fin (m + 1)) : (blockIndex D k : ℕ) = k / f := by
  have hf := size_pos_of_size_eq D hD
  have hspec := D.blockIndex_spec k
  rw [startN_of_size_eq D hD (blockIndex D k).isLt.le, hD] at hspec
  symm
  apply Nat.div_eq_of_lt_le hspec.1
  rw [add_one_mul]
  exact hspec.2

include hD in
/-- A shape with all blocks of size `f` is periodic under translation by `k f` coordinates and
`k` blocks, for `k` at most the number of blocks. -/
theorem isShiftPeriodic_of_size_eq {k' : ℕ} (hk' : k' ≤ D.length) :
    IsShiftPeriodic D (k' * f) k' := by
  have hf := size_pos_of_size_eq D hD
  have hn := length_mul_of_size_eq D hD
  refine ⟨fun k h => ?_, fun k h h' => ?_⟩
  · rw [blockIndex_of_size_eq D hD, blockIndex_of_size_eq D hD]
    exact Nat.add_mul_div_right _ _ hf
  · rw [blockIndex_of_size_eq D hD, blockIndex_of_size_eq D hD]
    change ((k : ℕ) + k' * f - (m + 1)) / f + D.length = (k : ℕ) / f + k'
    have hsub : (D.length - k') * f = D.length * f - k' * f := Nat.sub_mul _ _ _
    have hkf : k' * f ≤ D.length * f := Nat.mul_le_mul_right f hk'
    have hk : (k : ℕ) = ((k : ℕ) + k' * f - (m + 1)) + (D.length - k') * f := by
      rw [hsub]
      omega
    have hdiv : (k : ℕ) / f = ((k : ℕ) + k' * f - (m + 1)) / f + (D.length - k') := by
      conv_lhs => rw [hk]
      exact Nat.add_mul_div_right _ _ hf
    omega

end Constant

/-! ### Normalization of `L^{α^e}` by the field -/

section Field

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_eq_of_mem_iff (x : (Module.End F (Fin (m + 1) → F))ˣ)
    (A B : Submodule 𝒪[F] (Fin (m + 1) → F))
    (h : ∀ v, (x : Module.End F (Fin (m + 1) → F)) v ∈ B ↔ v ∈ A) :
    A.map ((x : Module.End F (Fin (m + 1) → F)).restrictScalars 𝒪[F]) = B := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (h v).2 hv
  · intro hw
    refine ⟨((x⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F)) w,
      (h _).1 ?_, ?_⟩
    · rwa [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Module.End.one_apply]
    · change (x : Module.End F (Fin (m + 1) → F))
        (((x⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F)) w) = w
      rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Module.End.one_apply]

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]

/-- Let `E^×` normalize the composition chain of a shape `D` with all blocks of size `f`, let
`α` be a block shape of `s` with `e s = n`, `e` the ramification index of `E/F`, and let `f`
divide every block size of `α`. Then `E^×` normalizes the composition chain of `α^e`. -/
theorem subfieldUnits_mem_stabilizer_repeatShape (D : BlockShape (m + 1)) {f : ℕ}
    (hD : ∀ j, D.size j = f)
    (hDE : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      (compositionChain hϖ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex F E * s = m + 1)
    (hα : ∀ i, f ∣ α.size i) (a : Eˣ) :
    subfieldUnits F E (Fin (m + 1) → F) a ∈
      (compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).stabilizer := by
  classical
  have he0 : 0 < subfieldRamificationIndex F E :=
    Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have hf := size_pos_of_size_eq D hD
  have hn := length_mul_of_size_eq D hD
  obtain ⟨n', hn'⟩ : f ∣ s := by
    rw [← α.sum_eq]
    exact Finset.dvd_sum fun i _ => hα i
  have hND : D.length = subfieldRamificationIndex F E * n' := by
    apply Nat.eq_of_mul_eq_mul_right hf
    rw [hn, ← hN, hn']
    ring
  have hs : s ≤ m + 1 := by
    rw [← hN]
    exact Nat.le_mul_of_pos_left s he0
  have hperC : IsShiftPeriodic (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN) s
      α.length := isShiftPeriodic_repeatShape α _ hN
  have hperD : IsShiftPeriodic D s n' := by
    have h := isShiftPeriodic_of_size_eq D hD (k' := n')
      (by rw [hND]; exact Nat.le_mul_of_pos_left n' he0)
    rwa [Nat.mul_comm n' f, ← hn'] at h
  have hzC := rotationUnit_pow_mem_stabilizer hϖ _ hs hperC
  have hzD := rotationUnit_pow_mem_stabilizer hϖ D hs hperD
  let z : (compositionChain hϖ D).stabilizer := ⟨_, hzD⟩
  have hvz : (compositionChain hϖ D).stabilizerValuation z = n' := by
    symm
    apply (compositionChain hϖ D).stabilizerValuation_unique z 0
    apply map_eq_of_mem_iff
    intro v
    have h := rotationUnit_pow_mem_compositionChain_iff hϖ D hs hperD 0 v
    rw [zero_add] at h ⊢
    exact h
  -- the shift of `a` on `L^D` is a multiple of `n'`
  obtain ⟨ϖE, hϖE⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  have hpE : (((compositionChain hϖ D).subfieldChain E hDE).period : ℤ) = n' := by
    have h := SubfieldChainConjugacy.subfieldChain_period_mul_ramification
      (compositionChain hϖ D) hDE
    rw [period_compositionChain, hND] at h
    have he' : (subfieldRamificationIndex F E : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    push_cast at h
    exact mul_right_cancel₀ he' (by rw [h]; ring)
  have hdvd := StratumEquivalence.shift_uniformizer_dvd (compositionChain hϖ D) hDE hϖE
    a.ne_zero
  rw [RelativeSplitting.shift_uniformizer (compositionChain hϖ D) hDE hϖE, hpE] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  let x : (compositionChain hϖ D).stabilizer := ⟨_, hDE a⟩
  have hvx : (compositionChain hϖ D).stabilizerValuation x = n' * k := by
    rw [← hk, RelativeSplitting.shift_units (compositionChain hϖ D) hDE a]
    rfl
  have hvzk : (compositionChain hϖ D).stabilizerValuation (z ^ k) = n' * k := by
    rw [LatticeChain.stabilizerValuation_zpow, hvz, mul_comm]
  -- every lattice of `L^{α^e}` is a lattice of `L^D`
  have hsub := exists_compositionChain_lattice_eq hϖ
    (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN) D (fun x hx0 hxC => by
      obtain ⟨y, hy⟩ : f ∣ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).startN x := by
        unfold BlockShape.startN
        exact Finset.dvd_sum fun j _ => hα _
      have hpos : 0 < (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).startN x := by
        have h1 := (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).startN_mono
          (show 1 ≤ x from hx0)
        have h2 := (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).startN_succ
          ⟨0, by omega⟩
        change _ = _ + _ at h2
        rw [Fin.val_mk, zero_add, RepeatedBlockShape.startN_zero, zero_add] at h2
        have h3 := (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).positive ⟨0, by omega⟩
        omega
      have hle := (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).startN_le x
      refine ⟨y, Nat.pos_of_ne_zero fun h0 => by simp [h0] at hy; omega, ?_, ?_⟩
      · rw [hy, ← hn, mul_comm] at hle
        exact Nat.le_of_mul_le_mul_right hle hf
      · rw [hy, startN_of_size_eq D hD, mul_comm]
        rw [hy, ← hn, mul_comm] at hle
        exact Nat.le_of_mul_le_mul_right hle hf)
  rw [LatticeChain.mem_stabilizer]
  intro i
  obtain ⟨j, hj⟩ := hsub i
  obtain ⟨i', hi'⟩ := (LatticeChain.mem_stabilizer _).mp (zpow_mem hzC k) i
  refine ⟨i', ?_⟩
  rw [← hi', hj]
  have h1 := (compositionChain hϖ D).map_lattice_stabilizer x j
  have h2 := (compositionChain hϖ D).map_lattice_stabilizer (z ^ k) j
  rw [hvx] at h1
  rw [hvzk, Subgroup.coe_zpow] at h2
  exact h1.trans h2.symm

/-- Waldspurger VI 3: let `E^×` normalize the composition chain of the shape `D = (f, …, f)`,
`f` the residue degree of `E/F`, let `α` be a block shape of `s` with `e s = n`, `e` the
ramification index, and let `g ∈ GL_n(F)` be such that `E^×` normalizes the image under `g` of
the composition chain of `α^e`. Then `f` divides every block size of `α`, and `g = g' u` with
`g'` an `E`-linear automorphism of `F^n` and `u ∈ J0 F (blkOf α^e)`. -/
theorem dvd_and_exists_linearEquiv_mul_mem_J0 (D : BlockShape (m + 1))
    (hD : ∀ j, D.size j = subfieldResidueDegree F E)
    (hDE : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      (compositionChain hϖ D).stabilizer)
    {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex F E * s = m + 1)
    (g : GL (Fin (m + 1)) F)
    (hg : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      ((compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).mapUnit
        (Matrix.GeneralLinearGroup.toLin g)).stabilizer) :
    (∀ i, subfieldResidueDegree F E ∣ α.size i) ∧
      ∃ (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F)) (u : GL (Fin (m + 1)) F),
        u ∈ J0 F (blkOf (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)) ∧
        Matrix.GeneralLinearGroup.toLin g =
          LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F) *
            Matrix.GeneralLinearGroup.toLin u := by
  have he0 : 0 < subfieldRamificationIndex F E :=
    Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have hdiv : ∀ i, subfieldResidueDegree F E ∣ α.size i := by
    intro i
    have hi : (i : ℕ) < (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).length := by
      rw [repeatShape_length]
      exact lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left _ he0)
    have h := SubfieldStandardChain.subfieldResidueDegree_dvd_size hϖ
      (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)
      (Matrix.GeneralLinearGroup.toLin g) hg ⟨i, hi⟩
    have hsize : (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN).size ⟨i, hi⟩ =
        α.size i := by
      change α.size _ = α.size i
      exact congrArg α.size (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    rwa [hsize] at h
  exact ⟨hdiv, exists_linearEquiv_mul_mem_J0 hϖ _ g
    (subfieldUnits_mem_stabilizer_repeatShape hϖ D hD hDE α hN hdiv) hg⟩

end Field

end SubfieldParahoricFactorization

open SubfieldParahoricFactorization

/-- Coarsening of composition chains and the parahoric factorization of Waldspurger VI 3. Let
`E/F` be a finite extension of non-archimedean local fields with ramification index `e` and residue
degree `f`.

1. if every block boundary of a block shape `C` of `m + 1` is a block boundary of a block shape
   `D` of `m + 1`, every lattice of the composition chain of `C` is a lattice of the composition
   chain of `D`;
2. a block shape `D` all of whose blocks have size `f` is shift-periodic with translation `k f`
   and block shift `k`, for every `k` at most the number of blocks of `D`;
3. if `F^{m+1}` is an `E`-vector space, `E^×` normalizes the composition chain of a shape `D` all
   of whose blocks have the same size `f'`, `α` is a block shape of `s` with `e s = m + 1` and `f'`
   divides every block size of `α`, then `E^×` normalizes the composition chain of `α^e`;
4. if `F^{m+1}` is an `E`-vector space, `E^×` normalizes the composition chain of the shape
   `(f, …, f)`, `α` is a block shape of `s` with `e s = m + 1`, and `E^×` normalizes the image of
   the composition chain of `α^e` under `g ∈ GL_{m+1}(F)`, then `f` divides every block size of
   `α` and `g = g' u` with `g'` an `E`-linear automorphism and `u ∈ J0 F (blkOf α^e)`. -/
def SubfieldParahoricFactorizationStatement : Prop :=
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      (C D : BlockShape (m + 1)),
      (∀ x, 0 < x → x ≤ C.length → ∃ y, 0 < y ∧ y ≤ D.length ∧ C.startN x = D.startN y) →
      ∀ i : ℤ, ∃ j : ℤ,
        (compositionChain hϖ C).lattice i = (compositionChain hϖ D).lattice j) ∧
  (∀ (m : ℕ) (D : BlockShape (m + 1)) (f : ℕ), (∀ j, D.size j = f) →
      ∀ k : ℕ, k ≤ D.length → IsShiftPeriodic D (k * f) k) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
      (D : BlockShape (m + 1)) (f' : ℕ), (∀ j, D.size j = f') →
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈ (compositionChain hϖ D).stabilizer) →
      ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F E * s = m + 1),
      (∀ i, f' ∣ α.size i) →
      ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        (compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).stabilizer) ∧
  (∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (E : Type uE) [Field E] [Algebra F E] [FiniteDimensional F E]
      (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ)
      [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
      (D : BlockShape (m + 1)), (∀ j, D.size j = subfieldResidueDegree F E) →
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈ (compositionChain hϖ D).stabilizer) →
      ∀ (s : ℕ) (α : BlockShape s) (hN : subfieldRamificationIndex F E * s = m + 1)
        (g : GL (Fin (m + 1)) F),
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        ((compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).mapUnit
          (Matrix.GeneralLinearGroup.toLin g)).stabilizer) →
      (∀ i, subfieldResidueDegree F E ∣ α.size i) ∧
        ∃ (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F)) (u : GL (Fin (m + 1)) F),
          u ∈ J0 F (blkOf (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)) ∧
          Matrix.GeneralLinearGroup.toLin g =
            LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F) *
              Matrix.GeneralLinearGroup.toLin u)

theorem subfieldParahoricFactorization : SubfieldParahoricFactorizationStatement.{uF, uE} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ _ ϖ hϖ m C D h i
    exact exists_compositionChain_lattice_eq hϖ C D h i
  · intro m D f hD k hk
    exact isShiftPeriodic_of_size_eq D hD hk
  · intro F _ _ _ _ E _ _ _ ϖ hϖ m _ _ D f' hD hDE s α hN hα a
    exact subfieldUnits_mem_stabilizer_repeatShape hϖ D hD hDE α hN hα a
  · intro F _ _ _ _ E _ _ _ ϖ hϖ m _ _ D hD hDE s α hN g hg
    exact dvd_and_exists_linearEquiv_mul_mem_J0 hϖ D hD hDE α hN g hg

end Langlands.BaseChange
