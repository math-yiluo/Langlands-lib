import Langlands.LocalField.ResidueNormalization
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.Index

/-!
# Depth lattices of matrices and their congruence groups

Let `F` be a nonarchimedean local field with normalized order `ord`, `N` a natural number and
`y : Fin N → ℝ` real weights. For a real depth `r` the depth lattice `L_r` consists of the
matrices `X` with `ord X_{kl} ≥ ⌈r - (y_k - y_l)⌉` for all `k, l`. For `r > 0` the matrices
`g ∈ GL_N(F)` with `g - 1 ∈ L_r` form a group `M_r`, and for `0 < r ≤ s` the map `g ↦ g - 1`
identifies the cosets `M_r / M_s` with `L_r / L_s`, which has `∏_{k,l} q^(⌈s - c_{kl}⌉ - ⌈r - c_{kl}⌉)`
elements, `c_{kl} = y_k - y_l` and `q` the order of the residue field.
-/

noncomputable section

universe u

open Langlands.FML
open scoped ValuativeRel Matrix

namespace Langlands.Geometry.Building.GeneralLinearPositiveDepth

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- The exponent `⌈r - (y_k - y_l)⌉` of the depth lattice at the entry `(k, l)`. -/
def depthExponent (y : Fin N → ℝ) (r : ℝ) (k l : Fin N) : ℤ :=
  ⌈r - (y k - y l)⌉

variable (F) in
/-- The depth lattice `L_r`: matrices whose `(k, l)` entry has order at least
`⌈r - (y_k - y_l)⌉`. -/
def depthLattice (y : Fin N → ℝ) (r : ℝ) : AddSubgroup (Matrix (Fin N) (Fin N) F) where
  carrier := {X | ∀ k l, ((depthExponent y r k l : ℤ) : WithTop ℤ) ≤ ord F (X k l)}
  add_mem' {X Y} hX hY k l := (ord F).map_le_add (hX k l) (hY k l)
  zero_mem' k l := by simp
  neg_mem' {X} hX k l := by simpa [AddValuation.map_neg] using hX k l

theorem mem_depthLattice {y : Fin N → ℝ} {r : ℝ} {X : Matrix (Fin N) (Fin N) F} :
    X ∈ depthLattice F y r ↔
      ∀ k l, ((depthExponent y r k l : ℤ) : WithTop ℤ) ≤ ord F (X k l) :=
  Iff.rfl

theorem depthExponent_mono (y : Fin N → ℝ) {r s : ℝ} (h : r ≤ s) (k l : Fin N) :
    depthExponent y r k l ≤ depthExponent y s k l :=
  Int.ceil_mono (by linarith)

/-- `L_s ⊆ L_r` for `r ≤ s`. -/
theorem depthLattice_antitone (y : Fin N → ℝ) {r s : ℝ} (h : r ≤ s) :
    depthLattice F y s ≤ depthLattice F y r :=
  fun _ hX k l => le_trans (by exact_mod_cast depthExponent_mono y h k l) (hX k l)

/-- `L_r L_s ⊆ L_{r+s}`. -/
theorem mul_mem_depthLattice {y : Fin N → ℝ} {r s : ℝ} {X Y : Matrix (Fin N) (Fin N) F}
    (hX : X ∈ depthLattice F y r) (hY : Y ∈ depthLattice F y s) :
    X * Y ∈ depthLattice F y (r + s) := by
  intro k l
  rw [Matrix.mul_apply]
  refine (ord F).map_le_sum fun m _ => ?_
  rw [AddValuation.map_mul]
  have h : depthExponent y (r + s) k l ≤ depthExponent y r k m + depthExponent y s m l := by
    unfold depthExponent
    calc ⌈r + s - (y k - y l)⌉ = ⌈(r - (y k - y m)) + (s - (y m - y l))⌉ := by ring_nf
      _ ≤ _ := Int.ceil_add_le _ _
  calc ((depthExponent y (r + s) k l : ℤ) : WithTop ℤ)
      ≤ ((depthExponent y r k m + depthExponent y s m l : ℤ) : WithTop ℤ) := by
        exact_mod_cast h
    _ = ((depthExponent y r k m : ℤ) : WithTop ℤ) + ((depthExponent y s m l : ℤ) : WithTop ℤ) := by
        push_cast; rfl
    _ ≤ _ := add_le_add (hX k m) (hY m l)

/-- `1 ∈ L_0`. -/
theorem one_mem_depthLattice_zero (y : Fin N → ℝ) :
    (1 : Matrix (Fin N) (Fin N) F) ∈ depthLattice F y 0 := by
  intro k l
  by_cases hkl : k = l
  · subst hkl
    simp [depthExponent]
  · simp [Matrix.one_apply_ne hkl]

/-- The key estimate: if `X ∈ L_r` with `r > 0` and `u + X u = w`, then every lower bound
`ord w_k ≥ ⌈t - y_k⌉` passes from `w` to `u`. -/
theorem le_ord_of_add_mulVec_eq {y : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    {X : Matrix (Fin N) (Fin N) F} (hX : X ∈ depthLattice F y r) {u w : Fin N → F}
    (huw : u + X *ᵥ u = w) (t : ℝ)
    (hw : ∀ k, ((⌈t - y k⌉ : ℤ) : WithTop ℤ) ≤ ord F (w k)) (k : Fin N) :
    ((⌈t - y k⌉ : ℤ) : WithTop ℤ) ≤ ord F (u k) := by
  classical
  by_contra hk
  push Not at hk
  set n : Fin N → ℤ := fun k => (ord F (u k)).untopD 0 with hn_def
  have hn : ∀ k, u k ≠ 0 → ord F (u k) = (n k : WithTop ℤ) := by
    intro k hk0
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((ord F).ne_top_iff.2 hk0)
    simp [n, ← hm]
  have huk : u k ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hk
    exact not_top_lt hk
  set S := Finset.univ.filter (fun k => u k ≠ 0) with hS
  obtain ⟨k₀, hk₀S, hmin⟩ := S.exists_min_image (fun k => (n k : ℝ) + y k)
    ⟨k, by simp [S, huk]⟩
  have hk₀ : u k₀ ≠ 0 := (Finset.mem_filter.1 hk₀S).2
  have hkt : (n k : ℝ) + y k < t := by
    have h1 : n k < ⌈t - y k⌉ := by
      rw [hn k huk] at hk
      exact_mod_cast hk
    have := Int.lt_ceil.1 h1
    linarith
  have hk₀t : (n k₀ : ℝ) + y k₀ < t := lt_of_le_of_lt (hmin k (by simp [S, huk])) hkt
  have hterm : ∀ l, ((n k₀ + 1 : ℤ) : WithTop ℤ) ≤ ord F (X k₀ l * u l) := by
    intro l
    by_cases hl : u l = 0
    · simp [hl]
    · rw [AddValuation.map_mul, hn l hl]
      have hle : (n k₀ : ℝ) + y k₀ ≤ n l + y l := hmin l (by simp [S, hl])
      have hlt : n k₀ < depthExponent y r k₀ l + n l := by
        have hc := Int.le_ceil (r - (y k₀ - y l))
        have : (n k₀ : ℝ) < (depthExponent y r k₀ l : ℝ) + n l := by
          unfold depthExponent
          linarith
        exact_mod_cast this
      calc ((n k₀ + 1 : ℤ) : WithTop ℤ) ≤ ((depthExponent y r k₀ l + n l : ℤ) : WithTop ℤ) := by
            exact_mod_cast Int.add_one_le_iff.2 hlt
        _ = ((depthExponent y r k₀ l : ℤ) : WithTop ℤ) + ((n l : ℤ) : WithTop ℤ) := by
            push_cast; rfl
        _ ≤ ord F (X k₀ l) + ((n l : ℤ) : WithTop ℤ) := add_le_add_left (hX k₀ l) _
  have hsum : ((n k₀ + 1 : ℤ) : WithTop ℤ) ≤ ord F ((X *ᵥ u) k₀) := by
    simp only [Matrix.mulVec, dotProduct]
    exact (ord F).map_le_sum fun l _ => hterm l
  have hwk : ((n k₀ + 1 : ℤ) : WithTop ℤ) ≤ ord F (w k₀) := by
    refine le_trans ?_ (hw k₀)
    have : n k₀ < ⌈t - y k₀⌉ := Int.lt_ceil.2 (by linarith)
    exact_mod_cast Int.add_one_le_iff.2 this
  have hu : u k₀ = w k₀ - (X *ᵥ u) k₀ := by
    rw [← huw]
    simp
  have h2 := (ord F).map_le_sub hwk hsum
  rw [← hu, hn k₀ hk₀] at h2
  have : n k₀ + 1 ≤ n k₀ := by exact_mod_cast h2
  omega

/-- For `X ∈ L_r` with `r > 0`, the matrix `1 + X` is invertible. -/
theorem det_one_add_ne_zero {y : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    {X : Matrix (Fin N) (Fin N) F} (hX : X ∈ depthLattice F y r) : (1 + X).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv
  funext k
  have huw : v + X *ᵥ v = 0 := by
    rw [← hmul, Matrix.add_mulVec, Matrix.one_mulVec]
  by_contra hk
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((ord F).ne_top_iff.2 hk)
  have h1 := le_ord_of_add_mulVec_eq hr hX huw ((m : ℝ) + 1 + y k) (fun l => by simp) k
  rw [← hm] at h1
  have h2 : ⌈(m : ℝ) + 1 + y k - y k⌉ = m + 1 := by
    rw [show (m : ℝ) + 1 + y k - y k = ((m + 1 : ℤ) : ℝ) by push_cast; ring]
    exact Int.ceil_intCast _
  rw [h2] at h1
  have : m + 1 ≤ m := by exact_mod_cast h1
  omega

/-- If `g ∈ GL_N(F)` and `g - 1 ∈ L_r` with `r > 0`, then `g⁻¹ ∈ L_0`. -/
theorem inv_mem_depthLattice_zero {y : Fin N → ℝ} {r : ℝ} (hr : 0 < r) (g : GL (Fin N) F)
    (hg : (g : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r) :
    ((g⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) ∈ depthLattice F y 0 := by
  classical
  intro k l
  set u : Fin N → F := fun i => ((g⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) i l with hu
  have huw : u + ((g : Matrix (Fin N) (Fin N) F) - 1) *ᵥ u =
      fun i => (1 : Matrix (Fin N) (Fin N) F) i l := by
    funext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, add_sub_cancel]
    rw [show (1 : Matrix (Fin N) (Fin N) F) =
        (g : Matrix (Fin N) (Fin N) F) * ((g⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, u]
  have hw : ∀ i, ((⌈y l - y i⌉ : ℤ) : WithTop ℤ) ≤
      ord F ((fun i => (1 : Matrix (Fin N) (Fin N) F) i l) i) := by
    intro i
    by_cases hil : i = l
    · subst hil
      simp
    · simp [Matrix.one_apply_ne hil]
  have h := le_ord_of_add_mulVec_eq hr hg huw (y l) hw k
  have he : depthExponent y 0 k l = ⌈y l - y k⌉ := by
    unfold depthExponent
    congr 1
    ring
  rw [he]
  exact h

/-- For `r > 0`, the group `M_r` of the `g ∈ GL_N(F)` with `g - 1 ∈ L_r`. -/
def depthGroup (y : Fin N → ℝ) {r : ℝ} (hr : 0 < r) : Subgroup (GL (Fin N) F) where
  carrier := {g | (g : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r}
  one_mem' := by
    show ((1 : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r
    simp
  mul_mem' {g h} hg hh := by
    show ((g * h : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r
    have e : ((g * h : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 =
        ((g : Matrix (Fin N) (Fin N) F) - 1) * ((h : Matrix (Fin N) (Fin N) F) - 1) +
          ((g : Matrix (Fin N) (Fin N) F) - 1) + ((h : Matrix (Fin N) (Fin N) F) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    rw [e]
    refine add_mem (add_mem ?_ hg) hh
    exact depthLattice_antitone y (by linarith) (mul_mem_depthLattice hg hh)
  inv_mem' {g} hg := by
    show ((g⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r
    have e : ((g⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 =
        -(((g⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) *
          ((g : Matrix (Fin N) (Fin N) F) - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      abel
    rw [e]
    refine neg_mem ?_
    simpa using mul_mem_depthLattice (inv_mem_depthLattice_zero hr g hg) hg

theorem mem_depthGroup {y : Fin N → ℝ} {r : ℝ} (hr : 0 < r) {g : GL (Fin N) F} :
    g ∈ depthGroup y hr ↔ (g : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r :=
  Iff.rfl

/-- `M_s ⊆ M_r` for `0 < r ≤ s`. -/
theorem depthGroup_antitone (y : Fin N → ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≤ s) :
    depthGroup (F := F) y hs ≤ depthGroup y hr :=
  fun _ hg => depthLattice_antitone y h hg

/-- A point of `M_r` lies in `L_0`. -/
theorem mem_depthLattice_zero_of_mem_depthGroup {y : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    {g : GL (Fin N) F} (hg : g ∈ depthGroup y hr) :
    (g : Matrix (Fin N) (Fin N) F) ∈ depthLattice F y 0 := by
  have h := add_mem (one_mem_depthLattice_zero (F := F) y) (depthLattice_antitone y hr.le hg)
  simpa using h

/-- `g ↦ g - 1` is a bijection from `M_r` onto `L_r`. -/
def depthGroupEquiv (y : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    depthGroup (F := F) y hr ≃ depthLattice F y r where
  toFun g := ⟨(g.1 : Matrix (Fin N) (Fin N) F) - 1, g.2⟩
  invFun X := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + X.1) (det_one_add_ne_zero hr X.2), by
    show ((Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + X.1) _ : GL (Fin N) F) :
      Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y r
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  right_inv X := by
    apply Subtype.ext
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- **Cosets of `M_s` in `M_r`.** For `0 < r ≤ s`, `M_r / M_s` and `L_r / L_s` have the same
cardinality: `g` and `g'` lie in the same coset of `M_s` exactly when `g' - g ∈ L_s`. -/
theorem card_depthGroup_quotient (y : Fin N → ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    Nat.card (depthGroup (F := F) y hr ⧸
        (depthGroup (F := F) y (hr.trans_le hrs)).subgroupOf (depthGroup y hr)) =
      Nat.card (depthLattice F y r ⧸
        (depthLattice F y s).addSubgroupOf (depthLattice F y r)) := by
  refine Nat.card_congr (Quotient.congr (depthGroupEquiv y hr) fun a b => ?_)
  rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, Subgroup.mem_subgroupOf,
    AddSubgroup.mem_addSubgroupOf]
  have ha0 := mem_depthLattice_zero_of_mem_depthGroup hr a.2
  have hai := inv_mem_depthLattice_zero hr a.1 a.2
  change ((a.1⁻¹ * b.1 : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 ∈ depthLattice F y s ↔
    -((a.1 : Matrix (Fin N) (Fin N) F) - 1) + ((b.1 : Matrix (Fin N) (Fin N) F) - 1) ∈
      depthLattice F y s
  have e1 : -((a.1 : Matrix (Fin N) (Fin N) F) - 1) + ((b.1 : Matrix (Fin N) (Fin N) F) - 1) =
      (b.1 : Matrix (Fin N) (Fin N) F) - a.1 := by abel
  rw [e1]
  constructor
  · intro h
    have e2 : (b.1 : Matrix (Fin N) (Fin N) F) - a.1 = (a.1 : Matrix (Fin N) (Fin N) F) *
        (((a.1⁻¹ * b.1 : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1) := by
      rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel_left]
    rw [e2]
    simpa using mul_mem_depthLattice ha0 h
  · intro h
    have e2 : ((a.1⁻¹ * b.1 : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) - 1 =
        ((a.1⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) *
          ((b.1 : Matrix (Fin N) (Fin N) F) - a.1) := by
      rw [mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [e2]
    simpa using mul_mem_depthLattice hai h

/-! ### Counting -/

variable (F) in
/-- The additive group `{t ∈ F | ord t ≥ n}`. -/
def coordLattice (n : ℤ) : AddSubgroup F :=
  (lattice F n).toAddSubgroup

theorem mem_coordLattice {n : ℤ} {t : F} : t ∈ coordLattice F n ↔ (n : WithTop ℤ) ≤ ord F t :=
  Iff.rfl

theorem coordLattice_antitone {m n : ℤ} (h : m ≤ n) : coordLattice F n ≤ coordLattice F m :=
  fun _ ht => mem_coordLattice.2 (le_trans (by exact_mod_cast h) (mem_coordLattice.1 ht))

/-- `[{ord ≥ m} : {ord ≥ m + 1}] = q`. -/
theorem relIndex_coordLattice_succ (m : ℤ) :
    (coordLattice F (m + 1)).relIndex (coordLattice F m) = Nat.card 𝓀[F] := by
  obtain ⟨π, hπ0, hπ⟩ := ord_surjective_nonzero F (-m)
  have hint : ∀ x : coordLattice F m, π * (x : F) ∈ 𝒪[F] := by
    intro x
    refine (ord_nonneg_iff_mem_integer F _).1 ?_
    rw [AddValuation.map_mul, hπ]
    have hx : ((m : ℤ) : WithTop ℤ) ≤ ord F (x : F) := x.2
    calc (0 : WithTop ℤ) = ((-m : ℤ) : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]; simp
      _ ≤ ((-m : ℤ) : WithTop ℤ) + ord F (x : F) := add_le_add le_rfl hx
  let ψ : coordLattice F m →+ 𝒪[F] :=
    { toFun := fun x => ⟨π * (x : F), hint x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [mul_add] }
  let φ : coordLattice F m →+ 𝓀[F] := (IsLocalRing.residue 𝒪[F]).toAddMonoidHom.comp ψ
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective c
    have hz : π⁻¹ * (z : F) ∈ coordLattice F m := by
      rw [mem_coordLattice, AddValuation.map_mul, AddValuation.map_inv, hπ]
      have hz0 : (0 : WithTop ℤ) ≤ ord F (z : F) := (ord_nonneg_iff_mem_integer F _).2 z.2
      calc ((m : ℤ) : WithTop ℤ) = -((-m : ℤ) : WithTop ℤ) + 0 := by
            rw [add_zero, ← WithTop.LinearOrderedAddCommGroup.coe_neg]; simp
        _ ≤ -((-m : ℤ) : WithTop ℤ) + ord F (z : F) := add_le_add le_rfl hz0
    refine ⟨⟨_, hz⟩, ?_⟩
    change IsLocalRing.residue 𝒪[F] (ψ ⟨_, hz⟩) = _
    congr 1
    ext
    change π * (π⁻¹ * (z : F)) = z
    rw [← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
  have hker : φ.ker = (coordLattice F (m + 1)).addSubgroupOf (coordLattice F m) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_coordLattice]
    change IsLocalRing.residue 𝒪[F] (ψ x) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_ord_pos]
    change 0 < ord F (π * (x : F)) ↔ _
    rw [AddValuation.map_mul, hπ]
    cases hx : ord F (x : F) with
    | top => simp
    | coe n =>
      constructor
      · intro h1
        have : (0 : ℤ) < -m + n := by exact_mod_cast h1
        exact_mod_cast (show m + 1 ≤ n by omega)
      · intro h1
        have : m + 1 ≤ n := by exact_mod_cast h1
        exact_mod_cast (show (0 : ℤ) < -m + n by omega)
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
  simp

/-- `[{ord ≥ a} : {ord ≥ a + n}] = q ^ n`. -/
theorem relIndex_coordLattice_add (a : ℤ) (n : ℕ) :
    (coordLattice F (a + n)).relIndex (coordLattice F a) = Nat.card 𝓀[F] ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← AddSubgroup.relIndex_mul_relIndex (coordLattice F (a + ↑(n + 1)))
      (coordLattice F (a + n)) (coordLattice F a)
      (coordLattice_antitone (by push_cast; omega)) (coordLattice_antitone (by omega)), ih,
      show a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 by push_cast; ring, relIndex_coordLattice_succ,
      pow_succ, mul_comm]

/-- For `a ≤ b`, `{ord ≥ a} / {ord ≥ b}` has `q ^ (b - a)` elements. -/
theorem card_coordLattice_quotient {a b : ℤ} (hab : a ≤ b) :
    Nat.card (coordLattice F a ⧸ (coordLattice F b).addSubgroupOf (coordLattice F a)) =
      Nat.card 𝓀[F] ^ (b - a).toNat := by
  have h := relIndex_coordLattice_add (F := F) a (b - a).toNat
  rw [show a + ((b - a).toNat : ℤ) = b by omega] at h
  exact h

/-- **The order of `L_r / L_s`.** For `r ≤ s`, `L_r / L_s` has
`∏_{k,l} q^(⌈s - c_{kl}⌉ - ⌈r - c_{kl}⌉)` elements. -/
theorem card_depthLattice_quotient (y : Fin N → ℝ) {r s : ℝ} (hrs : r ≤ s) :
    Nat.card (depthLattice F y r ⧸ (depthLattice F y s).addSubgroupOf (depthLattice F y r)) =
      Nat.card 𝓀[F] ^ ∑ k, ∑ l, (depthExponent y s k l - depthExponent y r k l).toNat := by
  let Q : Fin N → Fin N → Type u := fun k l =>
    coordLattice F (depthExponent y r k l) ⧸
      (coordLattice F (depthExponent y s k l)).addSubgroupOf
        (coordLattice F (depthExponent y r k l))
  let π : depthLattice F y r →+ (∀ k l, Q k l) :=
    { toFun := fun X k l => QuotientAddGroup.mk (⟨X.1 k l, X.2 k l⟩ :
        coordLattice F (depthExponent y r k l))
      map_zero' := by
        funext k l
        exact (QuotientAddGroup.mk_zero _)
      map_add' := fun X Y => by
        funext k l
        exact QuotientAddGroup.mk_add _ (⟨X.1 k l, X.2 k l⟩ :
          coordLattice F (depthExponent y r k l)) ⟨Y.1 k l, Y.2 k l⟩ }
  have hsurj : Function.Surjective π := by
    intro c
    choose x hx using fun k l => QuotientAddGroup.mk_surjective (c k l)
    refine ⟨⟨fun k l => (x k l : F), fun k l => (x k l).2⟩, ?_⟩
    funext k l
    exact hx k l
  have hker : π.ker = (depthLattice F y s).addSubgroupOf (depthLattice F y r) := by
    ext X
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h k l
      have hkl := congrFun (congrFun h k) l
      exact (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hkl))
    · intro h
      funext k l
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (h k l))
  rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
    Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun l _ =>
    card_coordLattice_quotient (depthExponent_mono y hrs k l)

end Langlands.Geometry.Building.GeneralLinearPositiveDepth
