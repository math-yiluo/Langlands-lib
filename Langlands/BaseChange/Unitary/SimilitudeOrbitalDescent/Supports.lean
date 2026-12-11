import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Radical
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting

/-! # Support subspaces of the matrix algebra of a similitude model

The matrix algebra `R = ∏_w M_n(B_w)` of a similitude model over a field `F` is an
`F`-vector space through the scalar matrices. For a standard Levi shape, this module
introduces the `F`-subspaces of matrices supported on prescribed pairs of blocks
(diagonal blocks, blocks at a given distance above the diagonal, blocks below the
diagonal), shows that conjugation by a block-diagonal unit preserves them, and that the
adjoint involution preserves the layers at a fixed block distance and commutes with
conjugation by similitudes. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n)

/-- The `F`-module structure of the matrix algebra acts entrywise through the scalars. -/
theorem smul_entry (s : F) (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    (s • A) w i j = C.scalar s w * A w i j := by
  have hs : C.scalarMatrix s w = Matrix.diagonal (fun _ : Fin n => C.scalar s w) := by
    ext i j
    rw [C.scalarMatrix_apply, Matrix.diagonal_apply]
  change (C.scalarMatrix s w * A w) i j = _
  rw [hs, Matrix.diagonal_mul]

/-- The matrices whose entries vanish outside the positions satisfying `S`. -/
def supportSubmodule (S : C.unitary.W → Fin n → Fin n → Prop) : Submodule F C.unitary.R where
  carrier := {X | ∀ w i j, ¬ S w i j → X w i j = 0}
  add_mem' {X Y} hX hY w i j h := by
    change X w i j + Y w i j = 0
    rw [hX w i j h, hY w i j h, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' s X hX w i j h := by
    rw [C.smul_entry, hX w i j h, mul_zero]

theorem mem_supportSubmodule {S : C.unitary.W → Fin n → Fin n → Prop} {X : C.unitary.R} :
    X ∈ C.supportSubmodule S ↔ ∀ w i j, ¬ S w i j → X w i j = 0 := Iff.rfl

theorem supportSubmodule_mono {S S' : C.unitary.W → Fin n → Fin n → Prop}
    (h : ∀ w i j, S w i j → S' w i j) : C.supportSubmodule S ≤ C.supportSubmodule S' :=
  fun _ hX w i j hn => hX w i j fun hs => hn (h w i j hs)

theorem supportSubmodule_congr {S S' : C.unitary.W → Fin n → Fin n → Prop}
    (h : ∀ w i j, S w i j ↔ S' w i j) : C.supportSubmodule S = C.supportSubmodule S' :=
  le_antisymm (C.supportSubmodule_mono fun w i j => (h w i j).mp)
    (C.supportSubmodule_mono fun w i j => (h w i j).mpr)

/-- The support subspace of a union of positions is the sum of the support subspaces. -/
theorem supportSubmodule_sup (S S' : C.unitary.W → Fin n → Fin n → Prop) :
    C.supportSubmodule S ⊔ C.supportSubmodule S' =
      C.supportSubmodule fun w i j => S w i j ∨ S' w i j := by
  classical
  apply le_antisymm
  · exact sup_le (C.supportSubmodule_mono fun _ _ _ h => Or.inl h)
      (C.supportSubmodule_mono fun _ _ _ h => Or.inr h)
  · intro X hX
    let X₁ : C.unitary.R := fun w i j => if S w i j then X w i j else 0
    let X₂ : C.unitary.R := fun w i j => if S w i j then 0 else X w i j
    have h₁ : X₁ ∈ C.supportSubmodule S := fun w i j h => ite_eq_right h
    have h₂ : X₂ ∈ C.supportSubmodule S' := by
      intro w i j h
      change (if S w i j then 0 else X w i j) = 0
      by_cases hs : S w i j
      · exact ite_eq_left hs
      · rw [ite_eq_right hs]
        exact hX w i j fun h' => h'.elim hs h
    have hsum : X = X₁ + X₂ := by
      funext w i j
      change X w i j = (if S w i j then X w i j else 0) + (if S w i j then 0 else X w i j)
      by_cases hs : S w i j
      · rw [ite_eq_left hs, ite_eq_left hs, add_zero]
      · rw [ite_eq_right hs, ite_eq_right hs, zero_add]
    rw [hsum]
    exact Submodule.add_mem_sup h₁ h₂

theorem disjoint_supportSubmodule {S S' : C.unitary.W → Fin n → Fin n → Prop}
    (h : ∀ w i j, S w i j → S' w i j → False) :
    Disjoint (C.supportSubmodule S) (C.supportSubmodule S') := by
  rw [Submodule.disjoint_def]
  intro X hX hX'
  funext w i j
  by_cases hs : S w i j
  · exact hX' w i j fun h' => h w i j hs h'
  · exact hX w i j hs

theorem supportSubmodule_true : C.supportSubmodule (fun _ _ _ => True) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ h => (h trivial).elim

theorem supportSubmodule_false : C.supportSubmodule (fun _ _ _ => False) = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  funext w i j
  exact hX w i j id

variable (P : StandardLeviShape C.unitary)

/-- Matrices supported on the pairs of blocks satisfying `T`. -/
def blockSupport (T : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop) :
    Submodule F C.unitary.R :=
  C.supportSubmodule fun w i j => T w (P.blockOf w i) (P.blockOf w j)

theorem mem_blockSupport {T : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop}
    {X : C.unitary.R} :
    X ∈ C.blockSupport P T ↔ ∀ w i j, ¬ T w (P.blockOf w i) (P.blockOf w j) → X w i j = 0 :=
  Iff.rfl

/-- Block-diagonal matrices. -/
abbrev diagBlocks : Submodule F C.unitary.R := C.blockSupport P fun _ a b => a = b

/-- Matrices supported on the blocks at distance at least `k + 1` above the diagonal. -/
abbrev upperBlocks (k : ℕ) : Submodule F C.unitary.R :=
  C.blockSupport P fun _ a b => (a : ℕ) + k + 1 ≤ b

/-- Matrices supported strictly below the diagonal blocks. -/
abbrev lowerBlocks : Submodule F C.unitary.R := C.blockSupport P fun _ a b => b < a

/-- Matrices supported on the blocks at distance exactly `k + 1` above the diagonal. -/
abbrev layerBlocks (k : ℕ) : Submodule F C.unitary.R :=
  C.blockSupport P fun _ a b => (b : ℕ) = a + k + 1

/-- Multiplying on both sides by block-diagonal matrices preserves every block support. -/
theorem mul_mem_blockSupport
    {T : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop}
    {a X b : C.unitary.R} (ha : a ∈ C.diagBlocks P) (hX : X ∈ C.blockSupport P T)
    (hb : b ∈ C.diagBlocks P) : a * X * b ∈ C.blockSupport P T := by
  intro w i j hn
  change ¬ T w (P.blockOf w i) (P.blockOf w j) at hn
  change ((a w * X w) * b w) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : P.blockOf w i = P.blockOf w k
  · by_cases hlj : P.blockOf w l = P.blockOf w j
    · have hkl : ¬ T w (P.blockOf w k) (P.blockOf w l) := by
        rw [← hik, hlj]
        exact hn
      rw [hX w k l hkl, mul_zero, zero_mul]
    · rw [hb w l j hlj, mul_zero]
  · rw [ha w i k hik, zero_mul, zero_mul]

/-- Conjugation `Y ↦ g Y g⁻¹` as an `F`-linear map. -/
def conjLinear (g : C.H) : C.unitary.R →ₗ[F] C.unitary.R :=
  LinearMap.mulLeftRight F (g.val, (g⁻¹).val)

theorem conjLinear_apply (g : C.H) (Y : C.unitary.R) :
    C.conjLinear g Y = g.val * Y * (g⁻¹).val := rfl

theorem conjLinear_mul (g h : C.H) :
    C.conjLinear (g * h) = C.conjLinear g ∘ₗ C.conjLinear h := by
  ext Y
  simp only [conjLinear_apply, LinearMap.coe_comp, Function.comp_apply, mul_inv_rev,
    Units.val_mul, mul_assoc]

theorem conjLinear_one : C.conjLinear 1 = LinearMap.id := by
  ext Y
  simp only [conjLinear_apply, inv_one, Units.val_one, one_mul, mul_one, LinearMap.id_coe, id_eq]

theorem conjLinear_mem_blockSupport
    {T : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop}
    {g : C.H} (hg : g.val ∈ C.diagBlocks P) (hg' : (g⁻¹).val ∈ C.diagBlocks P)
    {X : C.unitary.R} (hX : X ∈ C.blockSupport P T) : C.conjLinear g X ∈ C.blockSupport P T :=
  C.mul_mem_blockSupport P hg hX hg'

/-- The matrix of a standard Levi element is block diagonal. -/
theorem matrixUnit_mem_diagBlocks {x : C.G} (hx : x ∈ C.standardLevi P) :
    (C.matrixUnit x).val ∈ C.diagBlocks P :=
  fun w i j h => C.offBlock_of_mem_standardLevi P hx w i j h

theorem matrixUnit_inv_mem_diagBlocks {x : C.G} (hx : x ∈ C.standardLevi P) :
    ((C.matrixUnit x)⁻¹).val ∈ C.diagBlocks P := by
  rw [← map_inv]
  exact C.matrixUnit_mem_diagBlocks P (inv_mem hx)

theorem offBlockProjection_apply (X : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.offBlockProjection P X w i j = if P.blockOf w i = P.blockOf w j then 0 else X w i j :=
  rfl

/-- The adjoint involution preserves the layer at each block distance. -/
theorem adjoint_mem_layerBlocks {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.layerBlocks P k) :
    C.adjoint X ∈ C.layerBlocks P k := by
  intro w i j hn
  change ¬ ((P.blockOf w j : ℕ) = P.blockOf w i + k + 1) at hn
  rw [C.adjoint_entry]
  have h : ¬ ((P.blockOf (C.unitary.bar w) i.rev : ℕ) =
      P.blockOf (C.unitary.bar w) j.rev + k + 1) := by
    unfold StandardLeviShape.blockOf
    rw [(P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) i,
      (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) j]
    have hi := ((P.blocks w).coordinateBlock i).isLt
    have hj := ((P.blocks w).coordinateBlock j).isLt
    unfold StandardLeviShape.blockOf at hn
    omega
  rw [hX (C.unitary.bar w) j.rev i.rev h, map_zero]

/-- The skew-adjoint matrices. -/
def skewSubmodule : Submodule F C.unitary.R :=
  LinearMap.ker (C.adjoint.linear + LinearMap.id)

theorem mem_skewSubmodule {X : C.unitary.R} : X ∈ C.skewSubmodule ↔ C.adjoint X = -X := by
  change C.adjoint.linear X + X = 0 ↔ _
  exact add_eq_zero_iff_eq_neg

/-- The skew-adjoint matrices supported on the blocks at distance exactly `k + 1` above the
diagonal. -/
abbrev skewLayer (k : ℕ) : Submodule F C.unitary.R := C.layerBlocks P k ⊓ C.skewSubmodule

/-- The adjoint of a conjugate by a similitude is the conjugate of the adjoint. -/
theorem adjoint_conjLinear (x : C.G) (Y : C.unitary.R) :
    C.adjoint (C.conjLinear (C.matrixUnit x) Y) = C.conjLinear (C.matrixUnit x) (C.adjoint Y) := by
  let g : C.unitary.R := (C.matrixUnit x).val
  let h : C.unitary.R := ((C.matrixUnit x)⁻¹).val
  let μ : F := (C.multiplier x : F)
  let s : C.unitary.R := C.scalarMatrix μ
  let s' : C.unitary.R := C.scalarMatrix μ⁻¹
  have hgh : g * h = 1 := (C.matrixUnit x).mul_inv
  have hhg : h * g = 1 := (C.matrixUnit x).inv_mul
  have hss : s' * s = 1 := by
    change C.scalarMatrix μ⁻¹ * C.scalarMatrix μ = 1
    rw [← map_mul, inv_mul_cancel₀ (C.multiplier x).ne_zero, map_one]
  have hgs : g * C.adjoint g = s := C.matrixUnit_mul_adjoint x
  have hcs (Z : C.unitary.R) : s * Z = Z * s := Algebra.commutes μ Z
  have hcs' (Z : C.unitary.R) : s' * Z = Z * s' := Algebra.commutes μ⁻¹ Z
  have hgadj : C.adjoint g = h * s := by
    calc C.adjoint g = (h * g) * C.adjoint g := by rw [hhg, one_mul]
      _ = h * s := by rw [mul_assoc, hgs]
  have hhadj : C.adjoint h = s' * g := by
    have h1 : C.adjoint h * C.adjoint g = 1 := by
      rw [← C.adjoint.apply_mul, hgh, C.adjoint.apply_one]
    calc C.adjoint h = C.adjoint h * (C.adjoint g * (s' * g)) := by
          rw [hgadj, mul_assoc h, ← mul_assoc s, hcs s', hss, one_mul, hhg, mul_one]
      _ = s' * g := by rw [← mul_assoc, h1, one_mul]
  rw [C.conjLinear_apply, C.conjLinear_apply]
  change C.adjoint (g * Y * h) = g * C.adjoint Y * h
  rw [C.adjoint.apply_mul, C.adjoint.apply_mul, hgadj, hhadj]
  calc s' * g * (C.adjoint Y * (h * s)) = s' * ((g * C.adjoint Y * h) * s) := by
        simp only [mul_assoc]
    _ = g * C.adjoint Y * h := by
        rw [← hcs, ← mul_assoc, hss, one_mul]

section Lattice

variable {T T' : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop}

theorem blockSupport_sup :
    C.blockSupport P T ⊔ C.blockSupport P T' =
      C.blockSupport P fun w a b => T w a b ∨ T' w a b :=
  C.supportSubmodule_sup _ _

theorem blockSupport_congr (h : ∀ w a b, T w a b ↔ T' w a b) :
    C.blockSupport P T = C.blockSupport P T' :=
  C.supportSubmodule_congr fun w _ _ => h w _ _

theorem disjoint_blockSupport (h : ∀ w a b, T w a b → T' w a b → False) :
    Disjoint (C.blockSupport P T) (C.blockSupport P T') :=
  C.disjoint_supportSubmodule fun w _ _ => h w _ _

theorem blockSupport_eq_top (h : ∀ w a b, T w a b) : C.blockSupport P T = ⊤ := by
  rw [← C.supportSubmodule_true]
  exact C.supportSubmodule_congr fun w i j => iff_true_intro (h w _ _)

theorem blockSupport_eq_bot (h : ∀ w a b, ¬ T w a b) : C.blockSupport P T = ⊥ := by
  rw [← C.supportSubmodule_false]
  exact C.supportSubmodule_congr fun w i j => iff_false_intro (h w _ _)

end Lattice

theorem length_blocks_le (w : C.unitary.W) : (P.blocks w).length ≤ n := by
  have h := (P.blocks w).sum_eq
  calc (P.blocks w).length = ∑ _i : Fin (P.blocks w).length, 1 := by simp
    _ ≤ ∑ i, (P.blocks w).size i := Finset.sum_le_sum fun i _ => (P.blocks w).positive i
    _ = n := h

/-- The block-diagonal, strictly upper and strictly lower parts span the whole algebra. -/
theorem diagBlocks_sup_offBlocks :
    C.diagBlocks P ⊔ (C.upperBlocks P 0 ⊔ C.lowerBlocks P) = ⊤ := by
  rw [C.blockSupport_sup, C.blockSupport_sup]
  refine C.blockSupport_eq_top P fun w a b => ?_
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inr (Or.inl (by rw [Fin.lt_def] at h; omega))
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem disjoint_diagBlocks_offBlocks :
    Disjoint (C.diagBlocks P) (C.upperBlocks P 0 ⊔ C.lowerBlocks P) := by
  rw [C.blockSupport_sup]
  refine C.disjoint_blockSupport P fun w a b hab h => ?_
  subst hab
  rcases h with h | h
  · omega
  · exact lt_irrefl a h

theorem disjoint_upperBlocks_lowerBlocks :
    Disjoint (C.upperBlocks P 0) (C.lowerBlocks P) := by
  refine C.disjoint_blockSupport P fun w a b h h' => ?_
  rw [Fin.lt_def] at h'
  omega

/-- The blocks at distance at least `k + 1` split into the layer at distance `k + 1` and the
blocks at distance at least `k + 2`. -/
theorem upperBlocks_eq_layer_sup (k : ℕ) :
    C.upperBlocks P k = C.layerBlocks P k ⊔ C.upperBlocks P (k + 1) := by
  rw [C.blockSupport_sup]
  exact C.blockSupport_congr P fun w a b => by omega

theorem disjoint_layerBlocks_upperBlocks (k : ℕ) :
    Disjoint (C.layerBlocks P k) (C.upperBlocks P (k + 1)) :=
  C.disjoint_blockSupport P fun w a b h h' => by omega

theorem upperBlocks_eq_bot : C.upperBlocks P n = ⊥ := by
  refine C.blockSupport_eq_bot P fun w a b h => ?_
  have hb := b.isLt
  have hl := C.length_blocks_le P w
  omega

theorem layerBlocks_le_upperBlocks (k : ℕ) : C.layerBlocks P k ≤ C.upperBlocks P 0 :=
  C.supportSubmodule_mono fun w i j h => by
    change (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 at h
    omega

theorem offBlockProjection_of_mem_diagBlocks {X : C.unitary.R} (hX : X ∈ C.diagBlocks P) :
    C.offBlockProjection P X = 0 := by
  funext w i j
  rw [C.offBlockProjection_apply]
  by_cases h : P.blockOf w i = P.blockOf w j
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    exact hX w i j h

theorem offBlockProjection_of_mem_offBlocks
    {X : C.unitary.R} (hX : X ∈ C.blockSupport P fun _ a b => a ≠ b) :
    C.offBlockProjection P X = X := by
  funext w i j
  rw [C.offBlockProjection_apply]
  by_cases h : P.blockOf w i = P.blockOf w j
  · rw [ite_eq_left h]
    exact (hX w i j (not_not_intro h)).symm
  · exact ite_eq_right h

theorem upperBlocks_le_offBlocks : C.upperBlocks P 0 ≤ C.blockSupport P fun _ a b => a ≠ b :=
  C.supportSubmodule_mono fun w i j h he => by
    change (P.blockOf w i : ℕ) + 0 + 1 ≤ P.blockOf w j at h
    rw [he] at h
    omega

theorem lowerBlocks_le_offBlocks : C.lowerBlocks P ≤ C.blockSupport P fun _ a b => a ≠ b :=
  C.supportSubmodule_mono fun w i j h he => by
    change P.blockOf w j < P.blockOf w i at h
    rw [he] at h
    exact lt_irrefl _ h

end SimilitudeModel

end Langlands.BaseChange.Unitary
