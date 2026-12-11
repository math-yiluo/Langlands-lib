import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RegularCommutant
import Langlands.BaseChange.RadicalConjugationPushforward

/-! # The block-distance filtration of the parabolic radical

The parabolic radical of a standard Levi shape is filtered by the subgroups of similitudes `g`
with `g - 1` supported at block distance more than `r`. The entries of `g - 1` at block
distance exactly `r + 1` form a skew-adjoint matrix, additive on the `r`-th subgroup, with
kernel the next subgroup, and equivariant for conjugation by the standard Levi. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ}
  (C : SimilitudeModel.{u, v} F n) (P : StandardLeviShape C.unitary)

/-! ### Products of block supports -/

/-- A product of block-supported matrices is supported on the composed block relation. -/
theorem mul_mem_blockSupport_of
    {T₁ T₂ T₃ : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop}
    (h : ∀ w a b c, T₁ w a b → T₂ w b c → T₃ w a c) {X Y : C.unitary.R}
    (hX : X ∈ C.blockSupport P T₁) (hY : Y ∈ C.blockSupport P T₂) :
    X * Y ∈ C.blockSupport P T₃ := by
  intro w i j hn
  change (X w * Y w) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h₁ : T₁ w (P.blockOf w i) (P.blockOf w l)
  · by_cases h₂ : T₂ w (P.blockOf w l) (P.blockOf w j)
    · exact (hn (h w _ _ _ h₁ h₂)).elim
    · rw [hY w l j h₂, mul_zero]
  · rw [hX w i l h₁, zero_mul]

theorem upperBlocks_mul_mem {a b : ℕ} {X Y : C.unitary.R} (hX : X ∈ C.upperBlocks P a)
    (hY : Y ∈ C.upperBlocks P b) : X * Y ∈ C.upperBlocks P (a + b + 1) :=
  C.mul_mem_blockSupport_of P
    (fun _ i j k (hij : (i : ℕ) + a + 1 ≤ j) (hjk : (j : ℕ) + b + 1 ≤ k) =>
      show (i : ℕ) + (a + b + 1) + 1 ≤ k by omega) hX hY

theorem upperBlocks_anti {k l : ℕ} (h : k ≤ l) : C.upperBlocks P l ≤ C.upperBlocks P k :=
  C.supportSubmodule_mono fun w i j (hs : (P.blockOf w i : ℕ) + l + 1 ≤ P.blockOf w j) =>
    show (P.blockOf w i : ℕ) + k + 1 ≤ P.blockOf w j by omega

/-- The adjoint involution preserves the blocks at distance more than `k`. -/
theorem adjoint_mem_upperBlocks {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P k) :
    C.adjoint X ∈ C.upperBlocks P k := by
  intro w i j hn
  have hn' : ¬ ((P.blockOf w i : ℕ) + k + 1 ≤ P.blockOf w j) := hn
  rw [C.adjoint_entry]
  have h : ¬ ((P.blockOf (C.unitary.bar w) j.rev : ℕ) + k + 1 ≤
      P.blockOf (C.unitary.bar w) i.rev) := by
    unfold StandardLeviShape.blockOf at hn' ⊢
    rw [(P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) i,
      (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) j]
    have hi := ((P.blocks w).coordinateBlock i).isLt
    have hj := ((P.blocks w).coordinateBlock j).isLt
    omega
  rw [hX (C.unitary.bar w) j.rev i.rev h, map_zero]

/-! ### The layer projection -/

/-- The entries of a matrix at block distance exactly `k + 1` above the diagonal. -/
def layerPart (k : ℕ) : C.unitary.R →ₗ[F] C.unitary.R where
  toFun X w i j := if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0
  map_add' X Y := by
    funext w i j
    change (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j + Y w i j else 0) =
      (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0) +
        (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then Y w i j else 0)
    by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  map_smul' s X := by
    funext w i j
    rw [RingHom.id_apply]
    refine (?_ : _ = C.scalar s w * _).trans (C.smul_entry s _ w i j).symm
    change (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then (s • X) w i j else 0) =
      C.scalar s w * (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0)
    rw [C.smul_entry]
    by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem layerPart_apply (k : ℕ) (X : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.layerPart P k X w i j =
      if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0 := rfl

theorem layerPart_mem (k : ℕ) (X : C.unitary.R) : C.layerPart P k X ∈ C.layerBlocks P k :=
  fun _ _ _ hn => ite_eq_right hn

theorem layerPart_of_mem {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.layerBlocks P k) :
    C.layerPart P k X = X := by
  funext w i j
  rw [layerPart_apply]
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · exact ite_eq_left h
  · rw [ite_eq_right h, hX w i j h]

theorem layerPart_eq_zero {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.upperBlocks P (k + 1)) :
    C.layerPart P k X = 0 := by
  funext w i j
  rw [layerPart_apply]
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · rw [ite_eq_left h]
    exact hX w i j (show ¬ ((P.blockOf w i : ℕ) + (k + 1) + 1 ≤ P.blockOf w j) by omega)
  · exact ite_eq_right h

theorem layerCond_bar_rev_iff (k : ℕ) (w : C.unitary.W) (i j : Fin n) :
    ((P.blockOf (C.unitary.bar w) i.rev : ℕ) = P.blockOf (C.unitary.bar w) j.rev + k + 1) ↔
      ((P.blockOf w j : ℕ) = P.blockOf w i + k + 1) := by
  unfold StandardLeviShape.blockOf
  rw [(P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) i,
    (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) j]
  have hi := ((P.blocks w).coordinateBlock i).isLt
  have hj := ((P.blocks w).coordinateBlock j).isLt
  omega

/-- The layer projection commutes with the adjoint involution. -/
theorem layerPart_adjoint (k : ℕ) (X : C.unitary.R) :
    C.layerPart P k (C.adjoint X) = C.adjoint (C.layerPart P k X) := by
  funext w i j
  rw [layerPart_apply, C.adjoint_entry, C.adjoint_entry, layerPart_apply]
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · rw [ite_eq_left h, ite_eq_left ((C.layerCond_bar_rev_iff P k w i j).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt (C.layerCond_bar_rev_iff P k w i j).mp h), map_zero]

/-- The layer projection commutes with conjugation by a block-diagonal unit. -/
theorem layerPart_conjLinear {g : C.H} (hg : g.val ∈ C.diagBlocks P)
    (hg' : (g⁻¹).val ∈ C.diagBlocks P) (k : ℕ) (X : C.unitary.R) :
    C.layerPart P k (C.conjLinear g X) = C.conjLinear g (C.layerPart P k X) := by
  have hX : X - C.layerPart P k X ∈ C.blockSupport P fun _ a b => ¬ ((b : ℕ) = a + k + 1) := by
    intro w i j hn
    have h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 := not_not.mp hn
    change X w i j - C.layerPart P k X w i j = 0
    rw [layerPart_apply, ite_eq_left h, sub_self]
  have h1 : C.layerPart P k (C.conjLinear g (C.layerPart P k X)) =
      C.conjLinear g (C.layerPart P k X) :=
    C.layerPart_of_mem P (C.conjLinear_mem_blockSupport P hg hg' (C.layerPart_mem P k X))
  have h2 : C.layerPart P k (C.conjLinear g (X - C.layerPart P k X)) = 0 := by
    have hm := C.conjLinear_mem_blockSupport P hg hg' hX
    funext w i j
    rw [layerPart_apply]
    by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
    · rw [ite_eq_left h]
      exact hm w i j (not_not.mpr h)
    · exact ite_eq_right h
  calc C.layerPart P k (C.conjLinear g X)
      = C.layerPart P k (C.conjLinear g (C.layerPart P k X)) +
          C.layerPart P k (C.conjLinear g (X - C.layerPart P k X)) := by
        rw [← map_add, ← map_add, add_sub_cancel]
    _ = C.conjLinear g (C.layerPart P k X) := by rw [h1, h2, add_zero]

/-! ### The filtration subgroups -/

/-- The similitudes `g` with `g - 1` supported at block distance more than `r`. -/
def radicalFiltration (r : ℕ) : Subgroup C.G :=
  (Subgroup.pi Set.univ fun w =>
      RadicalDistance.distanceSubgroup (E := C.unitary.B w) (P.blocks w) r).comap
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

theorem mem_radicalFiltration_iff (r : ℕ) (g : C.G) :
    g ∈ C.radicalFiltration P r ↔ (C.matrixUnit g).val - 1 ∈ C.upperBlocks P r := by
  change (∀ w ∈ Set.univ, MulEquiv.piUnits (C.matrixUnit g) w ∈
    RadicalDistance.distanceSubgroup (P.blocks w) r) ↔ _
  constructor
  · intro h w i j hn
    have hn' : ¬ (((P.blocks w).coordinateBlock i : ℕ) + r + 1 ≤
        (P.blocks w).coordinateBlock j) := hn
    exact (h w (Set.mem_univ w)).2 i j (by omega)
  · intro h w _
    have hd : RadicalDistance.DistanceSupported (P.blocks w) r
        (((MulEquiv.piUnits (C.matrixUnit g) w : GeneralLinear n (C.unitary.B w)) :
          Matrix (Fin n) (Fin n) (C.unitary.B w)) - 1) := fun a b hab =>
      h w a b (show ¬ (((P.blocks w).coordinateBlock a : ℕ) + r + 1 ≤
        (P.blocks w).coordinateBlock b) by omega)
    refine ⟨?_, hd⟩
    rw [RadicalDistance.mem_unipotentSubgroup_iff_distanceSupported]
    exact fun a b hab => hd a b (by omega)

theorem radicalFiltration_zero : C.radicalFiltration P 0 = C.parabolicRadical P := by
  unfold radicalFiltration
  simp only [RadicalDistance.distanceSubgroup_zero]
  rfl

theorem radicalFiltration_anti {k l : ℕ} (h : k ≤ l) :
    C.radicalFiltration P l ≤ C.radicalFiltration P k := fun g hg => by
  rw [C.mem_radicalFiltration_iff] at hg ⊢
  exact C.upperBlocks_anti P h hg

theorem radicalFiltration_le_parabolicRadical (r : ℕ) :
    C.radicalFiltration P r ≤ C.parabolicRadical P := by
  rw [← C.radicalFiltration_zero P]
  exact C.radicalFiltration_anti P (Nat.zero_le r)

theorem conj_mem_radicalFiltration {x : C.G} (hx : x ∈ C.standardLevi P) {r : ℕ} {g : C.G}
    (hg : g ∈ C.radicalFiltration P r) : x * g * x⁻¹ ∈ C.radicalFiltration P r := by
  rw [C.mem_radicalFiltration_iff] at hg ⊢
  have e : (C.matrixUnit (x * g * x⁻¹)).val - 1 =
      C.conjLinear (C.matrixUnit x) ((C.matrixUnit g).val - 1) := by
    rw [C.conjLinear_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub,
      sub_mul, mul_one, Units.mul_inv]
  rw [e]
  exact C.conjLinear_mem_blockSupport P (C.matrixUnit_mem_diagBlocks P hx)
    (C.matrixUnit_inv_mem_diagBlocks P hx) hg

/-- The standard Levi normalizes every step of the filtration. -/
theorem mem_normalizer_radicalFiltration {x : C.G} (hx : x ∈ C.standardLevi P) (r : ℕ) :
    x ∈ Subgroup.normalizer (C.radicalFiltration P r : Set C.G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨C.conj_mem_radicalFiltration P hx, fun hh => ?_⟩
  have := C.conj_mem_radicalFiltration P (inv_mem hx) hh
  rwa [show x⁻¹ * (x * h * x⁻¹) * x⁻¹⁻¹ = h by group] at this

/-! ### The layer vector -/

/-- The entries of `g - 1` at block distance exactly `r + 1`. -/
def layerVector (r : ℕ) (g : C.G) : C.unitary.R := C.layerPart P r ((C.matrixUnit g).val - 1)

theorem layerVector_mul {r : ℕ} {g h : C.G} (hg : g ∈ C.radicalFiltration P r)
    (hh : h ∈ C.radicalFiltration P r) :
    C.layerVector P r (g * h) = C.layerVector P r g + C.layerVector P r h := by
  rw [C.mem_radicalFiltration_iff] at hg hh
  have e : (C.matrixUnit (g * h)).val - 1 =
      ((C.matrixUnit g).val - 1) + ((C.matrixUnit h).val - 1) +
        ((C.matrixUnit g).val - 1) * ((C.matrixUnit h).val - 1) := by
    rw [map_mul, Units.val_mul]
    noncomm_ring
  have h2 : ((C.matrixUnit g).val - 1) * ((C.matrixUnit h).val - 1) ∈ C.upperBlocks P (r + 1) :=
    C.upperBlocks_anti P (by omega) (C.upperBlocks_mul_mem P hg hh)
  unfold layerVector
  rw [e, map_add, map_add, C.layerPart_eq_zero P h2, add_zero]

theorem layerVector_eq_zero_iff {r : ℕ} {g : C.G} (hg : g ∈ C.radicalFiltration P r) :
    C.layerVector P r g = 0 ↔ g ∈ C.radicalFiltration P (r + 1) := by
  rw [C.mem_radicalFiltration_iff] at hg ⊢
  constructor
  · intro h0 w i j hn
    have hn' : ¬ ((P.blockOf w i : ℕ) + (r + 1) + 1 ≤ P.blockOf w j) := hn
    by_cases hl : (P.blockOf w j : ℕ) = P.blockOf w i + r + 1
    · have h := congrFun (congrFun (congrFun h0 w) i) j
      rw [layerVector, layerPart_apply, ite_eq_left hl] at h
      exact h
    · exact hg w i j (show ¬ ((P.blockOf w i : ℕ) + r + 1 ≤ P.blockOf w j) by omega)
  · exact fun h => C.layerPart_eq_zero P h

/-- Conjugation by the standard Levi acts on layer vectors by conjugation. -/
theorem layerVector_conj {x : C.G} (hx : x ∈ C.standardLevi P) (r : ℕ) (g : C.G) :
    C.layerVector P r (x * g * x⁻¹) =
      C.conjLinear (C.matrixUnit x) (C.layerVector P r g) := by
  have e : (C.matrixUnit (x * g * x⁻¹)).val - 1 =
      C.conjLinear (C.matrixUnit x) ((C.matrixUnit g).val - 1) := by
    rw [C.conjLinear_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub,
      sub_mul, mul_one, Units.mul_inv]
  unfold layerVector
  rw [e, C.layerPart_conjLinear P (C.matrixUnit_mem_diagBlocks P hx)
    (C.matrixUnit_inv_mem_diagBlocks P hx)]

/-! ### Consequences of the multiplier being one on the radical -/

section Multiplier

variable [IsTopologicalRing F] [T2Space F] [NeZero n]

/-- Elements of the parabolic radical have multiplier one. -/
theorem multiplier_eq_one_of_mem_parabolicRadical {g : C.G} (hg : g ∈ C.parabolicRadical P) :
    C.multiplier g = 1 := by
  have h := C.multiplier_parabolicLevi P ⟨g, C.parabolicRadical_le_standardParabolic P hg⟩
  rw [C.parabolicLevi_of_mem_parabolicRadical P hg] at h
  calc C.multiplier g = C.multiplier
        (⟨g, C.parabolicRadical_le_standardParabolic P hg⟩ : C.standardParabolic P).val := rfl
    _ = C.multiplier (1 : C.standardParabolic P).val := h.symm
    _ = 1 := by simp

/-- The last step of the filtration is trivial. -/
theorem radicalFiltration_eq_bot : C.radicalFiltration P n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hμ := C.multiplier_eq_one_of_mem_parabolicRadical P
    (C.radicalFiltration_le_parabolicRadical P n hg)
  rw [C.mem_radicalFiltration_iff, C.upperBlocks_eq_bot, Submodule.mem_bot, sub_eq_zero] at hg
  rw [Subgroup.mem_bot]
  exact C.G_ext (by rw [hg, map_one, Units.val_one]) (by rw [hμ, map_one])

/-- The layer vector of an element of the filtration is skew-adjoint. -/
theorem layerVector_mem_skewLayer {r : ℕ} {g : C.G} (hg : g ∈ C.radicalFiltration P r) :
    C.layerVector P r g ∈ C.skewLayer P r := by
  refine ⟨C.layerPart_mem P r _, ?_⟩
  have hμ := C.multiplier_eq_one_of_mem_parabolicRadical P
    (C.radicalFiltration_le_parabolicRadical P r hg)
  have hu : (C.matrixUnit g).val * C.adjoint (C.matrixUnit g).val = 1 := by
    rw [C.matrixUnit_mul_adjoint, hμ, Units.val_one, map_one]
  rw [C.mem_radicalFiltration_iff] at hg
  have hadj : C.adjoint ((C.matrixUnit g).val - 1) = C.adjoint (C.matrixUnit g).val - 1 :=
    (C.adjoint.linear.map_sub _ _).trans (by rw [C.adjoint.apply_one])
  have hXa : C.adjoint ((C.matrixUnit g).val - 1) ∈ C.upperBlocks P r :=
    C.adjoint_mem_upperBlocks P hg
  have hsum : ((C.matrixUnit g).val - 1) + C.adjoint ((C.matrixUnit g).val - 1) +
      ((C.matrixUnit g).val - 1) * C.adjoint ((C.matrixUnit g).val - 1) = 0 := by
    rw [hadj]
    calc _ = (C.matrixUnit g).val * C.adjoint (C.matrixUnit g).val - 1 := by noncomm_ring
      _ = 0 := by rw [hu, sub_self]
  have hprod : ((C.matrixUnit g).val - 1) * C.adjoint ((C.matrixUnit g).val - 1) ∈
      C.upperBlocks P (r + 1) :=
    C.upperBlocks_anti P (by omega) (C.upperBlocks_mul_mem P hg hXa)
  have h := congrArg (C.layerPart P r) hsum
  rw [map_add, map_add, C.layerPart_eq_zero P hprod, add_zero, map_zero,
    C.layerPart_adjoint] at h
  exact C.mem_skewSubmodule.mpr (eq_neg_of_add_eq_zero_right h)

end Multiplier

end SimilitudeModel

end Langlands.BaseChange.Unitary
