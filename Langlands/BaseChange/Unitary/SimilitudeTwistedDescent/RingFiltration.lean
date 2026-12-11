import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingSupports
import Langlands.BaseChange.RadicalConjugationPushforward

/-! # The block-distance filtration of the parabolic radical over a commutative ring

For a similitude model over a commutative multiplier ring, the parabolic radical of a
standard Levi shape is filtered by the subgroups of similitudes `g` with `g - 1` supported at
block distance more than `r`. The entries of `g - 1` at block distance exactly `r + 1` form a
skew-adjoint matrix, additive on the `r`-th subgroup, with kernel the next subgroup, and
equivariant for conjugation by the standard Levi. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

/-! ### Products of block supports -/

/-- A product of block-supported matrices is supported on the composed block relation. -/
theorem mul_mem_ringBlockSupport_of
    {T₁ T₂ T₃ : ∀ w, Fin (P.blocks w).length → Fin (P.blocks w).length → Prop}
    (h : ∀ w a b c, T₁ w a b → T₂ w b c → T₃ w a c) {X Y : C.unitary.R}
    (hX : X ∈ C.ringBlockSupport P T₁) (hY : Y ∈ C.ringBlockSupport P T₂) :
    X * Y ∈ C.ringBlockSupport P T₃ := by
  intro w i j hn
  change (X w * Y w) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h₁ : T₁ w (P.blockOf w i) (P.blockOf w l)
  · by_cases h₂ : T₂ w (P.blockOf w l) (P.blockOf w j)
    · exact (hn (h w _ _ _ h₁ h₂)).elim
    · rw [hY w l j h₂, mul_zero]
  · rw [hX w i l h₁, zero_mul]

theorem ringUpperBlocks_mul_mem {a b : ℕ} {X Y : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P a)
    (hY : Y ∈ C.ringUpperBlocks P b) : X * Y ∈ C.ringUpperBlocks P (a + b + 1) :=
  C.mul_mem_ringBlockSupport_of P
    (fun _ i j k (hij : (i : ℕ) + a + 1 ≤ j) (hjk : (j : ℕ) + b + 1 ≤ k) =>
      show (i : ℕ) + (a + b + 1) + 1 ≤ k by omega) hX hY

theorem ringUpperBlocks_anti {k l : ℕ} (h : k ≤ l) : C.ringUpperBlocks P l ≤ C.ringUpperBlocks P k :=
  C.ringSupportSubmodule_mono fun w i j (hs : (P.blockOf w i : ℕ) + l + 1 ≤ P.blockOf w j) =>
    show (P.blockOf w i : ℕ) + k + 1 ≤ P.blockOf w j by omega

/-- The adjoint involution preserves the blocks at distance more than `k`. -/
theorem adjoint_mem_ringUpperBlocks {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P k) :
    C.adjoint X ∈ C.ringUpperBlocks P k := by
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
def ringLayerPart (k : ℕ) : C.unitary.R →ₗ[S] C.unitary.R where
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
    refine (?_ : _ = C.scalar s w * _).trans (C.ring_smul_entry s _ w i j).symm
    change (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then (s • X) w i j else 0) =
      C.scalar s w * (if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0)
    rw [C.ring_smul_entry]
    by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem ringLayerPart_apply (k : ℕ) (X : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.ringLayerPart P k X w i j =
      if (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 then X w i j else 0 := rfl

theorem ringLayerPart_mem (k : ℕ) (X : C.unitary.R) : C.ringLayerPart P k X ∈ C.ringLayerBlocks P k :=
  fun _ _ _ hn => ite_eq_right hn

theorem ringLayerPart_of_mem {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringLayerBlocks P k) :
    C.ringLayerPart P k X = X := by
  funext w i j
  rw [ringLayerPart_apply]
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · exact ite_eq_left h
  · rw [ite_eq_right h, hX w i j h]

theorem ringLayerPart_eq_zero {k : ℕ} {X : C.unitary.R} (hX : X ∈ C.ringUpperBlocks P (k + 1)) :
    C.ringLayerPart P k X = 0 := by
  funext w i j
  rw [ringLayerPart_apply]
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · rw [ite_eq_left h]
    exact hX w i j (show ¬ ((P.blockOf w i : ℕ) + (k + 1) + 1 ≤ P.blockOf w j) by omega)
  · exact ite_eq_right h

theorem ring_layerCond_bar_rev_iff (k : ℕ) (w : C.unitary.W) (i j : Fin n) :
    ((P.blockOf (C.unitary.bar w) i.rev : ℕ) = P.blockOf (C.unitary.bar w) j.rev + k + 1) ↔
      ((P.blockOf w j : ℕ) = P.blockOf w i + k + 1) := by
  unfold StandardLeviShape.blockOf
  rw [(P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) i,
    (P.blocks w).val_coordinateBlock_rev_of_eq_reverse (P.reverseBlocks w) j]
  have hi := ((P.blocks w).coordinateBlock i).isLt
  have hj := ((P.blocks w).coordinateBlock j).isLt
  omega

/-- The layer projection commutes with the adjoint involution. -/
theorem ringLayerPart_adjoint (k : ℕ) (X : C.unitary.R) :
    C.ringLayerPart P k (C.adjoint X) = C.adjoint (C.ringLayerPart P k X) := by
  funext w i j
  rw [ringLayerPart_apply, C.adjoint_entry, C.adjoint_entry, ringLayerPart_apply]
  by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
  · rw [ite_eq_left h, ite_eq_left ((C.ring_layerCond_bar_rev_iff P k w i j).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt (C.ring_layerCond_bar_rev_iff P k w i j).mp h), map_zero]

/-- The layer projection commutes with conjugation by a block-diagonal unit. -/
theorem ringLayerPart_ringConjLinear {g : C.H} (hg : g.val ∈ C.ringDiagBlocks P)
    (hg' : (g⁻¹).val ∈ C.ringDiagBlocks P) (k : ℕ) (X : C.unitary.R) :
    C.ringLayerPart P k (C.ringConjLinear g X) = C.ringConjLinear g (C.ringLayerPart P k X) := by
  have hX : X - C.ringLayerPart P k X ∈ C.ringBlockSupport P fun _ a b => ¬ ((b : ℕ) = a + k + 1) := by
    intro w i j hn
    have h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1 := not_not.mp hn
    change X w i j - C.ringLayerPart P k X w i j = 0
    rw [ringLayerPart_apply, ite_eq_left h, sub_self]
  have h1 : C.ringLayerPart P k (C.ringConjLinear g (C.ringLayerPart P k X)) =
      C.ringConjLinear g (C.ringLayerPart P k X) :=
    C.ringLayerPart_of_mem P (C.ringConjLinear_mem_ringBlockSupport P hg hg' (C.ringLayerPart_mem P k X))
  have h2 : C.ringLayerPart P k (C.ringConjLinear g (X - C.ringLayerPart P k X)) = 0 := by
    have hm := C.ringConjLinear_mem_ringBlockSupport P hg hg' hX
    funext w i j
    rw [ringLayerPart_apply]
    by_cases h : (P.blockOf w j : ℕ) = P.blockOf w i + k + 1
    · rw [ite_eq_left h]
      exact hm w i j (not_not.mpr h)
    · exact ite_eq_right h
  calc C.ringLayerPart P k (C.ringConjLinear g X)
      = C.ringLayerPart P k (C.ringConjLinear g (C.ringLayerPart P k X)) +
          C.ringLayerPart P k (C.ringConjLinear g (X - C.ringLayerPart P k X)) := by
        rw [← map_add, ← map_add, add_sub_cancel]
    _ = C.ringConjLinear g (C.ringLayerPart P k X) := by rw [h1, h2, add_zero]

/-! ### The filtration subgroups -/

/-- The similitudes `g` with `g - 1` supported at block distance more than `r`. -/
def ringRadicalFiltration (r : ℕ) : Subgroup C.G :=
  (Subgroup.pi Set.univ fun w =>
      RadicalDistance.distanceSubgroup (E := C.unitary.B w) (P.blocks w) r).comap
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

theorem mem_ringRadicalFiltration_iff (r : ℕ) (g : C.G) :
    g ∈ C.ringRadicalFiltration P r ↔ (C.matrixUnit g).val - 1 ∈ C.ringUpperBlocks P r := by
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

theorem ringRadicalFiltration_zero : C.ringRadicalFiltration P 0 = C.parabolicRadical P := by
  unfold ringRadicalFiltration
  simp only [RadicalDistance.distanceSubgroup_zero]
  rfl

theorem ringRadicalFiltration_anti {k l : ℕ} (h : k ≤ l) :
    C.ringRadicalFiltration P l ≤ C.ringRadicalFiltration P k := fun g hg => by
  rw [C.mem_ringRadicalFiltration_iff] at hg ⊢
  exact C.ringUpperBlocks_anti P h hg

theorem ringRadicalFiltration_le_parabolicRadical (r : ℕ) :
    C.ringRadicalFiltration P r ≤ C.parabolicRadical P := by
  rw [← C.ringRadicalFiltration_zero P]
  exact C.ringRadicalFiltration_anti P (Nat.zero_le r)

theorem conj_mem_ringRadicalFiltration {x : C.G} (hx : x ∈ C.standardLevi P) {r : ℕ} {g : C.G}
    (hg : g ∈ C.ringRadicalFiltration P r) : x * g * x⁻¹ ∈ C.ringRadicalFiltration P r := by
  rw [C.mem_ringRadicalFiltration_iff] at hg ⊢
  have e : (C.matrixUnit (x * g * x⁻¹)).val - 1 =
      C.ringConjLinear (C.matrixUnit x) ((C.matrixUnit g).val - 1) := by
    rw [C.ringConjLinear_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub,
      sub_mul, mul_one, Units.mul_inv]
  rw [e]
  exact C.ringConjLinear_mem_ringBlockSupport P (C.matrixUnit_mem_ringDiagBlocks P hx)
    (C.matrixUnit_inv_mem_ringDiagBlocks P hx) hg

/-- The standard Levi normalizes every step of the filtration. -/
theorem mem_normalizer_ringRadicalFiltration {x : C.G} (hx : x ∈ C.standardLevi P) (r : ℕ) :
    x ∈ Subgroup.normalizer (C.ringRadicalFiltration P r : Set C.G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨C.conj_mem_ringRadicalFiltration P hx, fun hh => ?_⟩
  have := C.conj_mem_ringRadicalFiltration P (inv_mem hx) hh
  rwa [show x⁻¹ * (x * h * x⁻¹) * x⁻¹⁻¹ = h by group] at this

/-! ### The layer vector -/

/-- The entries of `g - 1` at block distance exactly `r + 1`. -/
def ringLayerVector (r : ℕ) (g : C.G) : C.unitary.R := C.ringLayerPart P r ((C.matrixUnit g).val - 1)

theorem ringLayerVector_mul {r : ℕ} {g h : C.G} (hg : g ∈ C.ringRadicalFiltration P r)
    (hh : h ∈ C.ringRadicalFiltration P r) :
    C.ringLayerVector P r (g * h) = C.ringLayerVector P r g + C.ringLayerVector P r h := by
  rw [C.mem_ringRadicalFiltration_iff] at hg hh
  have e : (C.matrixUnit (g * h)).val - 1 =
      ((C.matrixUnit g).val - 1) + ((C.matrixUnit h).val - 1) +
        ((C.matrixUnit g).val - 1) * ((C.matrixUnit h).val - 1) := by
    rw [map_mul, Units.val_mul]
    noncomm_ring
  have h2 : ((C.matrixUnit g).val - 1) * ((C.matrixUnit h).val - 1) ∈ C.ringUpperBlocks P (r + 1) :=
    C.ringUpperBlocks_anti P (by omega) (C.ringUpperBlocks_mul_mem P hg hh)
  unfold ringLayerVector
  rw [e, map_add, map_add, C.ringLayerPart_eq_zero P h2, add_zero]

theorem ringLayerVector_eq_zero_iff {r : ℕ} {g : C.G} (hg : g ∈ C.ringRadicalFiltration P r) :
    C.ringLayerVector P r g = 0 ↔ g ∈ C.ringRadicalFiltration P (r + 1) := by
  rw [C.mem_ringRadicalFiltration_iff] at hg ⊢
  constructor
  · intro h0 w i j hn
    have hn' : ¬ ((P.blockOf w i : ℕ) + (r + 1) + 1 ≤ P.blockOf w j) := hn
    by_cases hl : (P.blockOf w j : ℕ) = P.blockOf w i + r + 1
    · have h := congrFun (congrFun (congrFun h0 w) i) j
      rw [ringLayerVector, ringLayerPart_apply, ite_eq_left hl] at h
      exact h
    · exact hg w i j (show ¬ ((P.blockOf w i : ℕ) + r + 1 ≤ P.blockOf w j) by omega)
  · exact fun h => C.ringLayerPart_eq_zero P h

/-- Conjugation by the standard Levi acts on layer vectors by conjugation. -/
theorem ringLayerVector_conj {x : C.G} (hx : x ∈ C.standardLevi P) (r : ℕ) (g : C.G) :
    C.ringLayerVector P r (x * g * x⁻¹) =
      C.ringConjLinear (C.matrixUnit x) (C.ringLayerVector P r g) := by
  have e : (C.matrixUnit (x * g * x⁻¹)).val - 1 =
      C.ringConjLinear (C.matrixUnit x) ((C.matrixUnit g).val - 1) := by
    rw [C.ringConjLinear_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub,
      sub_mul, mul_one, Units.mul_inv]
  unfold ringLayerVector
  rw [e, C.ringLayerPart_ringConjLinear P (C.matrixUnit_mem_ringDiagBlocks P hx)
    (C.matrixUnit_inv_mem_ringDiagBlocks P hx)]

/-! ### Consequences of the multiplier being one on the radical -/

section Multiplier

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Elements of the parabolic radical have multiplier one. -/
theorem ring_multiplier_eq_one_of_mem_parabolicRadical {g : C.G} (hg : g ∈ C.parabolicRadical P) :
    C.multiplier g = 1 := by
  have h := C.multiplier_parabolicLevi P ⟨g, C.parabolicRadical_le_standardParabolic P hg⟩
  rw [C.parabolicLevi_of_mem_parabolicRadical P hg] at h
  calc C.multiplier g = C.multiplier
        (⟨g, C.parabolicRadical_le_standardParabolic P hg⟩ : C.standardParabolic P).val := rfl
    _ = C.multiplier (1 : C.standardParabolic P).val := h.symm
    _ = 1 := by simp

/-- The last step of the filtration is trivial. -/
theorem ringRadicalFiltration_eq_bot : C.ringRadicalFiltration P n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hμ := C.ring_multiplier_eq_one_of_mem_parabolicRadical P
    (C.ringRadicalFiltration_le_parabolicRadical P n hg)
  rw [C.mem_ringRadicalFiltration_iff, C.ringUpperBlocks_eq_bot, Submodule.mem_bot, sub_eq_zero] at hg
  rw [Subgroup.mem_bot]
  exact C.G_ext (by rw [hg, map_one, Units.val_one]) (by rw [hμ, map_one])

/-- The layer vector of an element of the filtration is skew-adjoint. -/
theorem ringLayerVector_mem_ringSkewLayer {r : ℕ} {g : C.G} (hg : g ∈ C.ringRadicalFiltration P r) :
    C.ringLayerVector P r g ∈ C.ringSkewLayer P r := by
  refine ⟨C.ringLayerPart_mem P r _, ?_⟩
  have hμ := C.ring_multiplier_eq_one_of_mem_parabolicRadical P
    (C.ringRadicalFiltration_le_parabolicRadical P r hg)
  have hu : (C.matrixUnit g).val * C.adjoint (C.matrixUnit g).val = 1 := by
    rw [C.matrixUnit_mul_adjoint, hμ, Units.val_one, map_one]
  rw [C.mem_ringRadicalFiltration_iff] at hg
  have hadj : C.adjoint ((C.matrixUnit g).val - 1) = C.adjoint (C.matrixUnit g).val - 1 :=
    (C.adjoint.linear.map_sub _ _).trans (by rw [C.adjoint.apply_one])
  have hXa : C.adjoint ((C.matrixUnit g).val - 1) ∈ C.ringUpperBlocks P r :=
    C.adjoint_mem_ringUpperBlocks P hg
  have hsum : ((C.matrixUnit g).val - 1) + C.adjoint ((C.matrixUnit g).val - 1) +
      ((C.matrixUnit g).val - 1) * C.adjoint ((C.matrixUnit g).val - 1) = 0 := by
    rw [hadj]
    calc _ = (C.matrixUnit g).val * C.adjoint (C.matrixUnit g).val - 1 := by noncomm_ring
      _ = 0 := by rw [hu, sub_self]
  have hprod : ((C.matrixUnit g).val - 1) * C.adjoint ((C.matrixUnit g).val - 1) ∈
      C.ringUpperBlocks P (r + 1) :=
    C.ringUpperBlocks_anti P (by omega) (C.ringUpperBlocks_mul_mem P hg hXa)
  have h := congrArg (C.ringLayerPart P r) hsum
  rw [map_add, map_add, C.ringLayerPart_eq_zero P hprod, add_zero, map_zero,
    C.ringLayerPart_adjoint] at h
  exact C.mem_ringSkewSubmodule.mpr (eq_neg_of_add_eq_zero_right h)

end Multiplier

end SimilitudeModel

end Langlands.BaseChange.Unitary
