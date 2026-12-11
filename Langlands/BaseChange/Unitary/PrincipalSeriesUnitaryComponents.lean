import Langlands.BaseChange.Unitary.PrincipalSeriesFactorElements
import Langlands.BaseChange.Unitary.SimilitudeMatrixModel
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixCells
import Langlands.BaseChange.Unitary.SimilitudeJacquet

/-!
# Components of unitary elements of a similitude group
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace SimilitudeModel

open GeneralLinear GeneralLinear.BruhatNormalForm Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

theorem multiplier_unitaryInclusion (g : C.unitary.G) :
    C.multiplier (C.unitaryInclusion g) = 1 := rfl

theorem toPi_unitaryInclusion (g : C.unitary.G) (w : C.unitary.W) :
    C.toPi (C.unitaryInclusion g) w = C.unitary.matrixComponent g w := rfl

theorem twistPi_toPi_of_multiplier_eq_one {g : C.G} (hg : C.multiplier g = 1) :
    C.twistPi (C.toPi g) = C.toPi g := by
  rw [C.twistPi_toPi g, hg, inv_one, map_one, map_one, one_mul]

theorem twistPi_toPi_of_mem_N {u : C.G} (hu : u ∈ C.N) : C.twistPi (C.toPi u) = C.toPi u := by
  have hu' := (C.mem_N_iff_toPi_mem_piUpper u).mp hu
  have hs := C.twistPi_toPi u
  set s : ∀ w, GeneralLinear n (C.unitary.B w) :=
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier u)⁻¹)
  have hs1 : s = 1 := by
    have he : s = C.twistPi (C.toPi u) * (C.toPi u)⁻¹ := by rw [hs, mul_inv_cancel_right]
    have hsU : s ∈ piUpper n C.unitary.B := by
      rw [he]
      exact mul_mem (C.twistPi_mem_piUpper hu') (inv_mem hu')
    exact C.scalar_eq_one_of_mem_piUpper hsU
  rw [hs, hs1, one_mul]

theorem twistPi_toPi_mul {g h : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    (hh : C.twistPi (C.toPi h) = C.toPi h) : C.twistPi (C.toPi (g * h)) = C.toPi (g * h) := by
  rw [map_mul, map_mul, hg, hh]

theorem twistPi_toPi_inv {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g) :
    C.twistPi (C.toPi g⁻¹) = C.toPi g⁻¹ := by
  rw [map_inv, map_inv, hg]

/-- For a twist-fixed element, each component is the conjugate inverse transpose about the
antidiagonal of the component at the conjugate index. -/
theorem toPi_entry_of_twistPi {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    (w : C.unitary.W) (i j : Fin n) :
    (C.toPi g w).val i j =
      C.unitary.c w (((C.toPi g (C.unitary.bar w))⁻¹).val j.rev i.rev) := by
  conv_lhs => rw [← hg]
  exact C.twistPi_entry _ w i j

theorem toPi_bar_mem_upperUnipotent {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g) {w : C.unitary.W}
    (hw : C.toPi g w ∈ upperUnipotent n (C.unitary.B w)) :
    C.toPi g (C.unitary.bar w) ∈ upperUnipotent n (C.unitary.B (C.unitary.bar w)) := by
  have hw' : C.toPi g (C.unitary.bar (C.unitary.bar w)) ∈
      upperUnipotent n (C.unitary.B (C.unitary.bar (C.unitary.bar w))) := by
    rwa [C.unitary.bar_involutive w]
  have hm := inv_mem hw'
  rw [mem_upperUnipotent_iff] at hm ⊢
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [C.toPi_entry_of_twistPi hg, hm.1 j.rev i.rev (Fin.rev_lt_rev.mpr hji),
      map_zero]
  · rw [C.toPi_entry_of_twistPi hg, hm.2 i.rev, map_one]

theorem toPi_bar_mem_lowerUnipotent {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g) {w : C.unitary.W}
    (hw : C.toPi g w ∈ lowerUnipotent n (C.unitary.B w)) :
    C.toPi g (C.unitary.bar w) ∈ lowerUnipotent n (C.unitary.B (C.unitary.bar w)) := by
  have hw' : C.toPi g (C.unitary.bar (C.unitary.bar w)) ∈
      lowerUnipotent n (C.unitary.B (C.unitary.bar (C.unitary.bar w))) := by
    rwa [C.unitary.bar_involutive w]
  have hm := inv_mem hw'
  rw [mem_lowerUnipotent_iff] at hm ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [C.toPi_entry_of_twistPi hg, hm.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij),
      map_zero]
  · rw [C.toPi_entry_of_twistPi hg, hm.2 i.rev, map_one]

theorem toPi_bar_eq_one {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g) {w : C.unitary.W}
    (hw : C.toPi g w = 1) : C.toPi g (C.unitary.bar w) = 1 := by
  have hw' : C.toPi g (C.unitary.bar (C.unitary.bar w)) = 1 := by
    rwa [C.unitary.bar_involutive w]
  apply Units.ext
  ext i j
  rw [C.toPi_entry_of_twistPi hg, hw', inv_one, Units.val_one, Units.val_one]
  by_cases h : i = j
  · subst h
    rw [one_apply_eq, one_apply_eq, map_one]
  · rw [one_apply_ne (fun e => h (Fin.rev_inj.mp e).symm), one_apply_ne h, map_zero]

theorem toPi_bar_isDiag {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g) {w : C.unitary.W}
    (hw : (C.toPi g w).val.IsDiag) : (C.toPi g (C.unitary.bar w)).val.IsDiag := by
  have hw' : (C.toPi g (C.unitary.bar (C.unitary.bar w))).val.IsDiag := by
    rwa [C.unitary.bar_involutive w]
  have hm : ((C.toPi g (C.unitary.bar (C.unitary.bar w)))⁻¹).val.IsDiag :=
    GeneralLinear.isDiag_inv_val hw'
  intro i j hij
  rw [C.toPi_entry_of_twistPi hg, hm (fun h => hij (Fin.rev_inj.mp h).symm),
    map_zero]

theorem toPi_bar_mem_integralMatrices {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g) {w : C.unitary.W}
    (hw : C.toPi g w ∈ integralMatrices (C.unitary.B w) n) :
    C.toPi g (C.unitary.bar w) ∈ integralMatrices (C.unitary.B (C.unitary.bar w)) n := by
  have hw' : C.toPi g (C.unitary.bar (C.unitary.bar w)) ∈
      integralMatrices (C.unitary.B (C.unitary.bar (C.unitary.bar w))) n := by
    rwa [C.unitary.bar_involutive w]
  have hg' := C.twistPi_toPi_inv hg
  rw [mem_integralMatrices_iff] at hw' ⊢
  have hint (x : C.unitary.B (C.unitary.bar (C.unitary.bar w))) (hx : x ∈ (valuation _).integer) :
      C.unitary.c (C.unitary.bar w) x ∈ (valuation (C.unitary.B (C.unitary.bar w))).integer :=
    (LocalField.valuation_le_one_map_iff (C.unitary.c (C.unitary.bar w))
      (C.unitary.continuous_c _) (C.unitary.continuous_c_symm _) x).mpr hx
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [C.toPi_entry_of_twistPi hg]
    exact hint _ (hw'.2 j.rev i.rev)
  · have h := C.toPi_entry_of_twistPi hg' (C.unitary.bar w) i j
    simp only [map_inv, Pi.inv_apply, inv_inv] at h
    rw [h]
    exact hint _ (hw'.1 j.rev i.rev)

theorem toPi_bar_eq_of_eq {g h : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    (hh : C.twistPi (C.toPi h) = C.toPi h) {w : C.unitary.W} (hw : C.toPi g w = C.toPi h w) :
    C.toPi g (C.unitary.bar w) = C.toPi h (C.unitary.bar w) := by
  have hw' : C.toPi g (C.unitary.bar (C.unitary.bar w)) =
      C.toPi h (C.unitary.bar (C.unitary.bar w)) := by
    rw [C.unitary.bar_involutive w]
    exact hw
  apply Units.ext
  ext i j
  rw [C.toPi_entry_of_twistPi hg, C.toPi_entry_of_twistPi hh, hw']

/-- A twist-fixed element trivial off `w` and its conjugate index lies in `N` if its
component at `w` is upper unipotent. -/
theorem mem_N_of_component {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hw : C.toPi g w ∈ upperUnipotent n (C.unitary.B w))
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1) : g ∈ C.N := by
  rw [C.mem_N_iff_toPi_mem_piUpper]
  refine (Subgroup.mem_pi _).mpr fun v _ => ?_
  by_cases h1 : v = w
  · subst h1
    exact hw
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    exact C.toPi_bar_mem_upperUnipotent hg hw
  rw [hother v h1 h2]
  exact one_mem _

theorem mem_oppositeRadical_of_component {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hw : C.toPi g w ∈ lowerUnipotent n (C.unitary.B w))
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1) :
    g ∈ C.oppositeRadical := by
  rw [C.mem_oppositeRadical_iff]
  refine (Subgroup.mem_pi _).mpr fun v _ => ?_
  by_cases h1 : v = w
  · subst h1
    exact hw
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    exact C.toPi_bar_mem_lowerUnipotent hg hw
  rw [hother v h1 h2]
  exact one_mem _

theorem mem_T_of_component {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hw : (C.toPi g w).val.IsDiag)
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1) : g ∈ C.T := by
  rw [C.mem_T_iff_toPi]
  intro v
  by_cases h1 : v = w
  · subst h1
    exact hw
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    exact C.toPi_bar_isDiag hg hw
  rw [hother v h1 h2]
  exact Matrix.isDiag_one

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Membership in the hyperspecial level is integrality of every component. -/
theorem mem_K_iff_integralMatrices (g : C.G) :
    g ∈ C.K.subgroup ↔ ∀ w, C.toPi g w ∈ integralMatrices (C.unitary.B w) n := by
  change (C.matrixUnit g).val ∈ C.unitary.order ∧ (C.matrixUnit g)⁻¹.val ∈ C.unitary.order ↔ _
  simp only [mem_integralMatrices_iff]
  exact ⟨fun hg w => ⟨hg.1 w, hg.2 w⟩, fun hg => ⟨fun w => (hg w).1, fun w => (hg w).2⟩⟩

theorem mem_K_of_component {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hw : C.toPi g w ∈ integralMatrices (C.unitary.B w) n)
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1) : g ∈ C.K.subgroup := by
  rw [C.mem_K_iff_integralMatrices]
  intro v
  by_cases h1 : v = w
  · subst h1
    exact hw
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    exact C.toPi_bar_mem_integralMatrices hg hw
  rw [hother v h1 h2]
  exact one_mem _

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- A twist-fixed element lies in `N` if its components away from the conjugate of `w` are
upper unipotent. -/
theorem mem_N_of_components {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hw : C.toPi g w ∈ upperUnipotent n (C.unitary.B w))
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w →
      C.toPi g v ∈ upperUnipotent n (C.unitary.B v)) : g ∈ C.N := by
  rw [C.mem_N_iff_toPi_mem_piUpper]
  refine (Subgroup.mem_pi _).mpr fun v _ => ?_
  by_cases h1 : v = w
  · subst h1
    exact hw
  by_cases h2 : v = C.unitary.bar w
  · subst h2
    exact C.toPi_bar_mem_upperUnipotent hg hw
  exact hother v h1 h2

/-- `N ∩ Ū = 1`. -/
theorem N_inf_oppositeRadical : C.N ⊓ C.oppositeRadical = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hN, hop⟩
  rw [Subgroup.mem_bot]
  apply C.toPi_injective
  rw [map_one]
  funext v
  have hu := (Subgroup.mem_pi _).mp ((C.mem_N_iff_toPi_mem_piUpper g).mp hN) v (Set.mem_univ _)
  have hl := (Subgroup.mem_pi _).mp ((C.mem_oppositeRadical_iff g).mp hop) v (Set.mem_univ _)
  rw [mem_upperUnipotent_iff] at hu
  rw [mem_lowerUnipotent_iff] at hl
  apply Units.ext
  ext i j
  rw [Pi.one_apply, Units.val_one]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hl.1 i j h, one_apply_ne h.ne]
  · rw [hu.2 i, one_apply_eq]
  · rw [hu.1 i j h, one_apply_ne h.ne']

/-- **Continuity from components.** A map into the similitude group with twist-fixed values
is continuous if, for each index, its component at the index or at the conjugate index is
continuous. -/
theorem continuous_of_twistPi {X : Type*} [TopologicalSpace X] {f : X → C.G}
    (hf : ∀ x, C.twistPi (C.toPi (f x)) = C.toPi (f x))
    (hc : ∀ v, Continuous (fun x => C.toPi (f x) v) ∨
      Continuous (fun x => C.toPi (f x) (C.unitary.bar v))) : Continuous f := by
  rw [C.isClosedEmbedding_toPi.isEmbedding.continuous_iff]
  refine continuous_pi fun v => ?_
  rcases hc v with h | h
  · exact h
  · have hval := Units.continuous_val.comp h
    have hinv := Units.continuous_coe_inv.comp h
    rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix fun i j => ?_
      have heq : (fun x => (C.toPi (f x) v).val i j) =
          fun x => C.unitary.c v (((C.toPi (f x) (C.unitary.bar v))⁻¹).val j.rev i.rev) := by
        funext x
        exact C.toPi_entry_of_twistPi (hf x) v i j
      change Continuous (fun x => (C.toPi (f x) v).val i j)
      rw [heq]
      exact (C.unitary.continuous_c v).comp (hinv.matrix_elem _ _)
    · refine continuous_matrix fun i j => ?_
      have heq : (fun x => ((C.toPi (f x) v)⁻¹).val i j) =
          fun x => C.unitary.c v ((C.toPi (f x) (C.unitary.bar v)).val j.rev i.rev) := by
        funext x
        have h' := C.toPi_entry_of_twistPi (C.twistPi_toPi_inv (hf x)) v i j
        simp only [map_inv, Pi.inv_apply, inv_inv] at h'
        exact h'
      change Continuous (fun x => ((C.toPi (f x) v)⁻¹).val i j)
      rw [heq]
      exact (C.unitary.continuous_c v).comp (hval.matrix_elem _ _)

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
