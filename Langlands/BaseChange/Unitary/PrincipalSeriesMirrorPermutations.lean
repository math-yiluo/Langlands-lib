import Langlands.BaseChange.Unitary.PrincipalSeriesUnitaryComponents
import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries

/-!
# Permutation elements of a similitude group
-/

set_option autoImplicit false

open Matrix

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace SimilitudeModel

open GeneralLinear GeneralLinear.BruhatNormalForm Shimura Langlands.Group.RelativeWeyl

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Families of permutations of the coordinates, one for each matrix factor, compatible with
the conjugation of factors and with the antidiagonal. -/
def IsMirrorFamily (σ : C.unitary.W → Equiv.Perm (Fin n)) : Prop :=
  ∀ w i, σ (C.unitary.bar w) i = (σ w i.rev).rev

theorem isMirrorFamily_one : C.IsMirrorFamily 1 := fun _ i => by
  simp only [Pi.one_apply, Equiv.Perm.coe_one, id_eq, Fin.rev_rev]

theorem IsMirrorFamily.mul {σ τ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ)
    (hτ : C.IsMirrorFamily τ) : C.IsMirrorFamily (σ * τ) := fun w i => by
  simp only [Pi.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [hτ, hσ, Fin.rev_rev]

theorem IsMirrorFamily.inv {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) :
    C.IsMirrorFamily σ⁻¹ := fun w i => by
  simp only [Pi.inv_apply]
  rw [Equiv.Perm.inv_eq_iff_eq, hσ, Fin.rev_rev]
  simp

/-- The componentwise permutation matrices of a family of permutations. -/
def permPi (σ : C.unitary.W → Equiv.Perm (Fin n)) : ∀ w, GeneralLinear n (C.unitary.B w) :=
  fun w => permutation n (C.unitary.B w) (σ w)

theorem twistPi_permPi {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) :
    C.twistPi (C.permPi σ) = C.permPi σ := by
  funext w
  apply Units.ext
  ext i j
  rw [C.twistPi_entry]
  have key : ((σ (C.unitary.bar w))⁻¹ i.rev = j.rev) ↔ (σ w j = i) := by
    rw [Equiv.Perm.inv_eq_iff_eq, hσ, Fin.rev_rev, Fin.rev_inj, eq_comm]
  change C.unitary.c w ((permutation n _ (σ (C.unitary.bar w)))⁻¹ j.rev i.rev) =
    permutation n _ (σ w) i j
  rw [← map_inv, permutation_entry, permutation_entry]
  split_ifs with h1 h2 h2
  · exact map_one _
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · exact map_zero _

/-- The element of the similitude group with permutation-matrix components. -/
def permElement {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) : C.G :=
  ⟨(MulEquiv.piUnits.symm (C.permPi σ), 1), C.mem_similitudes_of_twistPi (by
    rw [inv_one, map_one, map_one, one_mul]
    exact C.twistPi_permPi hσ)⟩

theorem toPi_permElement {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) :
    C.toPi (C.permElement hσ) = C.permPi σ := by
  change MulEquiv.piUnits (MulEquiv.piUnits.symm (C.permPi σ)) = _
  exact MulEquiv.apply_symm_apply _ _

theorem multiplier_permElement {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) : C.multiplier (C.permElement hσ) = 1 := rfl

theorem twistPi_toPi_permElement {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) :
    C.twistPi (C.toPi (C.permElement hσ)) = C.toPi (C.permElement hσ) := by
  rw [toPi_permElement, C.twistPi_permPi hσ]

/-- Conjugating by a permutation element permutes the entries of each component. -/
theorem toPi_permElement_conj_entry {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (g : C.G) (w : C.unitary.W) (i j : Fin n) :
    (C.toPi ((C.permElement hσ)⁻¹ * g * C.permElement hσ) w).val i j =
      (C.toPi g w).val (σ w i) (σ w j) := by
  rw [map_mul, map_mul, map_inv, C.toPi_permElement hσ]
  change ((permutation n (C.unitary.B w) (σ w))⁻¹ * C.toPi g w *
    permutation n (C.unitary.B w) (σ w)).val i j = _
  have := permutation_conjugate_entry n (C.unitary.B w) (σ w)⁻¹ (C.toPi g w) i j
  simp only [map_inv, inv_inv] at this
  exact this

theorem toPi_permElement_conj_entry' {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (g : C.G) (w : C.unitary.W) (i j : Fin n) :
    (C.toPi (C.permElement hσ * g * (C.permElement hσ)⁻¹) w).val i j =
      (C.toPi g w).val ((σ w)⁻¹ i) ((σ w)⁻¹ j) := by
  rw [map_mul, map_mul, map_inv, C.toPi_permElement hσ]
  exact permutation_conjugate_entry n _ (σ w) (C.toPi g w) i j

theorem permElement_mem_normalizer {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) : C.permElement hσ ∈ normalizer C.T := by
  refine Subgroup.mem_normalizer_iff.mpr fun t => ?_
  rw [C.mem_T_iff_toPi, C.mem_T_iff_toPi]
  refine forall_congr' fun w => ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
  · show (C.toPi (C.permElement hσ * t * (C.permElement hσ)⁻¹) w).val i j = 0
    rw [C.toPi_permElement_conj_entry' hσ]
    exact h (fun e => hij ((σ w)⁻¹.injective e))
  · have := @h (σ w i) (σ w j) (fun e => hij ((σ w).injective e))
    change (C.toPi (C.permElement hσ * t * (C.permElement hσ)⁻¹) w).val (σ w i) (σ w j) = 0
      at this
    rw [C.toPi_permElement_conj_entry' hσ] at this
    simpa using this

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem permElement_mem_K {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) :
    C.permElement hσ ∈ C.K.subgroup := by
  rw [C.mem_K_iff_integralMatrices]
  intro w
  rw [C.toPi_permElement hσ, mem_integralMatrices_iff]
  have h01 (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
      (permutation n (C.unitary.B w) τ).val i j ∈
        (ValuativeRel.valuation (C.unitary.B w)).integer := by
    rw [permutation_entry]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  refine ⟨fun i j => h01 (σ w) i j, fun i j => ?_⟩
  change ((permutation n _ (σ w))⁻¹).val i j ∈ _
  rw [← map_inv]
  exact h01 _ i j

/-- The permutation element as a Weyl representative. -/
def permRepresentative {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ) :
    C.principalSeriesBorel.WeylRepresentative where
  element := ⟨C.permElement hσ, C.permElement_mem_normalizer hσ⟩
  mem_level := C.permElement_mem_K hσ

/-- The intertwining radical of a permutation representative: the elements of `N` whose
entries at positions kept in order by the permutation vanish. -/
theorem mem_intertwiningRadical_perm {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (u : C.G) :
    u ∈ C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hσ) ↔
      u ∈ C.N ∧ ∀ w (i j : Fin n), i < j → (C.toPi u w).val (σ w i) (σ w j) = 0 := by
  change u ∈ C.N ∧ (C.permElement hσ)⁻¹ * u * (C.permElement hσ)⁻¹⁻¹ ∈ C.oppositeRadical ↔ _
  rw [inv_inv, C.mem_oppositeRadical_iff]
  refine and_congr_right fun hu => ?_
  have hu' := (C.mem_N_iff_toPi_mem_piUpper u).mp hu
  constructor
  · intro h w i j hij
    have hw := (mem_lowerUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp h w trivial)
    rw [← C.toPi_permElement_conj_entry hσ]
    exact hw.1 i j hij
  · intro h
    refine (Subgroup.mem_pi _).mpr fun w _ => ?_
    have hw := (mem_upperUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp hu' w trivial)
    rw [mem_lowerUnipotent_iff]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change (C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ) w).val i j = 0
      rw [C.toPi_permElement_conj_entry hσ]
      exact h w i j hij
    · change (C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ) w).val i i = 1
      rw [C.toPi_permElement_conj_entry hσ]
      exact hw.2 _

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
