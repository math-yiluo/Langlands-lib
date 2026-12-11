import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixBruhat

/-!
# Matrix models of the Borel data of unitary similitude groups

The similitude group `C.G` of a similitude model embeds in the product `∏_w GL_n(B_w)` of the
general linear groups of its coefficient fields. In these coordinates the inverse adjoint
`x ↦ (x^*)⁻¹` is an automorphism preserving the upper and lower unipotent and the monomial
matrices, and an element `x` lies in the similitude group with multiplier `λ` exactly when
`(x^*)⁻¹ = λ⁻¹ x`. Uniqueness of the Bruhat normal form `u m v` in the product therefore puts
its three factors in `C.G`; conjugation by a diagonal matrix with one scalar per block puts
them in a standard Levi subgroup when the element lies there. With the regular diagonal
element `diag(1, 2, …, 2^{n-1})` this gives matrix models of the principal-series Borel data
of `C.G` and of its standard Levi subgroups.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The similitude group in the product of the general linear groups of the coefficient
fields. -/
def toPi : C.G →* ∀ w, GeneralLinear n (C.unitary.B w) :=
  MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit

theorem toPi_val (g : C.G) (w : C.unitary.W) : (C.toPi g w).val = (C.matrixUnit g).val w :=
  rfl

/-- The inverse adjoint `x ↦ (x^*)⁻¹` on the product of general linear groups. -/
def twistPi : (∀ w, GeneralLinear n (C.unitary.B w)) ≃* ∀ w, GeneralLinear n (C.unitary.B w) :=
  (MulEquiv.piUnits.symm.trans C.adjoint.inverseUnits).trans MulEquiv.piUnits

theorem twistPi_entry (y : ∀ w, GeneralLinear n (C.unitary.B w)) (w : C.unitary.W)
    (i j : Fin n) :
    (C.twistPi y w).val i j = C.unitary.c w (((y (C.unitary.bar w))⁻¹).val j.rev i.rev) := by
  change C.adjoint (((MulEquiv.piUnits.symm y)⁻¹ : C.H) : C.unitary.R) w i j = _
  rw [C.adjoint_entry]
  rfl

theorem twistPi_mem_piUpper {y : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hy : y ∈ piUpper n C.unitary.B) : C.twistPi y ∈ piUpper n C.unitary.B := by
  refine (Subgroup.mem_pi _).mpr fun w _ => ?_
  have hm : (y (C.unitary.bar w))⁻¹ ∈ upperUnipotent n (C.unitary.B (C.unitary.bar w)) :=
    inv_mem ((Subgroup.mem_pi _).mp hy _ trivial)
  rw [mem_upperUnipotent_iff] at hm ⊢
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · change (C.twistPi y w).val i j = 0
    rw [twistPi_entry]
    have := hm.1 j.rev i.rev (Fin.rev_lt_rev.mpr hji)
    change ((y (C.unitary.bar w))⁻¹).val j.rev i.rev = 0 at this
    rw [this, map_zero]
  · change (C.twistPi y w).val i i = 1
    rw [twistPi_entry]
    have := hm.2 i.rev
    change ((y (C.unitary.bar w))⁻¹).val i.rev i.rev = 1 at this
    rw [this, map_one]

theorem twistPi_mem_piLower {y : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hy : y ∈ piLower n C.unitary.B) : C.twistPi y ∈ piLower n C.unitary.B := by
  refine (Subgroup.mem_pi _).mpr fun w _ => ?_
  have hm : (y (C.unitary.bar w))⁻¹ ∈ lowerUnipotent n (C.unitary.B (C.unitary.bar w)) :=
    inv_mem ((Subgroup.mem_pi _).mp hy _ trivial)
  rw [mem_lowerUnipotent_iff] at hm ⊢
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (C.twistPi y w).val i j = 0
    rw [twistPi_entry]
    have := hm.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    change ((y (C.unitary.bar w))⁻¹).val j.rev i.rev = 0 at this
    rw [this, map_zero]
  · change (C.twistPi y w).val i i = 1
    rw [twistPi_entry]
    have := hm.2 i.rev
    change ((y (C.unitary.bar w))⁻¹).val i.rev i.rev = 1 at this
    rw [this, map_one]

theorem twistPi_isPiMonomial {y : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hy : IsPiMonomial y) : IsPiMonomial (C.twistPi y) := by
  intro w
  obtain ⟨τ, hτ⟩ := (isMonomial_iff_support _).mp (isMonomial_inv (hy (C.unitary.bar w)))
  refine (isMonomial_iff_support _).mpr
    ⟨Fin.revPerm.trans (τ.symm.trans Fin.revPerm), fun i j => ?_⟩
  change (C.twistPi y w).val i j ≠ 0 ↔ _
  rw [twistPi_entry, map_ne_zero (C.unitary.c w)]
  have := hτ j.rev i.rev
  change ((y (C.unitary.bar w))⁻¹).val j.rev i.rev ≠ 0 ↔ _ at this
  rw [this]
  simp only [Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · intro h
    rw [h, Equiv.symm_apply_apply, Fin.rev_rev]
  · intro h
    rw [h, Fin.rev_rev, Equiv.apply_symm_apply]

/-- The similitude equation in the product coordinates: `(g^*)⁻¹ = λ(g)⁻¹ g`. -/
theorem twistPi_toPi (g : C.G) :
    C.twistPi (C.toPi g) =
      MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier g)⁻¹) *
        C.toPi g := by
  have hg := (C.adjoint.mem_similitudes_iff_units g.val).mp g.property
  change MulEquiv.piUnits (C.adjoint.units
      (MulEquiv.piUnits.symm (MulEquiv.piUnits (C.matrixUnit g)))⁻¹) =
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (C.multiplier g)⁻¹) *
      MulEquiv.piUnits (C.matrixUnit g)
  rw [MulEquiv.symm_apply_apply, ← map_mul]
  congr 1
  rw [AlgebraInvolution.units_inv, map_inv]
  change (C.adjoint.units g.val.1)⁻¹ = (AlgebraInvolution.scalarUnits g.val.2)⁻¹ * g.val.1
  rw [← hg, mul_inv_rev, inv_mul_cancel_right]

/-- An element of the product satisfying the similitude equation with multiplier `μ` comes
from the similitude group. -/
theorem mem_similitudes_of_twistPi {y : ∀ w, GeneralLinear n (C.unitary.B w)} {μ : Sˣ}
    (h : C.twistPi y =
      MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ⁻¹) * y) :
    (MulEquiv.piUnits.symm y, μ) ∈ C.adjoint.similitudes := by
  rw [AlgebraInvolution.mem_similitudes_iff_units]
  change MulEquiv.piUnits.symm y * C.adjoint.units (MulEquiv.piUnits.symm y) =
    AlgebraInvolution.scalarUnits μ
  have h' : (C.adjoint.units (MulEquiv.piUnits.symm y))⁻¹ =
      AlgebraInvolution.scalarUnits (A := C.unitary.R) μ⁻¹ * MulEquiv.piUnits.symm y := by
    apply MulEquiv.piUnits.injective
    rw [map_mul, MulEquiv.apply_symm_apply, ← h, ← AlgebraInvolution.units_inv]
    rfl
  have h'' := congrArg (·⁻¹) h'
  simp only [inv_inv, mul_inv_rev, map_inv] at h''
  rw [h'', mul_inv_cancel_left]

/-- The scalar matrices are central in the product. -/
theorem scalar_comm (μ : Sˣ) (x : ∀ w, GeneralLinear n (C.unitary.B w)) :
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) * x =
      x * MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) := by
  have := ((AlgebraInvolution.scalarUnits_commute (A := C.unitary.R) μ
    (MulEquiv.piUnits.symm x)).map MulEquiv.piUnits).eq
  rwa [MulEquiv.apply_symm_apply] at this

theorem scalar_isPiMonomial (μ : Sˣ) :
    IsPiMonomial (MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) :
      ∀ w, GeneralLinear n (C.unitary.B w)) := by
  intro w
  have hdiag : Matrix.IsDiag (MulEquiv.piUnits
      (AlgebraInvolution.scalarUnits (A := C.unitary.R) μ) w :
        GeneralLinear n (C.unitary.B w)).val := by
    intro i j hij
    change C.scalarMatrix (μ : S) w i j = 0
    rw [C.scalarMatrix_apply, ite_eq_right hij]
  obtain ⟨d, hd⟩ := exists_diagonalUnits_of_isDiag hdiag
  rw [hd]
  exact isMonomial_diagonalUnits d

theorem mem_N_iff_toPi_mem_piUpper (g : C.G) : g ∈ C.N ↔ C.toPi g ∈ piUpper n C.unitary.B := by
  change C.linearMatrix g ∈ upperUnipotent n C.M ↔ _
  rw [mem_upperUnipotent_iff, Subgroup.mem_pi]
  constructor
  · rintro ⟨h1, h2⟩ w _
    rw [mem_upperUnipotent_iff]
    exact ⟨fun i j hji => congrFun (h1 i j hji) w, fun i => congrFun (h2 i) w⟩
  · intro h
    refine ⟨fun i j hji => funext fun w => ?_, fun i => funext fun w => ?_⟩
    · exact ((mem_upperUnipotent_iff _ _ _).mp (h w trivial)).1 i j hji
    · exact ((mem_upperUnipotent_iff _ _ _).mp (h w trivial)).2 i

theorem mem_B_iff_toPi (g : C.G) : g ∈ C.B ↔ C.toPi g ∈ piTriangular n C.unitary.B := by
  change C.linearMatrix g ∈ upperTriangularSubgroup n C.M ↔ _
  rw [mem_upperTriangularSubgroup_iff, Subgroup.mem_pi]
  constructor
  · intro h w _
    rw [mem_upperTriangularSubgroup_iff]
    exact fun i j hji => congrFun (h i j hji) w
  · intro h i j hji
    exact funext fun w => (mem_upperTriangularSubgroup_iff _).mp (h w trivial) i j hji

theorem mem_T_iff_toPi (g : C.G) : g ∈ C.T ↔ ∀ w, Matrix.IsDiag (C.toPi g w).val := by
  rw [C.mem_T_iff]
  constructor
  · intro h w i j hij
    exact congrFun (h hij) w
  · intro h i j hij
    exact funext fun w => h w hij

theorem N_le_B : C.N ≤ C.B := by
  intro g hg
  rw [C.mem_N_iff_toPi_mem_piUpper] at hg
  rw [C.mem_B_iff_toPi]
  exact (Subgroup.mem_pi _).mpr fun w _ =>
    (mem_upperTriangularSubgroup_iff _).mpr ((mem_upperUnipotent_iff _ _ _).mp
      ((Subgroup.mem_pi _).mp hg w trivial)).1

/-- **Bruhat normal form in the similitude group.** Every element of `C.G` is `u m v` with
`u, v ∈ N`, `m` monomial in every factor and `m v m⁻¹` lower unipotent. -/
theorem exists_normalForm (g : C.G) :
    ∃ u ∈ C.N, ∃ m : C.G, IsPiMonomial (C.toPi m) ∧ ∃ v ∈ C.N,
      C.toPi m * C.toPi v * (C.toPi m)⁻¹ ∈ piLower n C.unitary.B ∧ g = u * m * v := by
  obtain ⟨u, hu, m, hm, v, hv, hc, hg⟩ := pi_exists_normalForm (C.toPi g)
  have hθ := NormalFormFixed.fixed_of_normalForm (U := piUpper n C.unitary.B)
    (L := piLower n C.unitary.B) (Mon := {m | IsPiMonomial m})
    (fun hu hm hv hc hu' hm' hv' hc' h => pi_normalForm_unique hu hm hv hc hu' hm' hv' hc' h)
    C.twistPi (fun _ hx => C.twistPi_mem_piUpper hx) (fun _ hx => C.twistPi_mem_piLower hx)
    (fun _ hx => C.twistPi_isPiMonomial hx) (C.scalar_comm (C.multiplier g)⁻¹)
    (fun _ hx => isPiMonomial_mul (C.scalar_isPiMonomial _) hx) hu hm hv hc
    (by rw [← hg]; exact C.twistPi_toPi g)
  obtain ⟨hθu, hθm, hθv⟩ := hθ
  have hone (y : ∀ w, GeneralLinear n (C.unitary.B w)) (hy : C.twistPi y = y) :
      C.twistPi y = MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (1 : Sˣ)⁻¹) * y := by
    rw [hy, inv_one, map_one, map_one, one_mul]
  let uG : C.G := ⟨(MulEquiv.piUnits.symm u, 1), C.mem_similitudes_of_twistPi (hone u hθu)⟩
  let mG : C.G := ⟨(MulEquiv.piUnits.symm m, C.multiplier g),
    C.mem_similitudes_of_twistPi hθm⟩
  let vG : C.G := ⟨(MulEquiv.piUnits.symm v, 1), C.mem_similitudes_of_twistPi (hone v hθv)⟩
  have huG : C.toPi uG = u := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm u) = u
    exact MulEquiv.apply_symm_apply _ _
  have hmG : C.toPi mG = m := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm m) = m
    exact MulEquiv.apply_symm_apply _ _
  have hvG : C.toPi vG = v := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm v) = v
    exact MulEquiv.apply_symm_apply _ _
  refine ⟨uG, (C.mem_N_iff_toPi_mem_piUpper _).mpr (huG ▸ hu), mG, hmG ▸ hm, vG, (C.mem_N_iff_toPi_mem_piUpper _).mpr (hvG ▸ hv),
    by rw [hmG, hvG]; exact hc, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change g.val.1 = MulEquiv.piUnits.symm u * MulEquiv.piUnits.symm m * MulEquiv.piUnits.symm v
    rw [← map_mul, ← map_mul, ← hg]
    exact (MulEquiv.symm_apply_apply _ _).symm
  · change g.val.2 = 1 * C.multiplier g * 1
    rw [one_mul, mul_one]
    rfl

/-- Block-diagonal membership in a standard Levi, entrywise. -/
theorem mem_standardLevi_iff_entry (P : StandardLeviShape C.unitary) (g : C.G) :
    g ∈ C.standardLevi P ↔ ∀ (w : C.unitary.W) (i j : Fin n),
      (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
        (C.toPi g w).val i j = 0 := by
  rw [C.mem_standardLevi_iff]
  refine forall_congr' fun w => ?_
  let B := P.blocks w
  rw [mem_leviSubgroup_iff_offBlock_eq_zero]
  constructor
  · intro h i j hij
    obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
    change (C.matrixUnit g).val w (B.index k a) (B.index l b) = 0
    apply h k l a b
    simpa only [GeneralLinear.BlockShape.coordinateBlock, B, Equiv.symm_apply_apply] using hij
  · intro h k l a b hkl
    apply h (B.index k a) (B.index l b)
    change B.coordinateBlock (B.indexEquiv ⟨k, a⟩) ≠ B.coordinateBlock (B.indexEquiv ⟨l, b⟩)
    simpa only [GeneralLinear.BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hkl

/-- The diagonal matrix with the scalar `k + 1` on the `k`-th block of a standard Levi shape. -/
def blockScalar (P : StandardLeviShape C.unitary) : ∀ w, GeneralLinear n (C.unitary.B w) :=
  fun w => Iwasawa.diagonalUnits fun i =>
    Units.mk0 ((((P.blocks w).coordinateBlock i : ℕ) : C.unitary.B w) + 1)
      (Nat.cast_add_one_ne_zero _)

theorem blockScalar_ne_iff (P : StandardLeviShape C.unitary) (w : C.unitary.W) (i j : Fin n) :
    ((Units.mk0 ((((P.blocks w).coordinateBlock i : ℕ) : C.unitary.B w) + 1)
        (Nat.cast_add_one_ne_zero _) : (C.unitary.B w)ˣ) : C.unitary.B w) ≠
      (Units.mk0 ((((P.blocks w).coordinateBlock j : ℕ) : C.unitary.B w) + 1)
        (Nat.cast_add_one_ne_zero _) : (C.unitary.B w)ˣ) ↔
      (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j := by
  simp only [Units.val_mk0, ne_eq, add_left_inj, Nat.cast_inj, Fin.val_inj]

theorem mem_standardLevi_iff_comm (P : StandardLeviShape C.unitary) (g : C.G) :
    g ∈ C.standardLevi P ↔ C.blockScalar P * C.toPi g = C.toPi g * C.blockScalar P := by
  rw [C.mem_standardLevi_iff_entry, funext_iff]
  refine forall_congr' fun w => ?_
  constructor
  · intro h
    refine comm_diagonalUnits_of_eq_zero _ fun i j hij => h i j ?_
    exact (C.blockScalar_ne_iff P w i j).mp hij
  · intro h i j hij
    exact eq_zero_of_comm_diagonalUnits _ h ((C.blockScalar_ne_iff P w i j).mpr hij)

/-- The factors of the Bruhat normal form of an element of a standard Levi lie in the Levi. -/
theorem normalForm_mem_standardLevi (P : StandardLeviShape C.unitary) {g u m v : C.G}
    (hg : g ∈ C.standardLevi P) (hu : u ∈ C.N) (hm : IsPiMonomial (C.toPi m)) (hv : v ∈ C.N)
    (hc : C.toPi m * C.toPi v * (C.toPi m)⁻¹ ∈ piLower n C.unitary.B) (he : g = u * m * v) :
    u ∈ C.standardLevi P ∧ m ∈ C.standardLevi P ∧ v ∈ C.standardLevi P := by
  have hzmon : IsPiMonomial (C.blockScalar P) := fun w => isMonomial_diagonalUnits _
  have hgc := (C.mem_standardLevi_iff_comm P g).mp hg
  have hθ := NormalFormFixed.fixed_of_normalForm (U := piUpper n C.unitary.B)
    (L := piLower n C.unitary.B) (Mon := {m | IsPiMonomial m})
    (fun hu hm hv hc hu' hm' hv' hc' h => pi_normalForm_unique hu hm hv hc hu' hm' hv' hc' h)
    (MulAut.conj (C.blockScalar P))
    (fun x hx => (Subgroup.mem_pi _).mpr fun w _ =>
      diagonalUnits_conj_mem_upperUnipotent _ ((Subgroup.mem_pi _).mp hx w trivial))
    (fun x hx => (Subgroup.mem_pi _).mpr fun w _ =>
      diagonalUnits_conj_mem_lowerUnipotent _ ((Subgroup.mem_pi _).mp hx w trivial))
    (fun x hx => isPiMonomial_mul (isPiMonomial_mul hzmon hx) (isPiMonomial_inv hzmon))
    (z := 1) (fun x => by rw [one_mul, mul_one]) (fun x hx => by rwa [one_mul])
    ((C.mem_N_iff_toPi_mem_piUpper u).mp hu) hm ((C.mem_N_iff_toPi_mem_piUpper v).mp hv) hc (by
      rw [one_mul, ← map_mul, ← map_mul, ← he, MulAut.conj_apply, hgc, mul_inv_cancel_right])
  obtain ⟨h1, h2, h3⟩ := hθ
  rw [one_mul] at h2
  have hcomm {x : C.G} (hx : MulAut.conj (C.blockScalar P) (C.toPi x) = C.toPi x) :
      x ∈ C.standardLevi P := by
    rw [C.mem_standardLevi_iff_comm]
    rw [MulAut.conj_apply] at hx
    calc C.blockScalar P * C.toPi x =
        C.blockScalar P * C.toPi x * (C.blockScalar P)⁻¹ * C.blockScalar P := by
          rw [inv_mul_cancel_right]
      _ = C.toPi x * C.blockScalar P := by rw [hx]
  exact ⟨hcomm h1, hcomm h2, hcomm h3⟩

/-- The regular diagonal unit `diag(1, 2, …, 2^{n-1})` in each factor. -/
def regularUnit : C.H :=
  MulEquiv.piUnits.symm fun w => Iwasawa.diagonalUnits fun i : Fin n =>
    Units.mk0 ((2 : C.unitary.B w) ^ (i : ℕ)) (pow_ne_zero _ two_ne_zero)

theorem regularUnit_val (w : C.unitary.W) :
    (C.regularUnit : C.unitary.R) w =
      Matrix.diagonal fun i : Fin n => (2 : C.unitary.B w) ^ (i : ℕ) := by
  change (Iwasawa.diagonalUnits _ : GeneralLinear n (C.unitary.B w)).val = _
  rw [Iwasawa.diagonalUnits_val]
  rfl

/-- The regular element `diag(1, 2, …, 2^{n-1})` has multiplier `2^{n-1}`. -/
theorem regularUnit_mem (h2 : IsUnit (2 : S)) :
    (C.regularUnit, h2.unit ^ (n - 1)) ∈ C.adjoint.similitudes := by
  rw [AlgebraInvolution.mem_similitudes_iff]
  funext w
  ext i j
  change ((C.regularUnit : C.unitary.R) w * C.adjoint (C.regularUnit : C.unitary.R) w) i j =
    C.scalarMatrix ((h2.unit ^ (n - 1) : Sˣ) : S) w i j
  rw [C.regularUnit_val, Matrix.diagonal_mul, C.adjoint_entry, C.regularUnit_val,
    C.scalarMatrix_apply, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, map_ofNat]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, map_pow, map_ofNat, ite_eq_left rfl, Pi.pow_apply, Pi.ofNat_apply,
      ← pow_add]
    congr 1
    rw [Fin.val_rev]
    have := i.isLt
    omega
  · rw [Matrix.diagonal_apply_ne _ (fun h => hij (Fin.rev_injective h).symm), map_zero,
      mul_zero, ite_eq_right hij]

/-- The regular element as an element of the similitude group. -/
def regularElement (h2 : IsUnit (2 : S)) : C.G :=
  ⟨(C.regularUnit, h2.unit ^ (n - 1)), C.regularUnit_mem h2⟩

theorem toPi_regularElement_val (h2 : IsUnit (2 : S)) (w : C.unitary.W) :
    (C.toPi (C.regularElement h2) w).val =
      Matrix.diagonal fun i : Fin n => (2 : C.unitary.B w) ^ (i : ℕ) :=
  C.regularUnit_val w

theorem regularElement_mem_T (h2 : IsUnit (2 : S)) : C.regularElement h2 ∈ C.T := by
  rw [C.mem_T_iff_toPi]
  intro w
  rw [C.toPi_regularElement_val]
  exact Matrix.isDiag_diagonal _

theorem regularElement_injective (h2 : IsUnit (2 : S)) (w : C.unitary.W) :
    Function.Injective fun i => (C.toPi (C.regularElement h2) w).val i i := by
  intro i j hij
  simp only [C.toPi_regularElement_val, Matrix.diagonal_apply_eq] at hij
  have h : ((2 ^ (i : ℕ) : ℕ) : C.unitary.B w) = ((2 ^ (j : ℕ) : ℕ) : C.unitary.B w) := by
    push_cast
    exact hij
  exact Fin.ext (Nat.pow_right_injective le_rfl (Nat.cast_injective h))

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem toPi_injective : Function.Injective C.toPi :=
  MulEquiv.piUnits.injective.comp C.matrixUnit_injective

/-- The matrix model of the principal-series Borel data of the similitude group. -/
def principalSeriesMatrixModel (h2 : IsUnit (2 : S)) :
    C.principalSeriesBorel.MatrixModel n C.unitary.B where
  toHom := C.toPi
  injective := C.toPi_injective
  mem_M_iff := C.mem_T_iff_toPi
  mem_U_iff := C.mem_N_iff_toPi_mem_piUpper
  mem_P_iff := C.mem_B_iff_toPi
  regular := ⟨C.regularElement h2, C.regularElement_mem_T h2, C.regularElement_injective h2⟩
  bruhat g := by
    obtain ⟨u, hu, m, hm, v, hv, -, he⟩ := C.exists_normalForm g
    exact ⟨u, C.N_le_B hu, m, hm, v, C.N_le_B hv, he⟩

/-- The matrix model of the principal-series Borel data of a standard Levi subgroup. -/
def standardLeviMatrixModel (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary) :
    (C.standardLeviPrincipalSeriesBorel P).MatrixModel n C.unitary.B :=
  (C.principalSeriesMatrixModel h2).restrict _ (C.isClosed_standardLevi P)
    (C.torus_le_standardLevi P) fun g hg => by
      obtain ⟨u, hu, m, hm, v, hv, hc, he⟩ := C.exists_normalForm g
      obtain ⟨huL, hmL, hvL⟩ := C.normalForm_mem_standardLevi P hg hu hm hv hc he
      exact ⟨u, C.N_le_B hu, huL, m, hmL, hm, v, C.N_le_B hv, hvL, he⟩

end SimilitudeModel

end Langlands.BaseChange.Unitary
