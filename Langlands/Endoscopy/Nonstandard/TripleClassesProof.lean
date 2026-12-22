import Langlands.Endoscopy.Nonstandard.TripleClasses
import Langlands.Endoscopy.Weighted.DiagramLieParameterProof
import Langlands.Endoscopy.Weighted.ToralCentralizersProof

/-! # Stable regular Lie classes for a nonstandard pair: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open GroupScheme Weighted Langlands.Ngo.Nonstandard

namespace TripleClassesProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-! ### The torus map of a pair -/

section Torus

variable {A B : DiagramPinned F K} [CharZero K] (T : LeviTriple A B)

/-- Root hyperplanes correspond under the torus map. -/
theorem regular_iff (X : ToralPoint A.datum K) :
    ToralRegular X ↔ ToralRegular (T.lieMap X) := by
  obtain ⟨σ, hσ⟩ := exists_matching_lines T.j
  unfold ToralRegular
  rw [σ.surjective.forall]
  exact forall_congr' fun j =>
    not_congr (toralTransport_zero_iff (DiagramCartanProof.toralUnits T.j K) X (hσ j))

/-- The torus map identifies the full Weyl orbits. -/
theorem orbit_iff (X X' : ToralPoint A.datum K) :
    toralOrbit Set.univ X = toralOrbit Set.univ X' ↔
      toralOrbit Set.univ (T.lieMap X) = toralOrbit Set.univ (T.lieMap X') := by
  obtain ⟨σ, hσ⟩ := exists_matching_lines T.j
  exact DiagramCartanProof.transport_orbit_iff σ hσ (DiagramCartanProof.toralUnits T.j K) X X'

/-- Automorphisms of the character lattices intertwined by the rational pullback,
together with an additive change of values, commute with the torus map. -/
theorem lieMap_changePoint (a : A.datum.X ≃ₗ[ℤ] A.datum.X) (b : B.datum.X ≃ₗ[ℤ] B.datum.X)
    (hab : DiagramCartanProof.Intertwines T.j a b) (s : K →ₗ[ℤ] K) (X : ToralPoint A.datum K) :
    T.lieMap (changePoint a s X) = changePoint b s (T.lieMap X) := by
  change toralTransport T.j K (DiagramCartanProof.toralUnits T.j K) (s.comp (weylPoint a X)) =
    s.comp (weylPoint b (toralTransport T.j K (DiagramCartanProof.toralUnits T.j K) X))
  rw [toralTransport_postcomp (DiagramCartanProof.toralUnits T.j K)
      (DiagramCartanProof.toralUnits T.j K) s,
    DiagramCartanProof.transport_weylPoint (DiagramCartanProof.toralUnits T.j K) X hab]

/-- The ordinary Galois actions on the two character lattices commute with the torus map. -/
theorem lieMap_galois (σ : K ≃ₐ[F] K) (X : ToralPoint A.datum K) :
    T.lieMap (changePoint (A.pin.galoisAction σ).weightEquiv
        σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X) =
      changePoint (B.pin.galoisAction σ).weightEquiv
        σ.toAddEquiv.toAddMonoidHom.toIntLinearMap (T.lieMap X) :=
  lieMap_changePoint T _ _ (T.galois σ).2.2.1 _ X

/-- Galois invariance of the full Weyl orbit corresponds under the torus map. -/
theorem fixed_iff (X : ToralPoint A.datum K) :
    IsFixedToralClass A.pin X ↔ IsFixedToralClass B.pin (T.lieMap X) := by
  rw [DiagramLieParameterProof.isFixedToralClass_iff,
    DiagramLieParameterProof.isFixedToralClass_iff]
  refine forall_congr' fun σ => ?_
  rw [StableToralClassProof.orbit_star, StableToralClassProof.orbit_star, orbit_iff T,
    lieMap_galois T σ X]

end Torus

/-! ### Classes from a comparison of toral points -/

/-- A bijection of geometric toral points which preserves and reflects
regularity, Galois invariance of the full Weyl orbit and equality of full Weyl orbits. -/
structure ToralComparison (A B : DiagramPinned F K) where
  /-- The underlying bijection of toral points. -/
  toEquiv : ToralPoint A.datum K ≃ ToralPoint B.datum K
  regular : ∀ X, ToralRegular X ↔ ToralRegular (toEquiv X)
  fixed : ∀ X, IsFixedToralClass A.pin X ↔ IsFixedToralClass B.pin (toEquiv X)
  orbit : ∀ X X', toralOrbit Set.univ X = toralOrbit Set.univ X' ↔
    toralOrbit Set.univ (toEquiv X) = toralOrbit Set.univ (toEquiv X')

/-- The comparison given by the torus map of a pair. -/
def ofLeviTriple [CharZero K] {A B : DiagramPinned F K} (T : LeviTriple A B) :
    ToralComparison A B where
  toEquiv := T.lieMap.toEquiv
  regular := regular_iff T
  fixed := fixed_iff T
  orbit := orbit_iff T

/-- A regular geometric parameter of a class. -/
def param {A : DiagramPinned F K} (C : RegularStableClass A) : ToralPoint A.datum K :=
  C.2.2.choose

theorem param_regular {A : DiagramPinned F K} (C : RegularStableClass A) :
    ToralRegular (param C) :=
  C.2.2.choose_spec.1

theorem val_eq {A : DiagramPinned F K} (C : RegularStableClass A) :
    C.val = stableToralClass A.pin (param C) :=
  C.2.2.choose_spec.2

theorem mem_param {A : DiagramPinned F K} {C : RegularStableClass A} {Y : A.lie}
    (hY : Y ∈ C.val) : Y ∈ stableToralClass A.pin (param C) := by
  rw [← val_eq C]
  exact hY

namespace ToralComparison

variable {A B : DiagramPinned F K}

/-- The inverse comparison. -/
def symm (L : ToralComparison A B) : ToralComparison B A where
  toEquiv := L.toEquiv.symm
  regular X := by
    have h := L.regular (L.toEquiv.symm X)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  fixed X := by
    have h := L.fixed (L.toEquiv.symm X)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  orbit X X' := by
    have h := L.orbit (L.toEquiv.symm X) (L.toEquiv.symm X')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

variable [CharZero F] [IsAlgClosure F K] (L : ToralComparison A B)

/-- A regular parameter with a rational point is carried to a regular
parameter with a rational point when the second group is quasi-split. -/
theorem nonempty_image (hB : IsQuasiSplit B.group) {X : ToralPoint A.datum K}
    (hX : ToralRegular X) (hne : (stableToralClass A.pin X).Nonempty) :
    (stableToralClass B.pin (L.toEquiv X)).Nonempty := by
  obtain ⟨Y, hY⟩ := hne
  exact (stableToralClassRational B.pin _ ((L.regular X).mp hX)).2.1 hB
    ((L.fixed X).mp (StableToralClassProof.fixed_of_mem A.pin hY))

/-- The class of the transported parameter. -/
def classMap (hB : IsQuasiSplit B.group) (C : RegularStableClass A) : RegularStableClass B :=
  ⟨stableToralClass B.pin (L.toEquiv (param C)),
    L.nonempty_image hB (param_regular C) (by rw [← val_eq C]; exact C.2.1),
    L.toEquiv (param C), (L.regular _).mp (param_regular C), rfl⟩

theorem classMap_val (hB : IsQuasiSplit B.group) (C : RegularStableClass A) :
    (L.classMap hB C).val = stableToralClass B.pin (L.toEquiv (param C)) :=
  rfl

/-- The value of the class map is characterized on every pair of rational representatives. -/
theorem classMap_eq_iff (hB : IsQuasiSplit B.group) (C : RegularStableClass A)
    (D : RegularStableClass B) {Y : A.lie} (hY : Y ∈ C.val) {Z : B.lie} (hZ : Z ∈ D.val) :
    L.classMap hB C = D ↔ ∃ X, ToralRegular X ∧ Y ∈ stableToralClass A.pin X ∧
      Z ∈ stableToralClass B.pin (L.toEquiv X) := by
  constructor
  · intro h
    refine ⟨param C, param_regular C, mem_param hY, ?_⟩
    rw [← classMap_val L hB C, h]
    exact hZ
  · rintro ⟨X, -, hYX, hZX⟩
    apply Subtype.ext
    have ho : toralOrbit Set.univ (L.toEquiv (param C)) = toralOrbit Set.univ (L.toEquiv X) :=
      (L.orbit _ _).mp (StableToralClassProof.orbit_eq_of_mem A.pin (mem_param hY) hYX)
    rw [classMap_val, DiagramLieParameterProof.stableToralClass_eq_of_orbit B.pin ho, val_eq D]
    exact DiagramLieParameterProof.stableToralClass_eq_of_orbit B.pin
      (StableToralClassProof.orbit_eq_of_mem B.pin hZX (mem_param hZ))

/-- Class maps of mutually inverse comparisons are mutually inverse. -/
theorem classMap_classMap (L' : ToralComparison B A) (hinv : ∀ X, L'.toEquiv (L.toEquiv X) = X)
    (hA : IsQuasiSplit A.group) (hB : IsQuasiSplit B.group) (C : RegularStableClass A) :
    L'.classMap hA (L.classMap hB C) = C := by
  obtain ⟨Y, hY⟩ := (L.classMap hB C).2.1
  obtain ⟨Z, hZ⟩ := C.2.1
  refine (L'.classMap_eq_iff hA _ C hY hZ).mpr
    ⟨L.toEquiv (param C), (L.regular _).mp (param_regular C), hY, ?_⟩
  rw [hinv]
  exact mem_param hZ

/-- The bijection of regular stable classes defined by a comparison. -/
def classEquiv (hA : IsQuasiSplit A.group) (hB : IsQuasiSplit B.group) :
    RegularStableClass A ≃ RegularStableClass B where
  toFun := L.classMap hB
  invFun := L.symm.classMap hA
  left_inv := L.classMap_classMap L.symm (fun X => L.toEquiv.symm_apply_apply X) hA hB
  right_inv := L.symm.classMap_classMap L (fun X => L.toEquiv.apply_symm_apply X) hB hA

end ToralComparison

end TripleClassesProof

open TripleClassesProof in
/-- Waldspurger §1.7: the torus map of a pair identifies regularity, fixed
orbits and orbits, and induces a unique bijection of regular stable classes
characterized on all pairs of rational representatives. -/
theorem tripleClasses : TripleClassesStatement := by
  intro F K _ _ _ _ _ _ A B T
  let L : ToralComparison A B := ofLeviTriple T
  refine ⟨regular_iff T, fixed_iff T, orbit_iff T,
    ⟨L.classEquiv T.first T.second, ?_, ?_⟩⟩
  · intro C D Y hY Z hZ
    exact L.classMap_eq_iff T.second C D hY hZ
  · intro e he
    apply Equiv.ext
    intro C
    obtain ⟨Y, hY⟩ := C.2.1
    obtain ⟨Z, hZ⟩ := (e C).2.1
    exact ((L.classMap_eq_iff T.second C (e C) hY hZ).mpr ((he C (e C) Y hY Z hZ).mp rfl)).symm

end Langlands.Endoscopy.Nonstandard
