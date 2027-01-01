import Langlands.Endoscopy.Weighted.DiagramCoverComparison
import Langlands.Endoscopy.Weighted.DiagramWallReflection
import Langlands.Endoscopy.Weighted.DiagramTorusActions

/-! # Lifting the Weyl action through the cocharacter quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry DiagramCentersProof DiagramAmbientRegular
  Langlands.LinearAlgebra.RootDatumEllipticDescent Function
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

namespace DiagramAmbient

variable (hb : T.θ.indexEquiv '' D.simple = D.simple)

include hb in
theorem project_coroot_eq {i j : D.I} (he : diagramRestriction C i = diagramRestriction C j) :
    T.π (D.datum.coroot i) = T.π (D.datum.coroot j) := by
  obtain ⟨n, rfl⟩ := ((C.sameCycle_iff hb).mpr he).exists_nat_pow_eq
  clear he
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coroot_indexEquiv]
    exact ih.trans (pi_twist T.quotient _).symm

variable [Fintype D.I]

private theorem cancel_nsmul {n : ℕ} (hn : n ≠ 0) {x y : D'.Y} (h : n • x = n • y) : x = y := by
  apply smul_right_injective D'.Y (Int.natCast_ne_zero.mpr hn)
  simpa only [Nat.cast_smul_eq_nsmul] using h

/-- On the quotient the product of orthogonal reflections subtracts one
multiple of the common projected highest coroot. -/
theorem wall_project_formula {r : Roots C} {j : D.I} (hj : j ∈ C.highestLifts r) (x : D.Y) :
    T.π ((C.wallReflection hb r).val.coweightEquiv x) = T.π x -
      D'.datum.toLinearMap (C.orbitAt hb r).χ (T.π x) • T.π (D.datum.coroot j) := by
  rw [C.wall_coweight, map_sub, map_sum, ← (C.norm_pair hb r).2,
    (C.highest_norms hb r).1, Submodule.coe_sum, map_sum, LinearMap.sum_apply, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [C.highest_fibre hj] at hk
  rw [map_zsmul, C.project_coroot_eq hb (C.mem_fibre.mp hk)]

/-- The lift of a wall reflection negates the projection of every coroot
in the indivisible restriction fibre. -/
theorem wall_project_coroot {r : Roots C} {i : D.I} (hi : diagramRestriction C i = r.val) :
    T.π ((C.wallReflection hb r).val.coweightEquiv (D.datum.coroot i)) =
      -T.π (D.datum.coroot i) := by
  let w := (C.wallReflection hb r).val.coweightEquiv
  have hc : w (C.corootNorm r).val = -(C.corootNorm r).val := by
    rw [(C.highest_norms hb r).2, Submodule.coe_sum, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => C.wall_coroot hb hj
  have hp : T.π (C.corootNorm r).val = (C.lifts r).card • T.π (D.datum.coroot i) := by
    rw [C.corootNorm_val, map_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj =>
      C.project_coroot_eq hb ((C.mem_lifts.mp hj).trans hi.symm)
  obtain ⟨j, hj⟩ := C.highest_nonempty r
  have hw : T.π (w (C.corootNorm r).val) =
      (C.lifts r).card • T.π (w (D.datum.coroot i)) := by
    rw [C.corootNorm_val, map_sum, map_sum, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold w
    rw [C.wall_project_formula hb hj, C.wall_project_formula hb hj,
      C.project_coroot_eq hb ((C.mem_lifts.mp hk).trans hi.symm)]
  have hpos : (C.lifts r).card ≠ 0 :=
    (Finset.card_pos.mpr ⟨i, C.mem_lifts.mpr hi⟩).ne'
  rw [hc, map_neg, hp, ← smul_neg] at hw
  exact cancel_nsmul hpos hw.symm

/-- The root and coroot factors need only be compatible with the target root datum. -/
theorem wall_project {r : Roots C} {i : D.I} (hi : diagramRestriction C i = r.val)
    (a : D'.I) {k f : ℕ} (hk : k ≠ 0)
    (hr : ∀ x, D'.datum.root' a (T.π x) = k • diagramRootSum (D := D) T.θ
      (minimalPeriod T.θ.indexEquiv i) i x)
    (hc : D'.datum.coroot a = f • T.π (D.datum.coroot i)) (y : D.Y) :
    T.π ((C.wallReflection hb r).val.coweightEquiv y) = D'.datum.coreflection a (T.π y) := by
  obtain ⟨j, hj⟩ := C.highest_nonempty r
  obtain ⟨χ, hχ⟩ := (existsUnique_norm T i).exists
  have hnorm : (C.orbitAt hb r).χ = χ := C.norm_eq_of_over hb (Or.inl hi) hχ
  have hz (x : D.Y) (hx : D'.datum.root' a (T.π x) = 0) :
      T.π ((C.wallReflection hb r).val.coweightEquiv x) = T.π x := by
    rw [hr, ← hχ, nsmul_eq_mul, mul_eq_zero] at hx
    rw [C.wall_project_formula hb hj, hnorm, hx.resolve_left (Int.ofNat_ne_zero.mpr hk), zero_smul, sub_zero]
  let c := f • D.datum.coroot i
  have hpc : T.π c = D'.datum.coroot a := (map_nsmul T.π f _).trans hc.symm
  have hwc : T.π ((C.wallReflection hb r).val.coweightEquiv c) = -D'.datum.coroot a := by
    unfold c
    rw [map_nsmul, map_nsmul, C.wall_project_coroot hb hi, smul_neg, hc]
  let m := D'.datum.root' a (T.π y)
  have h := hz ((2 : ℕ) • y - m • c) (by
    rw [map_sub, map_nsmul, map_zsmul, hpc, map_sub, map_nsmul, map_zsmul,
      RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same]
    simp [m, two_mul, mul_two])
  rw [map_sub, map_nsmul, map_zsmul, map_sub, map_nsmul, map_zsmul, hwc,
    map_sub, map_nsmul, map_zsmul, hpc] at h
  apply cancel_nsmul (show (2 : ℕ) ≠ 0 by decide)
  rw [smul_neg, sub_neg_eq_add] at h
  rw [RootPairing.coreflection_apply, smul_sub, two_smul ℕ (D'.datum.root' a (T.π y) • D'.datum.coroot a), ← sub_sub]
  exact eq_sub_of_add_eq h

end DiagramAmbient

namespace DiagramCoverTori.Rows
open LocalDuality Langlands.GroupScheme DiagramActionsProof

variable {F K : Type} [Field F] [Field K] [Algebra F K] {p a h b q v : DiagramPinned F K}
  {X : DiagramCoverTori D p a h b q v} (R : X.Rows)
  (hb : X.θ ∈ basedAutomorphisms D.datum D.base)

/-- The indivisible restriction specified by a row of the first cover. -/
def wallRoot (i : p.datum.I) : Roots R.evaluations.ambient :=
  ⟨diagramRestriction R.evaluations.ambient (R.ambient i), R.ambient i, R.indivisible i, rfl⟩

include R hb

/-- The Weyl group on the quotient lifts, element by element, to the original Weyl group. -/
theorem lift_weyl {w : p.datum.datum.Aut} (hw : w ∈ p.datum.datum.weylGroup) :
    ∃ u ∈ D.datum.weylGroup, ∀ y, X.π (u.coweightEquiv y) = w.coweightEquiv (X.π y) := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    let _ := Fintype.ofFinite D.I
    have hθ : X.maps.θ.indexEquiv '' D.simple = D.simple := by
      apply Set.ext
      intro j
      obtain ⟨l, rfl⟩ := X.maps.θ.indexEquiv.surjective j
      rw [X.maps.θ.indexEquiv.injective.mem_set_image]
      exact hb l
    let u := R.evaluations.ambient.wallReflection hθ (R.wallRoot i)
    refine ⟨u.val, u.property, fun y => ?_⟩
    rw [RootPairing.Equiv.reflection_coweightEquiv]
    exact R.evaluations.ambient.wall_project hθ (r := R.wallRoot i) (i := R.ambient i) rfl i
      (k := (R.row i).secondRootFactor * (R.row i).normFactor) (by cases R.row i <;> decide)
      (R.first i) (R.firstCoroot i) y
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u, hu, hx⟩ := ihx
    obtain ⟨v, hv, hy⟩ := ihy
    exact ⟨u * v, mul_mem hu hv, fun z => by
      rw [coweightEquiv_mul_apply, coweightEquiv_mul_apply, hy, hx]⟩

/-- Descent for the ordinary Galois action suffices to lift the pinned star action. -/
theorem starLifts_of_galois {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
    (hg : ∀ τ : K ≃ₐ[F] K, ∃ u : Γ, ∃ w ∈ D.datum.weylGroup, ∀ y,
      X.π ((w * σ u).coweightEquiv.symm y) =
        cocharacterLattice.galoisRepresentation F K p.pin.torus τ (X.π y)) :
    X.StarLifts σ Set.univ := by
  intro τ
  obtain ⟨u, w, hw, he⟩ := hg τ
  obtain ⟨s, hs⟩ := p.actualAction τ
  obtain ⟨t, ht, hp⟩ := R.lift_weyl hb s.property
  refine ⟨u, t⁻¹ * w, ?_, fun y => ?_⟩
  · rw [leviWeyl_univ]
    exact ⟨⟨_, mul_mem (inv_mem ht) hw⟩, rfl⟩
  rw [mul_assoc, cw_symm_mul, ← inv_coweightEquiv_apply, inv_inv, hp, he, ← hs,
    cw_symm_mul, LinearEquiv.apply_symm_apply]

open _root_.CategoryTheory _root_.AlgebraicGeometry

/-- A quotient induced by a torus map over the ground field. The source
monodromy contains the star operators in the indicated coordinates. -/
theorem starLifts_of_torus {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
    (s : DiagramPinned F K) (e : RootPairing.Equiv s.datum.datum D.datum)
    (f : s.pin.torus ⟶ p.pin.torus)
    (hp : ∀ y, X.π y = e.coweightEquiv y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
    (hs : ∀ τ : K ≃ₐ[F] K, ∃ u : Γ, ∀ y, e.coweightEquiv ((σ u).coweightEquiv.symm y) =
      (pinningStar s.pin τ).val.coweightEquiv.symm (e.coweightEquiv y)) :
    X.StarLifts σ Set.univ := by
  apply R.starLifts_of_galois hb
  intro τ
  obtain ⟨u, hu⟩ := hs τ
  obtain ⟨t, ht⟩ := s.actualAction τ
  have hi : ∀ i : s.datum.I, ∃ j : D.I,
      (∀ y, D.datum.root' j (e.coweightEquiv.symm y) = s.datum.datum.root' i y) ∧
      e.coweightEquiv.symm (s.datum.datum.coroot i) = D.datum.coroot j := by
    intro i
    refine ⟨e.indexEquiv i, e.root'_coweightEquiv i, ?_⟩
    rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  obtain ⟨w, hw, he⟩ := DiagramParabolicDirection.extend_weyl (A := s.datum) (G := D)
    e.coweightEquiv.symm hi t.property
  have hw' (y : D.Y) : e.coweightEquiv (w.coweightEquiv.symm y) =
      t.val.coweightEquiv.symm (e.coweightEquiv y) := by
    apply e.coweightEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply, ← he, LinearEquiv.symm_apply_apply]
  refine ⟨u, w, hw, fun y => ?_⟩
  rw [hp, hp, cw_symm_mul, hw', hu, ← cw_symm_mul, ht]
  exact (cocharacterLattice.galoisRepresentation_postcompose F K f τ (e.coweightEquiv y)).symm

end DiagramCoverTori.Rows
end Langlands.Endoscopy.Weighted
