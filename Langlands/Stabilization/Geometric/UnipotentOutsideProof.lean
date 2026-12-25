import Langlands.Stabilization.Geometric.UnipotentOutside
import Langlands.Stabilization.Geometric.UnipotentBoundedProof
import Langlands.Stabilization.Geometric.RationalUnipotentOrbitProof
import Langlands.GroupScheme.Rational.UnipotentPowerPolynomial
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Positive powers and the full outside level test -/

noncomputable section

open _root_.AlgebraicGeometry Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.UnipotentMatrix
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

section Powers

variable {k : Type u} [Field k] [CharZero k] {C : Component k} {x y : C.points}

theorem Component.Unipotent.pow (hx : C.Unipotent x) (n : ℕ) : C.Unipotent (x ^ n) := by
  intro m ρ
  obtain ⟨d, hd⟩ := hx m ρ
  let M := (ρ.rationalMatrix x : Matrix (Fin m) (Fin m) k)
  have h : (M - 1) ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  refine ⟨d + 1, ?_⟩
  rw [map_pow, Units.val_pow_eq_pow_val]
  have hpow := binomialPower_sub_one_pow k d _ h (n : k)
  rw [binomialPower_natCast k d _ h, show 1 + (M - 1) = M by abel] at hpow
  exact hpow

theorem Component.Unipotent.eq_of_pow_eq (hx : C.Unipotent x) (hy : C.Unipotent y)
    {n : ℕ} (hn : 0 < n) (he : x ^ n = y ^ n) : x = y := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  obtain ⟨m, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := C.G)
  obtain ⟨i, hi⟩ := hx m ρ
  obtain ⟨j, hj⟩ := hy m ρ
  have hx' := (unipotentMatrixPowerPolynomial k k (Fin m) (i+j) n hn (ρ.rationalMatrix x).val
    (pow_eq_zero_of_le (by omega : i ≤ i+j+1) hi)).2
  have hy' := (unipotentMatrixPowerPolynomial k k (Fin m) (i+j) n hn (ρ.rationalMatrix y).val
    (pow_eq_zero_of_le (by omega : j ≤ i+j+1) hj)).2
  apply ρ.rationalMatrix_injective
  apply Units.ext
  rw [← Units.val_pow_eq_pow_val, ← map_pow, he, map_pow, Units.val_pow_eq_pow_val] at hx'
  exact hx'.symm.trans hy'

theorem Component.Unipotent.isConj_pow_iff (hx : C.Unipotent x) (hy : C.Unipotent y)
    {n : ℕ} (hn : 0 < n) : IsConj (x ^ n) (y ^ n) ↔ IsConj x y := by
  refine ⟨fun h => ?_, IsConj.pow n⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g, (hx.conj g).eq_of_pow_eq hy hn ?_⟩
  rw [← map_pow, MulAut.conj_apply, hg]

private theorem power_return (R : Finset C.points)
    (hR : ∀ z, C.Unipotent z → ∃ y ∈ R, IsConj y z)
    (hx : C.Unipotent x) (K : Subgroup C.points) {N : ℕ} (hN : 0 < N) (hm : x ^ N ∈ K) :
    ∃ n : ℕ, 0 < n ∧ IsConj x (x ^ n) ∧ x ^ n ∈ K := by
  have h (i : ℕ) : ∃ y : R, IsConj y.val (x ^ (N ^ i)) := by
    obtain ⟨y, hy, hc⟩ := hR _ (hx.pow (N ^ i))
    exact ⟨⟨y, hy⟩, hc⟩
  choose f hf using h
  obtain ⟨i, j, hij, he⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨i, j, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hc : IsConj (x ^ (N ^ i)) (x ^ (N ^ j)) := (hf i).symm.trans (he.symm ▸ hf j)
  let d := j - i - 1
  refine ⟨N ^ (d+1), pow_pos hN _, ?_, ?_⟩
  · apply (hx.isConj_pow_iff (hx.pow _) (pow_pos hN i)).mp
    rwa [← pow_mul, ← pow_add, show d + 1 + i = j by unfold d; omega]
  · rw [pow_succ' N d, pow_mul]
    exact K.pow_mem hm _

end Powers

variable {F : Type u} [Field F] [NumberField F]

private theorem open_power (v : FinitePlace F) (C : Component (AtPlace F (.inr v)))
    (R : Finset C.points) (hR : ∀ x, C.Unipotent x → ∃ y ∈ R, IsConj y x)
    (x : C.points) (hx : C.Unipotent x) :
    letI := C.pointTopology
    ∀ K : Subgroup C.points, IsOpen (K : Set C.points) →
      ∃ n : ℕ, 0 < n ∧ IsConj x (x ^ n) ∧ x ^ n ∈ K := by
  let := C.pointTopology
  have := C.isTopologicalGroup_points
  intro K hK
  obtain ⟨L, hL, hl⟩ := (unipotentBounded (F := F)).1 v C x hx
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have h : ∃ᶠ n : ℕ in atTop, (⟨x, hl⟩ : L) ^ n ∈ K.comap L.subtype :=
    (mapClusterPt_one_atTop_pow (⟨x, hl⟩ : L)).frequently
      ((hK.preimage continuous_subtype_val).mem_nhds (K.comap L.subtype).one_mem)
  obtain ⟨n, hm, hn⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
  rw [Subgroup.mem_comap, map_pow] at hm
  exact power_return R hR hx K hn hm

/-- Remove the central unit, conjugate at the exceptional finite places, and
assemble the local choices into a single conjugator for the Jordan pair. -/
theorem unipotentOutside : UnipotentOutsideStatement.{u} := by
  constructor
  · intro k _ _ C x y n hn hx hy
    exact ⟨hx.pow n, hx.isConj_pow_iff hy hn⟩
  intro F _ _
  refine ⟨open_power, ?_⟩
  intro G Z ζ S T D a K ha hK V hR hint hu ho
  let := (G.component a.i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component a.i).G.X.hom
  obtain ⟨R⟩ := hR
  have h := rationalUnipotentOrbit D a K hK
  obtain ⟨z, hz, _⟩ := h.1.mp ha
  obtain ⟨ez, _, cmp, _⟩ := h.2.2 z.val hz
  rw [ez] at cmp
  let u := a.s⁻¹ * a.x
  have localConj (v : Place F) : ∃ b : PlaceGroupPoints F (G.component a.i).G v,
      (v ∉ V → b = 1) ∧ (v ∉ S → b * localSection u v * b⁻¹ ∈ K v) := by
    by_cases hs : v ∈ S
    · exact ⟨1, fun _ => rfl, fun hn => (hn hs).elim⟩
    by_cases hv : v ∈ V
    · cases v with
      | inl w => exact (hs (a.arch w)).elim
      | inr w =>
        let v : V := ⟨Sum.inr w, hv⟩
        let C := (G.localGroup v.val).component ((G.localization v.val).index a.i)
        let l := (G.localization v.val).component a.i
        let := C.pointTopology
        obtain ⟨n, _, hc, hm⟩ := open_power w C (R.reps v _) (R.covers v _)
          (l.onPoints u) (hu v hs) ((K v.val).comap l.toPlacePoints)
          ((ho v hs).preimage l.continuous_toPlacePoints)
        obtain ⟨b, hb⟩ := isConj_iff.mp hc
        refine ⟨l.toPlacePoints b, fun hn => (hn hv).elim, fun _ => ?_⟩
        rw [← hb, Subgroup.mem_comap, map_mul, map_mul, map_inv] at hm
        change l.toPlacePoints b * localSection u v.val * (l.toPlacePoints b)⁻¹ ∈ K v.val
        unfold localSection
        rw [← l.toPlacePoints_onPoints u]
        exact hm
    · refine ⟨1, fun _ => rfl, fun _ => ?_⟩
      have hzs : localSection a.s v ∈ K v := ez ▸ z.property v hs
      simpa only [u, one_mul, inv_one, mul_one, localSection, map_mul, map_inv] using
        (K v).mul_mem ((K v).inv_mem hzs) (hint v hs hv)
  choose b hb hmem using localConj
  have he : ∀ᶠ v in cofinite, b v = 1 :=
    Eventually.mono V.finite_toSet.compl_mem_cofinite fun v hv => hb v hv
  obtain ⟨g, hg⟩ := exists_atPlace_eq_of_eventually_one F (G.component a.i).G b he
  refine ⟨g, (cmp g).mpr ?_⟩
  intro v hv
  rw [hg]
  exact hmem v hv

end Langlands.Stabilization.Geometric
