import Langlands.Endoscopy.Weighted.FacetMotionFiniteLift

/-! # Smooth equations for finite transporters on an integral model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.FiniteTransporter

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] [Algebra O K]
    [IsFractionRing O K] {H : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel O K H)

/-- The integral sections subject to the condition are the points of a smooth
closed subscheme, specified by an ideal in the model's coordinate algebra. -/
def SmoothCondition (P : M.integralSections → Prop) : Prop :=
  ∃ I : Ideal (Lie.coordinateAlgebra M.group), Algebra.Smooth O (Lie.coordinateAlgebra M.group ⧸ I) ∧
    ∀ s : M.integralSections, P s ↔ I ≤ RingHom.ker
      (Lie.pointCoordinates M.group (AffineWeil.sectionsCoeffEquiv O M.group s)).toRingHom

/-- Transport between two homomorphisms from a finite group of invertible
order is a smooth closed condition. -/
theorem smooth_group {W : Type v} [Group W] [Finite W] (hM : M.IsSmooth)
    (hn : IsUnit (Nat.card W : O)) (a b : W →* M.integralSections) :
    SmoothCondition M (fun x => ∀ w, x * a w = b w * x) := by
  let e := AffineWeil.sectionsCoeffEquiv O M.group
  let A := e.toMonoidHom.comp a
  let B := e.toMonoidHom.comp b
  have : Smooth M.group.X.hom := hM
  have : Algebra.Smooth O (Lie.coordinateAlgebra M.group) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth M.group
  obtain ⟨I, hI, hfix⟩ := FixedWeil.exists_smooth_fixedIdeal (pull A B) (pull_mul A B) hn
  refine ⟨I, hI, fun s => ?_⟩
  change (∀ w, s * a w = b w * s) ↔ I ≤ RingHom.ker (Lie.pointCoordinates M.group (e s)).toRingHom
  rw [hfix]
  apply forall_congr'
  intro w
  rw [pull_comp, Equiv.apply_eq_iff_eq, act, Algebra.ofId_self,
    Lie.affineMap_id, Lie.affineMap_id, mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    have he := congrArg e h.symm
    rw [map_mul, map_mul] at he
    exact he
  · intro h
    apply e.injective
    rw [map_mul, map_mul]
    exact h.symm

/-- One can impose a finite list of commuting pairs of torsion sections.
Only a common exponent invertible on the base is required. -/
theorem smooth_commuting {J : Type v} [Finite J] (hM : M.IsSmooth) {n : ℕ}
    (hn : IsUnit (n : O)) (a b : J → M.integralSections)
    (hc : ∀ i j, Commute (a i, b i) (a j, b j)) (hp : ∀ i, (a i, b i) ^ n = 1) :
    SmoothCondition M (fun x => ∀ i, x * a i = b i * x) := by
  classical
  let := Fintype.ofFinite J
  let U := M.integralSections × M.integralSections
  let D (i : J) : Subgroup U := Subgroup.zpowers (a i, b i)
  have hD : Pairwise fun i j : J => ∀ x y : U, x ∈ D i → y ∈ D j → Commute x y := by
    intro i j _ x y hx hy
    obtain ⟨p, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨q, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((hc i j).zpow_left p).zpow_right q
  let T := ∀ i, D i
  let φ : T →* U := Subgroup.noncommPiCoprod hD
  have hφ : φ.range = ⨆ i, D i := Subgroup.noncommPiCoprod_range
  have hcard : Nat.card T ∣ n ^ Fintype.card J := by
    change Nat.card (∀ i, D i) ∣ _
    rw [Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    change Nat.card (Subgroup.zpowers (a i, b i)) ∣ n
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr (hp i)
  have ht : IsUnit (Nat.card T : O) := by
    apply isUnit_of_dvd_unit (map_dvd (Nat.castRingHom O) hcard)
    change IsUnit ((n ^ Fintype.card J : ℕ) : O)
    rw [Nat.cast_pow]
    exact hn.pow _
  have : Finite T := Nat.finite_of_card_ne_zero fun h => ht.ne_zero (by rw [h, Nat.cast_zero])
  let p : U →* M.integralSections := MonoidHom.fst _ _
  let q : U →* M.integralSections := MonoidHom.snd _ _
  have he : (fun x : M.integralSections => ∀ i, x * a i = b i * x) =
      (fun x : M.integralSections => ∀ w, x * (p.comp φ) w = (q.comp φ) w * x) := by
    funext x
    let R := ((MulAut.conj x).toMonoidHom.comp p).eqLocus q
    have hr (z : U) : z ∈ R ↔ x * z.1 = z.2 * x := mul_inv_eq_iff_eq_mul
    apply propext
    trans φ.range ≤ R
    · rw [hφ, iSup_le_iff]
      exact forall_congr' fun i => (hr (a i, b i)).symm.trans Subgroup.zpowers_le.symm
    · constructor
      · exact fun h w => (hr (φ w)).mp (h ⟨w, rfl⟩)
      · rintro h z ⟨w, rfl⟩
        exact (hr _).mpr (h w)
  rw [he]
  exact smooth_group M hM ht _ _

end Langlands.Endoscopy.Weighted.Facet.FiniteTransporter
