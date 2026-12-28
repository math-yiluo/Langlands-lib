import Langlands.Stabilization.Geometric.Descent.StableUnitTranslations

/-! # Geometric central translations and the order of the component group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison StableComponentRatio
open TwistedElliptic (Geom Gal geometricPoint)

variable {F : Type u} [Field F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- Geometric central multipliers carrying `x` into the geometric class of `y`. -/
def geometricTranslations (i : Z.toGrp ⟶ G) (y x : rationalPoints G) : Set (Geom Z.toGrp) :=
  {z | IsConj (geometricPoint y) (geomMap i z * geometricPoint x)}

namespace CentralQuotient

variable (h : CentralQuotient i q) {x y : rationalPoints G}

include h in
theorem geometricTranslations_nonempty (hxy : IsConj (geometricPoint (rationalPoints.map q y))
    (geometricPoint (rationalPoints.map q x))) : (geometricTranslations i y x).Nonempty := by
  change IsConj (bar (rationalPoints.map q y)) (bar (rationalPoints.map q x)) at hxy
  rw [bar_map, bar_map] at hxy
  obtain ⟨d, hd⟩ := isConj_iff.mp hxy
  obtain ⟨g, rfl⟩ := surjective_geo h d
  have hk : gmap q (g * bar y * g⁻¹ * (bar x)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hd, mul_inv_cancel]
  obtain ⟨z, hz⟩ := (kernel_geo h _).mp hk
  refine ⟨z, isConj_iff.mpr ⟨g, ?_⟩⟩
  exact (mul_inv_eq_iff_eq_mul.mp hz.symm)

include h in
theorem central_isConj (z : Geom Z.toGrp) {a b : Geom G} (hab : IsConj a b) :
    IsConj (geomMap i z * a) (geomMap i z * b) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hab
  refine isConj_iff.mpr ⟨g, ?_⟩
  change g * (gmap i z * a) * g⁻¹ = gmap i z * b
  rw [← mul_assoc, ← (central_geo h z g).eq, mul_assoc (gmap i z) g, mul_assoc, hg]

variable [CharZero F]

/-- Geometric order, including components which need not be rational. -/
def geometricComponentOrder (hQ : IsConnectedReductive Q) (a : rationalPoints Q) : ℕ :=
  Nat.card (Geom (Components.model (fullCentralizer hQ a).group).group)

theorem geometricComponentOrder_ne_zero (hQ : IsConnectedReductive Q) (a : rationalPoints Q) :
    geometricComponentOrder hQ a ≠ 0 := by
  let m := Components.model (fullCentralizer hQ a).group
  let : Finite (rationalPoints (baseChanged F (AlgebraicClosure F) m.group)) :=
    (m.extend (AlgebraicClosure F)).finite_points
  let : Finite (Geo m.group) := Finite.of_equiv _ (eps m.group).toEquiv
  exact Nat.card_pos (α := Geo m.group) |>.ne'

/-- The geometric commutator on the preimage of a full centralizer is killed
by the order of the geometric component group downstairs. -/
theorem comm_pow_componentOrder (x : rationalPoints G) (g : Geom G)
    (hg : comm x g ∈ (gmap i).range) :
    comm x g ^ geometricComponentOrder h.target (rationalPoints.map q x) = 1 := by
  let a := rationalPoints.map q x
  let D := fullCentralizer h.target a
  let P := Components.model D.group
  let n := geometricComponentOrder h.target a
  have hd : gmap q g ∈ (SubgroupFunctor.range D.hom).carrier (Ω F) := by
    rw [mem_full_geo, ← comm_eq_one_iff, ← gmap_comm]
    exact (kernel_geo h _).mpr hg
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp hd
  have he : gmap q g = gmap D.hom c := hc.symm
  have hpow (k : ℕ) : comm x (g ^ k) = comm x g ^ k := by
    induction k with
    | zero => simp [StableComponentRatio.comm]
    | succ k ih => rw [pow_succ', comm_mul x (comm_commute h x he), ih, pow_succ']
  change comm x g ^ n = 1
  rw [← hpow, comm_eq_one_iff]
  apply geomNeutral_commute (hG := h.source)
  rw [geomNeutral, (rationalComponentRatio F Z G Q i q h x).1, range_descendantι]
  change gmap q (g ^ n) ∈ (SubgroupFunctor.range (neutralι h.target a)).carrier (Ω F)
  rw [map_pow, he, ← map_pow, neutral_D_iff h x, map_pow]
  let : Finite (rationalPoints (baseChanged F (AlgebraicClosure F) P.group)) :=
    (P.extend (AlgebraicClosure F)).finite_points
  let : Finite (Geo P.group) := Finite.of_equiv _ (eps P.group).toEquiv
  exact pow_card_eq_one' (G := Geo P.group) (x := gmap P.proj c)

/-- A geometric multiplier of a single class is torsion. -/
theorem geometric_stabilizer_pow {z : Geom Z.toGrp} (hz : z ∈ geometricTranslations i x x) :
    z ^ geometricComponentOrder h.target (rationalPoints.map q x) = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hz
  have he : comm x g⁻¹ = gmap i z := by
    change g * bar x * g⁻¹ = gmap i z * bar x at hg
    rw [StableComponentRatio.comm, inv_inv, hg, mul_inv_cancel_right]
  apply gmap_injective_of_closed i h.closed
  rw [map_pow, map_one, ← he]
  exact h.comm_pow_componentOrder x g⁻¹ ⟨z, he.symm⟩

/-- The same power of a multiplier between two rational lifts descends to the
rational torus. Neither full centralizer has to be connected. -/
theorem geometric_translation_pow {z : Geom Z.toGrp} (hz : z ∈ geometricTranslations i y x) :
    ∃ w : rationalPoints Z.toGrp,
      geometricPoint w = z ^ geometricComponentOrder h.target (rationalPoints.map q x) := by
  have := h.induced.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  apply descend
  intro σ
  have hs : IsConj (bar y) (gmap i (conj σ z) * bar x) := by
    have ht := (conj (H := G) σ).map_isConj (show IsConj (bar y) (gmap i z * bar x) from hz)
    rwa [map_mul, conj_bar, conj_map, conj_bar] at ht
  have ht : IsConj (gmap i z * bar x) (gmap i (conj σ z) * bar x) := IsConj.trans (IsConj.symm hz) hs
  have hk : z⁻¹ * conj σ z ∈ geometricTranslations i x x := by
    have he := h.central_isConj z⁻¹ ht
    change IsConj (gmap i z⁻¹ * (gmap i z * bar x)) (gmap i z⁻¹ * (gmap i (conj σ z) * bar x)) at he
    rw [map_inv, inv_mul_cancel_left, ← mul_assoc, ← map_inv, ← map_mul] at he
    exact he
  have hm := h.geometric_stabilizer_pow hk
  rw [mul_pow, inv_pow, inv_mul_eq_one] at hm
  rw [map_pow, hm]

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
