import Langlands.Stabilization.Geometric.Descent.GeometricTranslation
import Langlands.Stabilization.Geometric.Descent.CentralPowerClasses
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeFiniteTorsion
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.GroupScheme.Cartier.AlgClosedCharacterSeparation

/-! # Geometric multipliers of bounded lifts modulo central units -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open GroupScheme.GaloisPointComparison StableComponentRatio Global
open TwistedElliptic (Geom geometricPoint)

variable {F : Type u} [Field F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- Finiteness on geometric points follows from the scheme-theoretic torsion kernel. -/
theorem finite_geometric_torsion (hZ : RelativeMultiplicativeType.IsMultiplicativeType Z.toGrp)
    {n : ℕ} (hn : n ≠ 0) :
    Finite (powMonoidHom (α := Geom Z.toGrp) n).ker := by
  let T := hZ.torsion n
  let L := AlgebraicClosure F
  have : IsFinite T.X.hom := hZ.torsion_isFinite n (Nat.pos_of_ne_zero hn)
  have : IsFinite (baseChanged F L T).X.hom := by
    change IsFinite (Limits.pullback.snd T.X.hom (baseMap F L))
    infer_instance
  let : Finite (rationalPoints (baseChanged F L T)) := Cartier.finite_points _
  let : Finite (Geo T) := Finite.of_equiv _ (eps T).toEquiv
  apply Set.finite_coe_iff.mpr
  refine (Set.finite_range (gmap (hZ.torsionι n))).subset ?_
  intro z hz
  exact ((hZ.existsUnique_torsion_lift_iff n (Ω F) z).mpr hz).exists

variable [NumberField F] {S : Finset (Place F)} {K : Levels G} {x y : rationalPoints G}

theorem BoundedOutside.pow (hx : BoundedOutside S x) (n : ℕ) : BoundedOutside S (x ^ n) := by
  intro v hv
  obtain ⟨U, hu, h⟩ := hx v hv
  exact ⟨U, hu, by simpa only [localSection, map_pow] using U.pow_mem h n⟩

/-- The rational central units as geometric points of the kernel torus. -/
def geometricUnits (S : Finset (Place F)) (i : Z.toGrp ⟶ G) (K : Levels G) :
    centralUnits S i K →* Geom Z.toGrp where
  toFun u := geometricPoint u.val
  map_one' := bar_one
  map_mul' a b := bar_mul a.val b.val

namespace CentralQuotient

variable (h : CentralQuotient i q)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hx : BoundedOutside S x) (hy : BoundedOutside S y)

include h hS hK hx hy in
theorem unit_of_geometric_translation {w : rationalPoints Z.toGrp}
    (hw : geometricPoint w ∈ geometricTranslations i y x) : w ∈ centralUnits S i K := by
  let := h.source.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have he : IsConj (bar y) (bar (rationalPoints.map i w * x)) := by
    rw [bar_mul, bar_map]
    exact hw
  apply (mem_centralUnits_iff_bounded h.central hS hK w).mpr
  intro v hv
  obtain ⟨U, hu, hwv⟩ := (hy.geometric h.source he) v hv
  obtain ⟨V, hv', hxv⟩ := hx v hv
  let a := localSection (rationalPoints.map i w) v
  let b := localSection x v
  have hc : Commute (a * b) b⁻¹ :=
    (localSection_commute h.central w v _).mul_left (Commute.refl b).inv_right
  have hab : a * b ∈ U := by simpa only [a, b, localSection, map_mul] using hwv
  simpa only [mul_inv_cancel_right] using compact_subgroup_mul hc hu hv' hab (V.inv_mem hxv)

include hS hK hx hy in
theorem geometric_translation_class {z : Geom Z.toGrp} (hz : z ∈ geometricTranslations i y x) :
    QuotientGroup.mk' (geometricUnits S i K).range z ∈
      powerClasses (geometricUnits S i K) (geometricComponentOrder h.target (rationalPoints.map q x)) := by
  let n := geometricComponentOrder h.target (rationalPoints.map q x)
  obtain ⟨w, hw⟩ := h.geometric_translation_pow hz
  have hw' : geometricPoint w ∈ geometricTranslations i (y ^ n) (x ^ n) := by
    change IsConj (bar (y ^ n)) (gmap i (geometricPoint w) * bar (x ^ n))
    have hm (u : rationalPoints G) : bar (u ^ n) = bar u ^ n := by simp only [bar, map_pow]
    rw [hm, hm, hw, map_pow, ← (central_geo h z (bar x)).mul_pow]
    exact IsConj.pow n hz
  rw [mem_powerClasses]
  exact ⟨⟨w, h.unit_of_geometric_translation hS hK (hx.pow n) (hy.pow n) hw'⟩, hw⟩

include h hS hK hx in
theorem finite_geometric_translation_classes [Group.FG (centralUnits S i K)] :
    {c | ∃ y : rationalPoints G, BoundedOutside S y ∧ ∃ z ∈ geometricTranslations i y x,
      QuotientGroup.mk' (geometricUnits S i K).range z = c}.Finite := by
  have hn := geometricComponentOrder_ne_zero h.target (rationalPoints.map q x)
  have ht := finite_geometric_torsion h.induced.isTorus.isRelativeTorus.isMultiplicativeType hn
  refine (Set.finite_coe_iff.mp (finite_powerClasses (geometricUnits S i K) hn ht)).subset ?_
  rintro c ⟨y, hy, z, hz, rfl⟩
  exact h.geometric_translation_class hS hK hx hy hz

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
