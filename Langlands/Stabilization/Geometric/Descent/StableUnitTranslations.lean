import Langlands.Stabilization.Geometric.Descent.BoundedConjugacy
import Langlands.Stabilization.Geometric.Descent.StableComponentRatioProof

/-! # The central units transporting two bounded stable lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme hiding geometricPoint
open Global TwistedElliptic

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {K : Levels G}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q} {x y : rationalPoints G}

namespace CentralQuotient

variable (h : CentralQuotient i q)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hx : BoundedOutside S x) (hy : BoundedOutside S y)

include hS hK hx hy in
theorem stableTranslations_subset_units :
    stableTranslations i h.source x y ⊆ centralUnits S i K := by
  let := h.source.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro z hz
  have he : StableConjugate h.source x (rationalPoints.map i z * y) := hz
  apply (mem_centralUnits_iff_bounded h.central hS hK z).mpr
  intro v hv
  obtain ⟨U, hu, hzv⟩ := (he.bounded_iff.mp hx) v hv
  obtain ⟨V, hv', hyv⟩ := hy v hv
  let a := localSection (rationalPoints.map i z) v
  let b := localSection y v
  have hc : Commute (a * b) b⁻¹ :=
    (localSection_commute h.central z v _).mul_left (Commute.refl b).inv_right
  have hab : a * b ∈ U := by simpa only [a, b, localSection, map_mul] using hzv
  simpa only [mul_inv_cancel_right] using compact_subgroup_mul hc hu hv' hab (V.inv_mem hyv)

/-- The units carrying the second lift into the stable class of the first. -/
def unitTranslations (S : Finset (Place F)) (K : Levels G) (x y : rationalPoints G) :=
  {z : centralUnits S i K // z.val ∈ stableTranslations i h.source x y}

include hS hK hx hy in
theorem nonempty_unitTranslations_iff : Nonempty (h.unitTranslations S K x y) ↔
    StableConjugate h.target (rationalPoints.map q x) (rationalPoints.map q y) := by
  rw [← h.stableTranslations_nonempty_iff rationalComponentRatio x y]
  exact ⟨fun ⟨z⟩ => ⟨_, z.property⟩, fun ⟨z, hz⟩ =>
    ⟨⟨⟨z, h.stableTranslations_subset_units hS hK hx hy hz⟩, hz⟩⟩⟩

/-- Central units stabilizing the geometric class. -/
def stableUnitStabilizer (S : Finset (Place F)) (K : Levels G) (x : rationalPoints G) :
    Subgroup (centralUnits S i K) :=
  (extendedClassStabilizer h.central x (AlgebraicClosure F)).subgroupOf (centralUnits S i K)

variable (hc : IsConnectedReductive (fullCentralizer h.source x).group)

include hc in
theorem mem_stableUnitStabilizer (z : centralUnits S i K) :
    z ∈ h.stableUnitStabilizer S K x ↔ z.val ∈ stableTranslations i h.source x x := by
  rw [stableTranslations_self h.central h.source x hc]
  exact Iff.rfl

include hS hK hx hc in
theorem extended_le_units :
    extendedClassStabilizer h.central x (AlgebraicClosure F) ≤ centralUnits S i K := by
  intro z hz
  apply h.stableTranslations_subset_units hS hK hx hx
  rw [stableTranslations_self h.central h.source x hc]
  exact hz

/-- Restriction to the units loses no elements of the full component scheme's
rational point group. -/
def stableUnitEquiv (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hx : BoundedOutside S x)
    (hc : IsConnectedReductive (fullCentralizer h.source x).group) :
    StableComponents h.target (rationalPoints.map q x) ≃* h.stableUnitStabilizer S K x :=
  (stableComponentRatio F Z G Q i q h x hc.connectedSpace).choose.trans
    (Subgroup.subgroupOfEquivOfLe (h.extended_le_units hS hK hx hc)).symm

include hS hK hx hc in
theorem stableUnitEquiv_val (d : StableComponents h.target (rationalPoints.map q x)) :
    (h.stableUnitEquiv hS hK hx hc d).val.val =
      ((stableComponentRatio F Z G Q i q h x hc.connectedSpace).choose d).val := by
  let e := Subgroup.subgroupOfEquivOfLe (h.extended_le_units hS hK hx hc)
  exact congrArg Subtype.val (e.apply_symm_apply
    ((stableComponentRatio F Z G Q i q h x hc.connectedSpace).choose d))

omit [NumberField F] in
include h in
private theorem translate_geometric (z : rationalPoints Z.toGrp)
    (ht : IsConj (geometricPoint x) (geometricPoint y)) :
    IsConj (geometricPoint (rationalPoints.map i z * x))
      (geometricPoint (rationalPoints.map i z * y)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp ht
  have hz : Commute (geometricPoint (rationalPoints.map i z)) g := by
    rw [geometricPoint_map]
    exact StableComponentRatio.central_geo h (geometricPoint z) g
  have hm (a b : rationalPoints G) : geometricPoint (a * b) = geometricPoint a * geometricPoint b :=
    by simp [geometricPoint]
  exact isConj_iff.mpr ⟨g, by rw [hm, hm, ← mul_assoc, ← hz.eq, mul_assoc,
    mul_assoc, ← mul_assoc g, hg]⟩

include hc in
theorem mul_mem_iff (w : h.unitTranslations S K x y) (z : centralUnits S i K) :
    (z * w.val).val ∈ stableTranslations i h.source x y ↔ z ∈ h.stableUnitStabilizer S K x := by
  rw [h.mem_stableUnitStabilizer hc]
  have hw : StableConjugate h.source x (rationalPoints.map i w.val.val * y) := w.property
  have ht := h.translate_geometric z.val hw.geometric
  change StableConjugate _ x (rationalPoints.map i (z.val * w.val.val) * y) ↔ StableConjugate _ x _
  rw [map_mul, mul_assoc, stableConjugate_iff_isConj _ _ _ hc,
    stableConjugate_iff_isConj _ _ _ hc]
  exact ⟨fun a => a.trans ht.symm, fun a => a.trans ht⟩

/-- With one translation fixed, all others are obtained uniquely by multiplying
by a stabilizing unit. -/
def translationsEquiv (hc : IsConnectedReductive (fullCentralizer h.source x).group)
    (w : h.unitTranslations S K x y) :
    h.stableUnitStabilizer S K x ≃ h.unitTranslations S K x y where
  toFun z := ⟨z.val * w.val, (h.mul_mem_iff hc w z.val).mpr z.property⟩
  invFun t := ⟨t.val * w.val⁻¹, (h.mul_mem_iff hc w _).mp (by
    rw [inv_mul_cancel_right]
    exact t.property)⟩
  left_inv z := Subtype.ext (mul_inv_cancel_right z.val w.val)
  right_inv t := Subtype.ext (inv_mul_cancel_right t.val w.val)

include hS hK hx hy hc in
theorem card_unitTranslations
    (he : StableConjugate h.target (rationalPoints.map q x) (rationalPoints.map q y)) :
    Nat.card (h.unitTranslations S K x y) =
      Nat.card (StableComponents h.target (rationalPoints.map q x)) := by
  obtain ⟨w⟩ := (h.nonempty_unitTranslations_iff hS hK hx hy).mpr he
  exact Nat.card_congr ((h.stableUnitEquiv hS hK hx hc).toEquiv.trans
    (h.translationsEquiv hc w)).symm

end CentralQuotient
end Langlands.Stabilization.Geometric.Descent
