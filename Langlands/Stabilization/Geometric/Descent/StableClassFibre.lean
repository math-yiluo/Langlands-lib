import Langlands.Stabilization.Geometric.Descent.StableUnitTranslations
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Bounded geometric classes over a rational stable class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.CentralQuotient

open GroupScheme hiding geometricPoint
open Global TwistedElliptic

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {K : Levels G}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q} {x : rationalPoints G}
    (h : CentralQuotient i q)

/-- Classes of bounded rational points whose images are stably conjugate to the
image of `x`. The upstairs classes are geometric, as used when the full
centralizer of the lift is connected. -/
def boundedClasses (S : Finset (Place F)) (x : rationalPoints G) :=
  {c : ConjClasses (Geom G) // ∃ y, BoundedOutside S y ∧
    StableConjugate h.target (rationalPoints.map q x) (rationalPoints.map q y) ∧
    ConjClasses.mk (geometricPoint y) = c}

variable (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hx : BoundedOutside S x) (hc : IsConnectedReductive (fullCentralizer h.source x).group)

/-- Translation by a unit followed by passage to the geometric class. -/
def unitClass (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hx : BoundedOutside S x) (w : centralUnits S i K) :
    h.boundedClasses S x := by
  let := h.source.isAffineHom
  let := isAffine_of_isAffineHom G.X.hom
  let y := rationalPoints.map i w.val * x
  refine ⟨ConjClasses.mk (geometricPoint y), y, hx.central_mul h.central
    ((mem_centralUnits_iff_bounded h.central hS hK w.val).mp w.property), ?_, rfl⟩
  have hw : rationalPoints.map q (rationalPoints.map i w.val) = 1 := by
    rw [← MonoidHom.mem_ker, h.kernel]
    exact ⟨w.val, rfl⟩
  unfold y
  rw [map_mul, hw, one_mul]
  exact stableConjugate_of_isConj _ (IsConj.refl _)

include hc in
theorem unitClass_eq_iff (w : centralUnits S i K) (y : rationalPoints G) :
    (h.unitClass hS hK hx w).val = ConjClasses.mk (geometricPoint y) ↔
      (w⁻¹).val ∈ stableTranslations i h.source x y := by
  change ConjClasses.mk (geometricPoint (rationalPoints.map i w.val * x)) = _ ↔
    StableConjugate h.source x (rationalPoints.map i w.val⁻¹ * y)
  rw [ConjClasses.mk_eq_mk_iff_isConj, stableConjugate_iff_isConj _ _ _ hc,
    isConj_iff, isConj_iff, map_inv]
  have hm (a b : rationalPoints G) : geometricPoint (a * b) = geometricPoint a * geometricPoint b :=
    by simp [geometricPoint]
  rw [hm, hm, show geometricPoint (rationalPoints.map i w.val)⁻¹ =
    (geometricPoint (rationalPoints.map i w.val))⁻¹ by simp [geometricPoint]]
  refine exists_congr fun g => ?_
  have hz : Commute (geometricPoint (rationalPoints.map i w.val)) g := by
    rw [geometricPoint_map]
    exact StableComponentRatio.central_geo h (geometricPoint w.val) g
  rw [← mul_assoc, ← hz.eq, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, mul_assoc g]

include hc in
/-- The fibre above each class is a torsor for the rational points of the
component scheme of the centralizer downstairs. -/
theorem unitClass_fibre (c : h.boundedClasses S x) :
    Nonempty (StableComponents h.target (rationalPoints.map q x) ≃
      ↥(h.unitClass hS hK hx ⁻¹' {c})) := by
  obtain ⟨y, hy, he, hyc⟩ := c.property
  obtain ⟨w⟩ := (h.nonempty_unitTranslations_iff hS hK hx hy).mpr he
  have hmem (z : centralUnits S i K) : z ∈ h.unitClass hS hK hx ⁻¹' {c} ↔
      (z⁻¹).val ∈ stableTranslations i h.source x y := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ← hyc]
    exact h.unitClass_eq_iff hS hK hx hc z y
  refine ⟨((h.stableUnitEquiv hS hK hx hc).toEquiv.trans (h.translationsEquiv hc w)).trans ?_⟩
  exact {
    toFun := fun u => ⟨u.val⁻¹, (hmem _).mpr (by rw [inv_inv]; exact u.property)⟩
    invFun := fun u => ⟨u.val⁻¹, (hmem _).mp u.property⟩
    left_inv := fun u => Subtype.ext (inv_inv u.val)
    right_inv := fun u => Subtype.ext (inv_inv u.val) }

include hc in
theorem unitClass_surjective : Function.Surjective (h.unitClass hS hK hx) := by
  intro c
  obtain ⟨e⟩ := h.unitClass_fibre hS hK hx hc c
  exact ⟨(e 1).val, (e 1).property⟩

include hS hK hx hc in
/-- Each geometric class in the fibre admits a bounded representative
mapping to the specified section itself. -/
theorem boundedClasses_exact (c : h.boundedClasses S x) :
    ∃ y, BoundedOutside S y ∧ rationalPoints.map q y = rationalPoints.map q x ∧
      ConjClasses.mk (geometricPoint y) = c.val := by
  obtain ⟨w, rfl⟩ := h.unitClass_surjective hS hK hx hc c
  let := h.source.isAffineHom
  let := isAffine_of_isAffineHom G.X.hom
  refine ⟨rationalPoints.map i w.val * x, hx.central_mul h.central
    ((mem_centralUnits_iff_bounded h.central hS hK w.val).mp w.property), ?_, rfl⟩
  have hw : rationalPoints.map q (rationalPoints.map i w.val) = 1 := by
    rw [← MonoidHom.mem_ker, h.kernel]
    exact ⟨w.val, rfl⟩
  rw [map_mul, hw, one_mul]

include hc in
/-- Regroup a summable series over units, retaining one term per distinct
class upstairs. The multiplicity is independent of the class. -/
theorem hasSum_boundedClasses {a : ℂ} (f : h.boundedClasses S x → ℂ)
    (hsum : HasSum (fun w => f (h.unitClass hS hK hx w)) a) :
    HasSum f ((Nat.card (StableComponents h.target (rationalPoints.map q x)) : ℂ)⁻¹ * a) := by
  let n := Nat.card (StableComponents h.target (rationalPoints.map q x))
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h' := (hsum.tsum_fiberwise (h.unitClass hS hK hx)).mul_left (n : ℂ)⁻¹
  refine h'.congr_fun fun c => ?_
  obtain ⟨e⟩ := h.unitClass_fibre hS hK hx hc c
  let _ := Fintype.ofFinite (StableComponents h.target (rationalPoints.map q x))
  rw [← e.tsum_eq, tsum_fintype]
  have he (d : StableComponents h.target (rationalPoints.map q x)) :
      h.unitClass hS hK hx (e d).val = c := (e d).property
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact (inv_mul_cancel_left₀ hn _).symm

end Langlands.Stabilization.Geometric.Descent.CentralQuotient
