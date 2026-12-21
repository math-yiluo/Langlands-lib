import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Mathlib.Tactic.Group

/-! # Central translations and lifts of rational classes -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  {G Q : GroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}

/-- The algebraic projection for an induced central torus in a single component. -/
structure CentralQuotient (i : Z.toGrp ⟶ G) (q : G ⟶ Q) : Prop where
  induced : IsInducedTorus Z
  closed : IsClosedSubgroup i
  central : IsCentral i
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q
  source : IsConnectedReductive G
  target : IsConnectedReductive Q

theorem CentralQuotient.ofZExtension (h : IsZExtension i q) : CentralQuotient i q :=
  ⟨h.induced, h.closed, h.central, h.quotient, h.source_reductive, h.target_reductive⟩

/-- Central elements for which multiplication preserves the rational conjugacy class. -/
def classStabilizer (hi : IsCentral i) (x : rationalPoints G) :
    Subgroup (rationalPoints Z.toGrp) where
  carrier := {z | ∃ g : rationalPoints G, g⁻¹ * x * g = rationalPoints.map i z * x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro z w ⟨g, hg⟩ ⟨h, hh⟩
    have hc : Commute (rationalPoints.map i z) h⁻¹ := commute_of_mem_center (hi _ z) _
    refine ⟨g * h, ?_⟩
    rw [map_mul, mul_inv_rev, mul_assoc h⁻¹, ← mul_assoc _ _ h, mul_assoc h⁻¹, hg,
      ← mul_assoc h⁻¹, ← hc.eq, mul_assoc _ h⁻¹, mul_assoc, hh, mul_assoc]
  inv_mem' := by
    rintro z ⟨g, hg⟩
    have hc : Commute (rationalPoints.map i z) g := commute_of_mem_center (hi _ z) _
    refine ⟨g⁻¹, ?_⟩
    rw [map_inv, inv_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, hc.eq,
      mul_assoc g, ← hg]
    group

theorem mem_classStabilizer (hi : IsCentral i) (x : rationalPoints G) (z : rationalPoints Z.toGrp) :
    z ∈ classStabilizer hi x ↔
      ConjClasses.mk x = ConjClasses.mk (rationalPoints.map i z * x) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [inv_inv, hg]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [inv_inv, hg]⟩

/-- Rational translates fixing the conjugacy class after extension to `L`. -/
def extendedClassStabilizer (hi : IsCentral i) (x : rationalPoints G)
    (L : Type u) [Field L] [Algebra F L] : Subgroup (rationalPoints Z.toGrp) :=
  (classStabilizer (Z := (CommGroupScheme.baseChange (baseMap F L)).obj Z)
    (hi.baseChange (baseMap F L)) (rationalExtend F L G x)).comap (rationalExtend F L Z.toGrp)

theorem mem_extendedClassStabilizer (hi : IsCentral i) (x : rationalPoints G)
    (L : Type u) [Field L] [Algebra F L] (z : rationalPoints Z.toGrp) :
    z ∈ extendedClassStabilizer hi x L ↔
      IsConj (rationalExtend F L G x) (rationalExtend F L G (rationalPoints.map i z * x)) := by
  rw [extendedClassStabilizer, Subgroup.mem_comap, mem_classStabilizer,
    ConjClasses.mk_eq_mk_iff_isConj, map_mul, rationalExtend_map]
  exact Iff.rfl

theorem classStabilizer_le_extended (hi : IsCentral i) (x : rationalPoints G)
    (L : Type u) [Field L] [Algebra F L] :
    classStabilizer hi x ≤ extendedClassStabilizer hi x L := by
  intro z hz
  rw [mem_extendedClassStabilizer]
  rw [mem_classStabilizer, ConjClasses.mk_eq_mk_iff_isConj] at hz
  obtain ⟨a, ha⟩ := isConj_iff.mp hz
  refine isConj_iff.mpr ⟨rationalExtend F L G a, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, ha]

namespace CentralQuotient

variable (h : CentralQuotient i q)
include h

theorem surjective : Function.Surjective (rationalPoints.map q) := by
  intro y
  obtain ⟨g, hg⟩ := inducedTorusQuotientPointSurjectivity F F Z G Q i q h.induced h.closed
    h.central h.source h.target h.quotient (rationalCoeffEquiv F Q y)
  refine ⟨(rationalCoeffEquiv F G).symm g, (rationalCoeffEquiv F Q).injective ?_⟩
  rw [rationalCoeffEquiv_map, MulEquiv.apply_symm_apply, hg]

theorem kernel : (rationalPoints.map q).ker = (rationalPoints.map i).range := by
  ext x
  change x ≫ q.hom.hom = 1 ↔ x ∈ (SubgroupFunctor.range i).carrier _
  rw [← mem_range_kernelι_iff, h.quotient.2.2.2]

/-- Every two lifts of the same section differ by a unique central translation. -/
theorem same_section (x y : rationalPoints G) (he : rationalPoints.map q x = rationalPoints.map q y) :
    ∃! z : rationalPoints Z.toGrp, rationalPoints.map i z * y = x := by
  have ht : x * y⁻¹ ∈ (rationalPoints.map i).range := by
    rw [← h.kernel, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  obtain ⟨z, hz⟩ := ht
  refine ⟨z, eq_mul_inv_iff_mul_eq.mp hz, ?_⟩
  intro w hw
  let := h.closed.mono_overHom
  apply (cancel_mono i.hom.hom).mp
  exact (eq_mul_inv_iff_mul_eq.mpr hw).trans hz.symm

/-- The fibre over a rational conjugacy class is a single orbit of the central torus. -/
theorem same_class_iff (x y : rationalPoints G) :
    IsConj (rationalPoints.map q x) (rationalPoints.map q y) ↔
      ∃ z : rationalPoints Z.toGrp, IsConj x (rationalPoints.map i z * y) := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := h.surjective c
    have hz : g * x * g⁻¹ * y⁻¹ ∈ (rationalPoints.map i).range := by
      rw [← h.kernel, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hc,
        mul_inv_cancel]
    obtain ⟨z, hz⟩ := hz
    exact ⟨z, g, by rw [hz, inv_mul_cancel_right]⟩
  · rintro ⟨z, g, hg⟩
    have hz : rationalPoints.map q (rationalPoints.map i z) = 1 := by
      rw [← MonoidHom.mem_ker, h.kernel]
      exact ⟨z, rfl⟩
    refine ⟨rationalPoints.map q g, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hg, map_mul, hz, one_mul]

end CentralQuotient

end Langlands.Stabilization.Geometric.Descent
