import Langlands.Stabilization.Geometric.Descent.GeometricUnitClasses
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof

/-! # Stable classes in a geometric class with bounded semisimple lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.CentralQuotient

open GroupScheme hiding geometricPoint
open StableComponentRatio Global TwistedElliptic

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {G Q : GroupScheme (Spec (CommRingCat.of F))} {K : Levels G}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q} {x y y' : rationalPoints G}
    (h : CentralQuotient i q) (hsc : HasSimplyConnectedDerivedGroup G)

/-- Stable classes in the geometric class `d` admitting bounded semisimple lifts. -/
def stableClassesOver (S : Finset (Place F)) (d : ConjClasses (Geom Q)) : Set (Set (rationalPoints Q)) :=
  {c | ∃ y : rationalPoints G, SemisimplePoint.IsSemisimple y ∧ BoundedOutside S y ∧
    ConjClasses.mk (geometricPoint (rationalPoints.map q y)) = d ∧
    c = {t | StableConjugate h.target (rationalPoints.map q y) t}}

include h in
theorem translation_of_same_coset {z w : Geom Z.toGrp}
    (hz : z ∈ geometricTranslations i y x) (hw : w ∈ geometricTranslations i y' x)
    (he : QuotientGroup.mk' (geometricUnits S i K).range z =
      QuotientGroup.mk' (geometricUnits S i K).range w) :
    ∃ u : centralUnits S i K, geometricPoint u.val ∈ geometricTranslations i y y' := by
  obtain ⟨u, hu⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change geometricPoint u.val = z / w at hu
  refine ⟨u, IsConj.trans (show IsConj (geometricPoint y) (geomMap i z * geometricPoint x) from hz) ?_⟩
  have ha := h.central_isConj (geometricPoint u.val)
    (show IsConj (geometricPoint y') (geomMap i w * geometricPoint x) from hw).symm
  rw [← mul_assoc, ← map_mul, hu, div_mul_cancel] at ha
  rwa [hu]

include hsc in
theorem stable_of_translation (hs : SemisimplePoint.IsSemisimple y)
    (hs' : SemisimplePoint.IsSemisimple y') {u : rationalPoints Z.toGrp}
    (hu : geometricPoint u ∈ geometricTranslations i y y') {t : rationalPoints Q}
    (ht : StableConjugate h.target (rationalPoints.map q y') t) :
    StableConjugate h.target (rationalPoints.map q y) t := by
  have hz : IsZExtension i q := ⟨h.induced, h.closed, h.central, h.quotient, h.source, h.target, hsc⟩
  obtain ⟨b, rfl⟩ := h.surjective t
  obtain ⟨v, hv⟩ := (zExtension_stable_iff rationalComponentRatio semisimpleCentralizer hz y' b hs').mp ht
  apply (zExtension_stable_iff rationalComponentRatio semisimpleCentralizer hz y b hs).mpr
  refine ⟨u * v, IsConj.trans (show IsConj (bar y) (gmap i (bar u) * bar y') from hu) ?_⟩
  change IsConj (bar y') (bar (rationalPoints.map i v * b)) at hv
  change IsConj (gmap i (bar u) * bar y') (bar (rationalPoints.map i (u * v) * b))
  rw [map_mul, mul_assoc, bar_mul, bar_map]
  exact h.central_isConj (bar u) hv

variable (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) [Group.FG (centralUnits S i K)]

include hsc hS hK in
theorem finite_stableClassesOver (d : ConjClasses (Geom Q)) : (h.stableClassesOver S d).Finite := by
  rcases (h.stableClassesOver S d).eq_empty_or_nonempty with he | ⟨_, x, _, hx, hdx, _⟩
  · rw [he]
    exact Set.finite_empty
  let C := h.stableClassesOver S d
  have hf := h.finite_geometric_translation_classes hS hK hx
  have hl (c : C) : ∃ y : rationalPoints G, ∃ z : Geom Z.toGrp,
      SemisimplePoint.IsSemisimple y ∧ BoundedOutside S y ∧ z ∈ geometricTranslations i y x ∧
      c.val = {t | StableConjugate h.target (rationalPoints.map q y) t} := by
    obtain ⟨y, hs, hy, hdy, he⟩ := c.property
    obtain ⟨z, hz⟩ := h.geometricTranslations_nonempty
      (ConjClasses.mk_eq_mk_iff_isConj.mp (hdy.trans hdx.symm))
    exact ⟨y, z, hs, hy, hz, he⟩
  choose a z ha using hl
  let f (c : C) := QuotientGroup.mk' (geometricUnits S i K).range (z c)
  have hi : Function.Injective f := by
    intro b c he
    obtain ⟨sb, _, hb, eb⟩ := ha b
    obtain ⟨sc, _, hc, ec⟩ := ha c
    obtain ⟨u, hu⟩ := h.translation_of_same_coset hb hc he
    obtain ⟨v, hv⟩ := h.translation_of_same_coset hc hb he.symm
    apply Subtype.ext
    rw [eb, ec]
    exact Set.ext fun t => ⟨fun ht => h.stable_of_translation hsc sc sb hv ht,
      fun ht => h.stable_of_translation hsc sb sc hu ht⟩
  apply Set.finite_coe_iff.mp
  refine (Set.finite_range_iff hi).mp (hf.subset ?_)
  rintro _ ⟨c, rfl⟩
  exact ⟨a c, (ha c).2.1, z c, (ha c).2.2.1, rfl⟩

include hsc hS hK in
theorem finite_stableClasses_of_lifts {T : Set (rationalPoints Q)}
    (hd : (Set.range fun t : T => ConjClasses.mk (geometricPoint t.val)).Finite)
    (hl : ∀ t ∈ T, ∃ y : rationalPoints G, SemisimplePoint.IsSemisimple y ∧ BoundedOutside S y ∧
      rationalPoints.map q y = t) :
    (Set.range fun t : T => {b | StableConjugate h.target t.val b}).Finite := by
  refine (hd.biUnion (fun d _ => h.finite_stableClassesOver hsc hS hK d)).subset ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨y, hs, hy, he⟩ := hl t.val t.property
  exact Set.mem_biUnion (Set.mem_range_self t) ⟨y, hs, hy, by rw [he], by rw [he]⟩

end Langlands.Stabilization.Geometric.Descent.CentralQuotient
