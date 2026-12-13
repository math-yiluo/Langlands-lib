import Langlands.BaseChange.Unitary.PrincipalSeriesRestrictionKernel
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviProjection

/-! # An irreducible spherical image from Levi restriction and Jacquet detection -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open _root_.CategoryTheory SmoothRep Langlands.Group.RelativeWeyl

universe u

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G}

/-- A Jacquet weight that survives every nonzero quotient, witnessed by a single vector. -/
def DetectsQuotients (B : BorelData G) (V : SmoothRep.{0,u,u} ℂ G) (η : B.borel.M →* ℂ) : Prop :=
  ∃ x : B.jacquet V, (∀ t, (B.jacquet V).ρ t x = η t • x) ∧
    ∀ (W : SmoothRep.{0,u,u} ℂ G) (q : V.representation.IntertwiningMap W.representation),
      B.jacquetMap q x = 0 → ∀ v, q v = 0

/-- An irreducible spherical representation realized as a quotient for `d` and a
subrepresentation for `a`. -/
def HasSphericalImage (B : BorelData G) (d a : B.UnramifiedCharacter) : Prop :=
  ∃ V : SmoothRep.{0,u,u} ℂ G, V.IsIrreducible ∧
    Nontrivial (fixedVectors V.representation B.level.subgroup) ∧
    V.IsQuotient (B.principalSeries d) ∧ V.IsSubrepresentation (B.principalSeries a)

namespace BorelEmbedding

variable {e : BL.BorelEmbedding B} (hdec : e.UnipotentDecomposition)
  (a : B.UnramifiedCharacter)

include hdec in
theorem isAtom_range_of_detectsQuotients
    (hs : Function.Surjective (e.restrictIntertwining a))
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (hJac : B.JacquetStatement) (hJacL : BL.JacquetStatement)
    (hL : HasSphericalSummand BL.level.openSubgroup (BL.principalSeries (e.character a)))
    (η : B.borel.M →* ℂ) (hη : ∀ w, B.jacquetWeight a w = η → w ∈ Set.range e.weylMap)
    {V : SmoothRep.{0,u,u} ℂ G} (hd : B.DetectsQuotients V η)
    (j : V.representation.IntertwiningMap (B.principalSeries a).representation)
    (hj : ∃ v, j v ≠ 0)
    (hm : ∀ v, e.restrictIntertwining a (j v) ∈
      sphericalSpan BL.level.openSubgroup (BL.principalSeries (e.character a))) :
    IsAtom j.range := by
  obtain ⟨x, hw, hx⟩ := hd
  obtain ⟨v, hv⟩ := hj
  refine ⟨fun h => hv ?_, ?_⟩
  · have hh : j v ∈ j.range := ⟨v, rfl⟩
    rw [h] at hh
    exact (Submodule.mem_bot ℂ).mp hh
  intro H hH
  by_contra hn
  let A := B.principalSeries a
  let i := SmoothRep.hom (subtype A H)
  let q := SmoothRep.hom (mkQ A H)
  have hi : ∃ z, i z ≠ 0 := by
    by_contra! h
    apply hn
    exact eq_bot_iff.mpr fun z hz => (Submodule.mem_bot ℂ).mpr (h ⟨z, hz⟩)
  have hmem (z : subrepresentation A H) : e.restrictIntertwining a (i z) ∈
      sphericalSpan BL.level.openSubgroup (BL.principalSeries (e.character a)) := by
    obtain ⟨y, hy⟩ := hH.le z.property
    exact (show j y = i z from hy) ▸ hm y
  have hsurj := e.restrict_surjective_sphericalSpan a hL i hmem hi
  have hmatch (y : V) : ∃ z, q z = 0 ∧ e.restrictIntertwining a z = e.restrictIntertwining a (j y) := by
    obtain ⟨z, hz⟩ := hsurj _ (hm y)
    exact ⟨i z, (Submodule.Quotient.mk_eq_zero _).mpr z.property, hz⟩
  have hzero := hx _ (q.comp j) (jacquetMap_eq_zero_of_match hdec a hs hratio hJac hJacL
    η hη j q hmatch x hw)
  apply hH.not_ge
  rintro _ ⟨y, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp (hzero y)

include hdec in
theorem hasSphericalImage_of_detectsQuotients [T2Space G]
    (hB : B.IsIwasawa) (hi : BL.IsIwasawa) (hP : ∀ x, e.hom x ∈ B.borel.P → x ∈ BL.borel.P)
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (hJac : B.JacquetStatement) (hJacL : BL.JacquetStatement)
    (hL : HasSphericalSummand BL.level.openSubgroup (BL.principalSeries (e.character a)))
    (η : B.borel.M →* ℂ) (hη : ∀ w, B.jacquetWeight a w = η → w ∈ Set.range e.weylMap)
    (d : B.UnramifiedCharacter) (hd : B.DetectsQuotients (B.principalSeries d) η)
    (T : (B.principalSeries d).representation.IntertwiningMap (B.principalSeries a).representation)
    (ht : T (hB.sphericalVector d) ≠ 0) : B.HasSphericalImage d a := by
  obtain ⟨P, hp, hm⟩ := exists_lift_projection hdec a hB hL
  let j := P.comp T
  let v : fixedVectors (B.principalSeries d).representation B.level.subgroup :=
    ⟨hB.sphericalVector d, (hB.isStandardSphericalVector_sphericalVector d).1⟩
  have hj : j v.val ≠ 0 := by
    change P (T v.val) ≠ 0
    rw [hp (T v.val) (fixedVectorsMap T B.level.subgroup v).property]
    exact ht
  have hat := isAtom_range_of_detectsQuotients hdec a
    (e.restrictIntertwining_surjective a hB hi hP) hratio hJac hJacL hL η hη hd j
    ⟨v.val, hj⟩ (fun y => hm (T y))
  let A := B.principalSeries a
  let W := subrepresentation A j.range
  let p : (B.principalSeries d).representation.IntertwiningMap W.representation :=
    { toLinearMap := j.toLinearMap.rangeRestrict
      isIntertwining' := fun t => LinearMap.ext fun y => Subtype.ext (j.isIntertwining _ _ t y) }
  refine ⟨W, FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom _ hat,
    ⟨fixedVectorsMap p B.level.subgroup v, 0, ?_⟩,
    ⟨ofHom p, LinearMap.surjective_rangeRestrict _⟩, subrepresentation_isSubrepresentation j.range⟩
  intro he
  exact hj (congrArg (fun z : fixedVectors W.representation B.level.subgroup =>
    j.range.toSubmodule.subtype z.val) he)

end BorelEmbedding

/-- The two chambers can be handled by pairing each character with a suitable
one in the other chamber. The two pairings need not be inverse. -/
theorem sphericalSubrepresentationStatement_of_images (hB : B.IsIwasawa)
    {T : TorusCoordinates B} (R : RootData T)
    (ha : ∀ a, R.IsAntidominant a → ∃ d, B.HasSphericalImage d a)
    (hd : ∀ d, R.IsDominant d → ∃ a, B.HasSphericalImage d a) :
    B.SphericalSubrepresentationStatement R := by
  intro χ
  have h := hB.finrank_fixedVectors_principalSeries χ
  obtain ⟨V, hi, hs, hf, -, hu⟩ := exists_unique_spherical_subquotient B.level.openSubgroup
    B.level.isCompact h
  refine ⟨h, V, ⟨hi, hs, hf⟩, fun D hD => hu D hD.1 hD.2.1
    (Module.nontrivial_of_finrank_eq_succ hD.2.2), ?_, ?_⟩
  · intro hχ
    obtain ⟨d, W, hW, hn, -, hw⟩ := ha χ hχ
    obtain ⟨e⟩ := hu W hW hw.isSubquotient hn
    obtain ⟨i, hinj⟩ := hw
    exact ⟨e.inv ≫ i, hinj.comp (equivOfIso e).symm.toLinearEquiv.injective⟩
  · intro hχ
    obtain ⟨a, W, hW, hn, hw, -⟩ := hd χ hχ
    obtain ⟨e⟩ := hu W hW hw.isSubquotient hn
    obtain ⟨p, hp⟩ := hw
    exact ⟨p ≫ e.hom, (equivOfIso e).toLinearEquiv.surjective.comp hp⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
