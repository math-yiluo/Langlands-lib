import Langlands.Geometry.Perverse.PunctureGeometry
import Langlands.Geometry.Perverse.KummerBoundary
import Langlands.Geometry.Perverse.ImmersionSupportProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! # A common puncture for finitely many smooth strata -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor ZeroObject

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

namespace Puncture

variable {ℓ : ℕ} [Fact ℓ.Prime] {T R M : Scheme.{u}}
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private def pullCompIso (a : R ⟶ T) (g : T ⟶ M) (A : Db ℓ M) :
    (pull ℓ (a ≫ g)).obj A ≅ (pull ℓ a).obj ((pull ℓ g).obj A) :=
  ObjectProperty.isoMk _ ((leftDerivedUpperStarComp Λ a g).app A.obj)

private lemma lisse_preimage (a : R ⟶ T) (g : T ⟶ M) (W : T.Opens) (A : Db ℓ M)
    (h : LisseCohomology ℓ ((pull ℓ W.ι).obj ((pull ℓ g).obj A))) :
    LisseCohomology ℓ ((pull ℓ (a ⁻¹ᵁ W).ι).obj ((pull ℓ (a ≫ g)).obj A)) := by
  let K := (pull ℓ g).obj A
  let w := (a ⁻¹ᵁ W).ι
  let b := a ∣_ W
  have he : b ≫ W.ι = w ≫ a := morphismRestrict_ι a W
  let e := (pullCompIso b W.ι K).symm ≪≫ eqToIso (by rw [he]) ≪≫
    pullCompIso w a K ≪≫ (pull ℓ w).mapIso (pullCompIso a g A).symm
  intro n
  exact ProEtale.IsLocallyFree.of_iso ((pullOrdinaryIso ℓ b _ n) ≪≫ (ordinary ℓ _ n).mapIso e)
    (ProEtale.IsLocallyFree.upperStar Λ b (h n))

variable {k : Type u} [Field k] {X Y S D : Over (Spec (.of k))}

private def GoodAt (p : Y ⟶ X) (q : Y.left ⟶ affineLine k) (A : Db ℓ Y.left)
    (x : X.left) (d : (affineLine k).finitePoints) : Prop :=
  ∃ (S D : Over (Spec (.of k))) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
    (_ : IsSeparated S.hom) (_ : LocallyOfFiniteType D.hom) (_ : QuasiCompact D.hom)
    (_ : IsSeparated D.hom) (i : S ⟶ X) (g : D ⟶ Y) (r : D ⟶ S) (W : D.left.Opens),
    IsImmersion i.left ∧ Smooth S.hom ∧ x ∈ Set.range i.left ∧ IsPullback g r p i ∧
    (∀ z : D.left, q (g.left z) = d.1 → z ∈ W) ∧
    LisseCohomology ℓ ((pull ℓ W.ι).obj ((pull ℓ g.left).obj A))

set_option maxHeartbeats 900000 in
private lemma goodAt_of_shrink [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
    (p : Y ⟶ X) (q : Y.left ⟶ affineLine k) (A : Db ℓ Y.left)
    (i : S ⟶ X) [IsImmersion i.left] [Smooth S.hom] (g : D ⟶ Y) (r : D ⟶ S)
    (c : IsPullback g r p i) (W : D.left.Opens)
    (h : LisseCohomology ℓ ((pull ℓ W.ι).obj ((pull ℓ g.left).obj A)))
    (s : S.left) (d : (affineLine k).finitePoints) (V : S.left.Opens) (hs : s ∈ V)
    (hv : ∀ z : D.left, r.left z ∈ V → q (g.left z) = d.1 → z ∈ W) :
    GoodAt p q A (i.left s) d := by
  let v := overRestrictι S V
  let a := overRestrictι D (r.left ⁻¹ᵁ V)
  have hi : IsImmersion (v ≫ i).left := by rw [Over.comp_left]; infer_instance
  have ht : Smooth (overRestrict S V).hom := by rw [← v.w]; infer_instance
  refine ⟨overRestrict S V, overRestrict D (r.left ⁻¹ᵁ V), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, v ≫ i, a ≫ g, overRestrictMap r V,
    a.left ⁻¹ᵁ W, hi, ht, ⟨⟨s, hs⟩, rfl⟩, (isPullback_overRestrictMap r V).paste_horiz c, ?_,
    lisse_preimage a.left g.left W A h⟩
  intro z hz
  exact hv (a.left z) z.property hz

variable [Fintype k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

private lemma smoothThrough (ℓ : ℕ) [Fact ℓ.Prime] (x : X.left) :
    ∃ (S : Over (Spec (.of k))) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
      (_ : IsSeparated S.hom) (_ : IrreducibleSpace S.left) (i : S ⟶ X),
      IsImmersion i.left ∧ Smooth S.hom ∧ i.left (genericPoint S.left) = x := by
  let C : TopologicalSpace.Closeds X.left := ⟨closure {x}, isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let j := I.subschemeι
  have hj : Set.range j.base = closure {x} := by
    rw [show j = I.subschemeι from rfl, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IrreducibleSpace I.subscheme := by
    rw [j.isClosedEmbedding.toIsEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace, hj]
    exact isIrreducible_singleton.closure
  have hg : j (genericPoint I.subscheme) = x := by
    have h := (genericPoint_spec I.subscheme).image j.continuous
    rw [Set.image_univ, hj, closure_closure] at h
    exact h.eq (show IsGenericPoint x (closure {x}) from rfl)
  obtain ⟨U, e, _, hir, hs, _⟩ := genericLissity k ℓ _ (j ≫ X.hom) 0
  have : IrreducibleSpace U.toScheme := hir
  let S := Over.mk (U.ι ≫ j ≫ X.hom)
  let i : S ⟶ X := Over.homMk (U.ι ≫ j) (Category.assoc _ _ _)
  have : IsNoetherian I.subscheme := isNoetherian_of_locallyOfFiniteType (j ≫ X.hom)
  refine ⟨S, inferInstanceAs (LocallyOfFiniteType (U.ι ≫ j ≫ X.hom)),
    inferInstanceAs (QuasiCompact (U.ι ≫ j ≫ X.hom)),
    inferInstanceAs (IsSeparated (U.ι ≫ j ≫ X.hom)), hir, i,
    inferInstanceAs (IsImmersion (U.ι ≫ j)), SmoothOfRelativeDimension.smooth e (U.ι ≫ j ≫ X.hom), ?_⟩
  change (U.ι ≫ j) (genericPoint U.toScheme) = x
  rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion, hg]

set_option maxHeartbeats 1200000 in
private lemma good_off_finite (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k))) (A : Db ℓ Y.left)
    (x : X.left) : ∃ E : Set (affineLine k), E.Finite ∧
      ∀ d : (affineLine k).finitePoints, d.1 ∉ E → GoodAt p q A x d := by
  obtain ⟨S, _, _, _, _, i, hi, hs, hx⟩ := smoothThrough ℓ x
  let a := 𝔸(PUnit; S.left) ↘ S.left
  let b := AffineSpace.map PUnit S.hom
  let D := Over.mk (a ≫ S.hom)
  let r : D ⟶ S := Over.homMk a rfl
  have cb : IsPullback b r.left (affineLine k ↘ Spec (.of k)) S.hom :=
    AffineSpace.isPullback_map S.hom
  have hh : IsPullback b r.left (affineLine k ↘ Spec (.of k)) (i.left ≫ X.hom) := by
    rw [i.w]
    exact cb
  obtain ⟨f, hf, hf'⟩ := c.flip.exists_lift b (r.left ≫ i.left) (by rw [Category.assoc]; exact hh.w)
  let g : D ⟶ Y := Over.homMk f (by rw [← p.w, ← Category.assoc, hf', Category.assoc, i.w, r.w])
  have cg : IsPullback g r p i := by
    refine IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext hf') ?_
    change IsPullback f r.left p.left i.left
    apply IsPullback.of_right _ hf' c.flip
    rw [hf]
    exact hh
  have : Smooth D.hom := inferInstanceAs (Smooth (a ≫ S.hom))
  have : LocallyOfFiniteType D.hom := inferInstance
  have : IsSeparated D.hom := inferInstanceAs (IsSeparated (a ≫ S.hom))
  have : QuasiCompact D.hom := inferInstanceAs (QuasiCompact (a ≫ S.hom))
  have : AlgebraicGeometry.IsReduced D.left := isReduced_of_smooth D.hom
  have : Nonempty D.left := ⟨(AffineSpace.zeroSection PUnit S.left) (genericPoint S.left)⟩
  obtain ⟨W, _, _, hir, _, hl⟩ := genericLissity k ℓ D.left D.hom ((pull ℓ g.left).obj A)
  have hn : (W : Set D.left).Nonempty := Set.nonempty_coe_sort.mp hir.toNonempty
  refine ⟨_, (finite_bad (S := S.left) W hn).image b, ?_⟩
  intro d hd
  obtain ⟨V, hv, he⟩ := shrink r.left b S.hom cb W d (genericPoint S.left) (by
    intro z hz hz'
    by_contra hn'
    exact hd ⟨z, ⟨hz, hn'⟩, hz'⟩)
  rw [← hx]
  apply goodAt_of_shrink p q A i g r cg W hl _ d V hv
  intro z hz hz'
  apply he z hz
  rw [← hf, Scheme.Hom.comp_apply]
  exact hz'

end Puncture

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- One closed coordinate away from `q y` with good lisse neighborhoods over
smooth locally closed strata through every point of a finite set. -/
lemma exists_goodPuncture (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k)))
    (A : Db ℓ Y.left) (y : Y.left.finitePoints) (F : Set X.left) (hf : F.Finite) :
    ∃ d : (affineLine k).finitePoints, 2 < Nat.card ((affineLine k).residueField d.1) ∧
      q y.1 ≠ d.1 ∧ ∀ x ∈ F,
      ∃ (S D : Over (Spec (.of k))) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
        (_ : IsSeparated S.hom) (_ : LocallyOfFiniteType D.hom) (_ : QuasiCompact D.hom)
        (_ : IsSeparated D.hom) (i : S ⟶ X) (g : D ⟶ Y) (r : D ⟶ S) (W : D.left.Opens),
        IsImmersion i.left ∧ Smooth S.hom ∧ x ∈ Set.range i.left ∧ IsPullback g r p i ∧
        (∀ z : D.left, q (g.left z) = d.1 → z ∈ W) ∧
        LisseCohomology ℓ ((pull ℓ W.ι).obj ((pull ℓ g.left).obj A)) := by
  choose E he h using Puncture.good_off_finite p q c A
  obtain ⟨d, hd, hn⟩ := Puncture.avoid _ ((hf.biUnion fun x _ ↦ he x).insert (q y.1))
  refine ⟨d, hd, fun e ↦ hn (.inl e.symm), fun x hx ↦ h x d ?_⟩
  exact fun h' ↦ hn (.inr (Set.mem_biUnion hx h'))

end Langlands.Geometry.Perverse.WeightAmplification
