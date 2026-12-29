import Langlands.Ngo.Hitchin.SplitComponentInertia
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Recovering the inertia group from the exceptional fibres -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
universe u v w

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open ComponentDeck SemidirectProduct
attribute [local instance] SplitComponent.noeth

namespace SplitComponent

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  {π : T ⟶ C} {F : DeckSections P H φ} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)}
  (A : SplitComponent X π F α hπ a t r L) {rs : C.left.Opens}

private lemma fixed_inl (hF : F.IsSplitting) (g : L.2) (p : Spec (.of k) ⟶ part A.point)
    (h : p ≫ (A.deck g).asIso.hom.left = p) [IsAlgClosed k] :
    g.val = inl g.val.left := by
  let c := p ≫ A.toSplit
  let R := Over.mk (c ≫ (splitCameralCover X P π a).hom)
  let z : R ⟶ splitCameralCover X P π a := Over.homMk c rfl
  have hp := (hF.pullback (family X (Over.mk s)).hom k R.hom).1
  refine SemidirectProduct.ext rfl ?_
  apply (F.pullback (family X (Over.mk s)).hom).right_eq_one_of_fixed
    (cameralAction X a α π hπ) (R := R)
    (fun q d hd => (hp q q).unique hd (by
      rw [map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id])) g.val z
  apply Over.OverMorphism.ext
  change p ≫ A.toSplit = (p ≫ A.toSplit) ≫ (splitCameralAction X a π F α hπ g.val).asIso.hom.left
  rw [Category.assoc, ← A.deck_comm g, ← Category.assoc p (A.deck g).asIso.hom.left, h]

local notation "q" => (A.projection.left ≫ Hitchin.projection X (Over.mk s) :
  part A.point ⟶ Spec (CommRingCat.of k))

private lemma fixed_rational [IsAlgClosed k] [LocallyOfFiniteType (q)]
    {y : part A.point} (hy : IsClosed ({y} : Set (part A.point)))
    {g : L.2} (hg : g ∈ A.stabilizerAt y) :
    ∃ p : Spec (.of k) ⟶ part A.point, p ≫ (A.deck g).asIso.hom.left = p := by
  let p : Spec (.of k) ⟶ part A.point := pointOfClosedPoint (q) y hy
  have hp : p ≫ (q) = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  refine ⟨p, ext_of_apply_closedPoint_eq (q) ?_ hp ?_⟩
  · have hw : (A.deck g).asIso.hom.left ≫ A.projection.left = A.projection.left :=
      Over.w (A.deck g).asIso.hom
    rw [Category.assoc, ← Category.assoc (A.deck g).asIso.hom.left, hw, hp]
  · have he : p (IsLocalRing.closedPoint k) = y := pointOfClosedPoint_apply _ _ _ _
    exact (congrArg (A.deck g).asIso.hom.left he).trans (Eq.trans hg he.symm)

private lemma stabilizer_eq [IsAlgClosed k] [LocallyOfFiniteType (q)]
    (hF : F.IsSplitting) {y : part A.point} (hy : IsClosed ({y} : Set (part A.point))) :
    (A.stabilizerAt y).map L.2.subtype = (A.weylInertiaAt y).map inl := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨p, hp⟩ := A.fixed_rational hy hg
    have he := A.fixed_inl hF g p hp
    exact ⟨g.val.left, ⟨g, hg, he⟩, he.symm⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hg

private lemma exceptional_finite (hc : CurveProperties A.projection.left
    (Hitchin.projection X (Over.mk s))) (ht : Set.range (t ≫ π.left) ⊆ rs) :
    (A.exceptional rs).Finite ∧ ∀ y ∈ A.exceptional rs, IsClosed ({y} : Set (part A.point)) := by
  have : SmoothOfRelativeDimension 1 (q) := hc.smooth
  have : IsProper (q) := hc.proper
  have : IsIntegral (part A.point) := hc.integral
  have : AlgebraicGeometry.IsNoetherian (part A.point) :=
    stacks_isNoetherian_of_locallyOfFiniteType (q)
  have hdim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (q) 1).le
  let U : (part A.point).Opens := A.projection.left ⁻¹ᵁ regularOpen X rs a
  have hU : (U : Set (part A.point)).Nonempty := by
    let p := ComponentDeck.mark A.z
    let f := p ≫ A.toSplit ≫ splitCameralFst X P π a ≫ (cameralCover X π a).hom
    have e : f ≫ a.left = t ≫ π.left := by
      rw [← A.mark_spec.2.1]
      simp only [f, p, Category.assoc, (cameral_isPullback X π a).w]
    let x := IsLocalRing.closedPoint k
    exact ⟨p x, ht ⟨x, congrArg (fun g => g x) e.symm⟩⟩
  exact ⟨U.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hU,
    fun _ hy => U.isOpen.isClosed_singleton_of_mem_compl hdim hU hy⟩

private lemma generated [IsAlgClosed k] [LocallyOfFiniteType (q)] [Smooth X.hom]
    [Etale (π.left ∣_ rs)] [Etale P.hom]
    [AlgebraicGeometry.IsNoetherian (splitCameralCover X P π a).left]
    (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (hc : ∀ y ∈ A.exceptional rs, IsClosed ({y} : Set (part A.point))) :
    L.1 = ⨆ y : A.exceptional rs, (A.stabilizerAt y.val).map L.2.subtype := by
  rw [← A.inertia_eq]
  apply le_antisymm
  · rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, ⟨Ω, _, _, p, hp⟩, rfl⟩
    let y := p (IsLocalRing.closedPoint Ω)
    by_cases hy : A.projection.left y ∈ regularOpen X rs a
    · have hu : Set.range (p ≫ A.projection.left) ⊆
          (regularOpen X rs a : Set (family X (Over.mk s)).left) := by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint Ω)]
        exact hy
      have he : g = 1 := (A.torsor hα hF Ω p p rfl hu).unique hp.symm (by
        rw [map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left]
        exact (Category.comp_id p).symm)
      rw [he, map_one]
      exact one_mem _
    · apply (le_iSup (fun z : A.exceptional rs =>
        (A.stabilizerAt z.val).map L.2.subtype) ⟨y, hy⟩)
      have hgy := congrArg (fun f : Spec (.of Ω) ⟶ part A.point =>
        f (IsLocalRing.closedPoint Ω)) hp
      exact ⟨g, hgy, rfl⟩
  · refine iSup_le fun y => Subgroup.map_mono ?_
    intro g hg
    obtain ⟨p, hp⟩ := A.fixed_rational (hc _ y.property) hg
    exact Subgroup.subset_closure ⟨k, inferInstance, inferInstance, p, hp⟩

end SplitComponent

theorem splitComponentInertia : SplitComponentInertiaStatement.{u,v,w} := by
  intro B X _ _ _ T C P H W _ D _ φ rs π _ _ _ _ F α hπ hα hF k _ _ s a t r ht L A
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : AlgebraicGeometry.IsNoetherian (Over.mk s).left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k)))
  have : AlgebraicGeometry.IsNoetherian (splitCameralCover X P π a).left :=
    stacks_isNoetherian_of_locallyOfFiniteType
      ((splitCameralCover X P π a).hom ≫ projection X (Over.mk s))
  have hc := A.curve ht
  have := hc.proper
  have := hc.onto
  obtain ⟨hfin, hclosed⟩ := A.exceptional_finite hc ht
  have he := fun y hy => A.stabilizer_eq hF (hclosed y hy)
  refine ⟨hfin, hclosed, ?_, he, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := A.projection.left.surjective x
    exact ⟨y, hx, rfl⟩
  · exact (A.generated hα hF hclosed).trans (iSup_congr fun y => he _ y.property)

end Langlands.Ngo.Hitchin
