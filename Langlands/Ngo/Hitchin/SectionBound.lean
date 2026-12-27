import Langlands.Ngo.Hitchin.UnframedPicardModel
import Langlands.Ngo.Hitchin.PicardReductionCover
import Langlands.GroupScheme.GenericKernelTorsionTriviality
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of sections with finite étale labels -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

namespace Langlands.Ngo.Hitchin.SectionsEmbedInFiniteEtale

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Over (Spec (.of k))}
  {J : CommGroupScheme Y.left} {F T : Over (Spec (.of k))}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

omit [IsAlgClosed k] in
private lemma discrete [Etale F.hom] : DiscreteTopology F.left := by
  have hs : _root_.IsDiscrete (Set.univ : Set (Spec (.of k))) :=
    isDiscrete_univ_iff.mpr inferInstance
  exact isDiscrete_univ_iff.mp (F.hom.isDiscrete_preimage hs)

/-- Finiteness of the group of sections over the ground field. -/
theorem finite (h : SectionsEmbedInFiniteEtale Y J) : Finite (family Y pt ⟶ J.X) := by
  obtain ⟨G, e, hf, he, hi, _⟩ := h
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := discrete (F := G.X)
  have : Finite G.X.left := finite_of_compact_of_discrete
  refine Finite.of_injective (fun a => (e pt a).left (IsLocalRing.closedPoint k)) ?_
  intro a b hab
  apply hi pt
  exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq G.X.hom (Over.w (e pt a))
    (Over.w (e pt b)) hab)

/-- A label is constant on a nonempty affine neighbourhood of each test point. -/
private lemma neighbourhood [Etale F.hom] (g : T ⟶ F) (x : T.left) :
    ∃ (S : Over (Spec (.of k))) (f : S ⟶ T), IsOpenImmersion f.left ∧ x ∈ Set.range f.left ∧
      QuasiCompact S.hom ∧ ∃ a : pt ⟶ F, f ≫ g = Over.homMk S.hom ≫ a := by
  have := discrete (F := F)
  let y := g.left x
  let a : pt ⟶ F := Over.homMk (pointOfClosedPoint F.hom y isClosed_singleton)
    (pointOfClosedPoint_comp F.hom y isClosed_singleton)
  have : IsOpenImmersion a.left := isOpenImmersion_of_etale_section F.hom _ (Over.w a)
  have hx : x ∈ g.left ⁻¹ᵁ a.left.opensRange :=
    ⟨IsLocalRing.closedPoint k, pointOfClosedPoint_apply F.hom y isClosed_singleton _⟩
  obtain ⟨U, hU, hxU, hu⟩ := exists_isAffineOpen_mem_and_subset hx
  let S := Over.mk (U.ι ≫ T.hom)
  let f : S ⟶ T := Over.homMk U.ι rfl
  have : IsAffine S.left := hU
  refine ⟨S, f, inferInstanceAs (IsOpenImmersion U.ι), ⟨⟨x,hxU⟩,rfl⟩, inferInstance, a, ?_⟩
  have hr : Set.range ⇑(f ≫ g).left ⊆ Set.range ⇑a.left := by
    rintro _ ⟨z,rfl⟩
    exact hu z.property
  let l := IsOpenImmersion.lift a.left (f ≫ g).left hr
  have hl : l ≫ a.left = (f ≫ g).left := IsOpenImmersion.lift_fac _ _ _
  have hw : l = S.hom := by
    calc
      l = l ≫ (a.left ≫ F.hom) := by rw [Over.w]; exact (Category.comp_id _).symm
      _ = S.hom := by rw [← Category.assoc, hl, Over.w]
  exact Over.OverMorphism.ext (hl.symm.trans (congrArg (· ≫ a.left) hw))

omit [IsAlgClosed k] in
private lemma descend {G : CommGroupScheme (Spec (.of k))}
    (e : ∀ S : Over (Spec (.of k)), (family Y S ⟶ J.X) →* (S ⟶ G.X))
    (hi : ∀ S, Function.Injective (e S))
    (hn : ∀ {S U : Over (Spec (.of k))} (f : S ⟶ U) (a : family Y U ⟶ J.X),
      e S ((Over.pullback Y.hom).map f ≫ a) = f ≫ e U a)
    (s : family Y T ⟶ J.X) [QuasiCompact T.hom] [Surjective T.hom]
    (a : pt ⟶ G.X) (ha : e T s = Over.homMk T.hom ≫ a) :
    ∃ c : family Y pt ⟶ J.X, (Over.pullback Y.hom).map (Over.homMk T.hom : T ⟶ pt) ≫ c = s := by
  let b : T ⟶ pt := Over.homMk T.hom
  let L := Over.pullback Y.hom
  have sq := (family_isPullback Y b).flip
  have : Flat (L.map b).left := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat T.hom))
  have : QuasiCompact (L.map b).left := MorphismProperty.of_isPullback sq ‹QuasiCompact T.hom›
  have : Surjective (L.map b).left := MorphismProperty.of_isPullback sq ‹Surjective T.hom›
  refine CocycleTorsor.exists_desc (L.map b) s ?_
  intro Z u v huv
  have hp := (IsPullback.of_hasPullback b b).map L
  have he : L.map (Limits.pullback.fst b b) ≫ s = L.map (Limits.pullback.snd b b) ≫ s := by
    apply hi
    rw [hn, hn, ha, ← Category.assoc, ← Category.assoc, Limits.pullback.condition]
  have h := congrArg (hp.lift u v huv ≫ ·) he
  rwa [← Category.assoc, ← Category.assoc, hp.lift_fst, hp.lift_snd] at h

/-- A natural injection into a finite étale group suffices for local constancy. -/
theorem locallyConstant (h : SectionsEmbedInFiniteEtale Y J) : HasLocallyConstantSections Y J := by
  intro T s U hu
  obtain ⟨G, e, _, he, hi, hn⟩ := h
  choose S f hop hx hqc a ha using neighbourhood (e T s)
  let 𝒰 : T.left.OpenCover := {
    I₀ := T.left
    X x := (S x).left
    f x := (f x).left
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, hx x⟩, hop⟩ }
  have hm : Sieve.ofArrows S f ∈ Scheme.fppfTopology.over _ T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _
      𝒰.mem_grothendieckTopology
  apply (Scheme.fppfTopology.over _).superset_covering ?_ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro x
  have : Surjective (S x).hom := ⟨fun _ => ⟨(hx x).choose, Subsingleton.elim _ _⟩⟩
  have := hqc x
  obtain ⟨c,hc⟩ := descend e hi hn ((Over.pullback Y.hom).map (f x) ≫ s) (a x)
    ((hn (f x) s).trans (ha x))
  exact hu (S x) (f x) c hc.symm

/-- The subgroup of rational points obtained by evaluating global sections. -/
def evaluationImage {M : GroupScheme (Spec (.of k))}
    (ev : (family Y pt ⟶ J.X) →* (pt ⟶ M.X)) : Subgroup (pt ⟶ M.X) :=
  ev.range

/-- A finite étale bound on sections also bounds the subgroup of evaluated sections. -/
theorem finite_evaluationImage (h : SectionsEmbedInFiniteEtale Y J)
    {M : GroupScheme (Spec (.of k))} (ev : (family Y pt ⟶ J.X) →* (pt ⟶ M.X)) :
    Finite (evaluationImage (Y := Y) (J := J) (M := M) ev) := by
  let := h.finite
  exact Finite.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective

end Langlands.Ngo.Hitchin.SectionsEmbedInFiniteEtale
