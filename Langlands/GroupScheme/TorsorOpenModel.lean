import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent
import Langlands.AlgebraicGeometry.AffineFppfRefinement
import Langlands.GroupScheme.TorsorPullbackComparison

/-! # Representing sheaf torsors under open subgroups -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace hiding IsOpenImmersion
open Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.PresheafTorsor.OpenModel

variable {S : Scheme.{u}} {G H : GroupScheme S} {F : (Over S)ᵒᵖ ⥤ Type (u + 1)}

abbrev Cover {V W : Over S} (q : V ⟶ W) : Prop :=
  Flat q.left ∧ Surjective q.left ∧ LocallyOfFinitePresentation q.left

lemma cover_fst {V W Z : Over S} {q : V ⟶ W} (hq : Cover q) (f : Z ⟶ W) :
    Cover (pullback.fst f q) :=
  MorphismProperty.of_isPullback (P := @Flat ⊓ (@Surjective ⊓ @LocallyOfFinitePresentation))
    ((IsPullback.of_hasPullback f q).map (Over.forget S)).flip hq

lemma cover_eff {V W : Over S} {q : V ⟶ W} (hq : Cover q) : EffectiveEpi q.left := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  infer_instance

/-- Corestrict a flat locally finitely presented map to its open image. -/
lemma openImage {V W : Over S} (q : V ⟶ W) [Flat q.left]
    [LocallyOfFinitePresentation q.left] :
    ∃ (X : Over S) (p : V ⟶ X) (i : X ⟶ W), Cover p ∧ Mono i ∧ p ≫ i = q := by
  let O : W.left.Opens := ⟨Set.range q.left, q.left.isOpenMap.isOpen_range⟩
  let X : Over S := Over.mk (O.ι ≫ W.hom)
  let i : X ⟶ W := Over.homMk O.ι rfl
  let r := IsOpenImmersion.lift O.ι q.left (by rw [Scheme.Opens.range_ι]; exact le_rfl)
  have hr : r ≫ O.ι = q.left := IsOpenImmersion.lift_fac ..
  let p : V ⟶ X := Over.homMk r (by change r ≫ O.ι ≫ W.hom = _; rw [← Category.assoc, hr, Over.w])
  have hp : IsPullback (𝟙 _) r q.left O.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, hr]⟩
  refine ⟨X, p, i, ⟨MorphismProperty.of_isPullback (P := @Flat) hp inferInstance, ?_,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hp inferInstance⟩,
    ?_, Over.OverMorphism.ext hr⟩
  · change Surjective r
    constructor
    intro x
    obtain ⟨y, hy⟩ := (show O.ι x ∈ Set.range q.left from x.2)
    exact ⟨y, O.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hr, hy])⟩
  · have : Mono i.left := inferInstanceAs (Mono O.ι)
    exact Over.mono_of_mono_left i

section Presentation
variable (hF : Presheaf.IsSheaf (fppfTopology S) F) {V X : Over S} (q : V ⟶ X)
  (hq : Cover q) (x : F.obj (op V))
  (he : ∀ {T : Over S} (a b : T ⟶ V), a ≫ q = b ≫ q ↔ F.map a.op x = F.map b.op x)

include hq he hF in
lemma represent {U : Over S} [Flat U.hom] [Surjective U.hom] [LocallyOfFinitePresentation U.hom]
    (hs : ∀ {T : Over S} (_a : T ⟶ U) (y : F.obj (op T)), ∃ b : T ⟶ V, F.map b.op x = y) :
    Nonempty (F.RepresentableBy X) := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  obtain ⟨z, hz, -⟩ := Presieve.isSheafFor_singleton.mp (isSheafFor_singleton hF q) x
    (fun a b h => (he a b).mp h)
  have inj (T : Over S) : Function.Injective (fun f : T ⟶ X => F.map f.op z) := by
    intro f g h
    let p := pullback.fst f q
    let a := pullback.snd f q
    let r := pullback.fst (p ≫ g) q
    let b := pullback.snd (p ≫ g) q
    have hp : EffectiveEpi p.left := cover_eff (cover_fst ⟨h₁,h₂,h₃⟩ f)
    have hr : EffectiveEpi r.left := cover_eff (cover_fst ⟨h₁,h₂,h₃⟩ (p ≫ g))
    have ha : p ≫ f = a ≫ q := pullback.condition
    have hb : r ≫ p ≫ g = b ≫ q := pullback.condition
    apply CocycleTorsor.hom_ext_of_effectiveEpi p
    apply CocycleTorsor.hom_ext_of_effectiveEpi r
    rw [ha, hb, ← Category.assoc]
    apply (he _ _).mpr
    rw [← hz]
    have e := congrArg (fun w => F.map (r ≫ p).op w) h
    change F.map (r ≫ p).op (F.map f.op z) = F.map (r ≫ p).op (F.map g.op z) at e
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp,
      ← F.map_comp, ← op_comp, ← op_comp, Category.assoc, Category.assoc r p g, ha, hb] at e
    simpa only [op_comp, F.map_comp, ConcreteCategory.comp_apply] using e
  have surj (T : Over S) : Function.Surjective (fun f : T ⟶ X => F.map f.op z) := by
    intro y
    let p := fst T U
    have hsquare : IsPullback p.left (snd T U).left T.hom U.hom :=
      IsPullback.of_hasPullback _ _
    have hcov : Cover p := MorphismProperty.of_isPullback
      (P := @Flat ⊓ (@Surjective ⊓ @LocallyOfFinitePresentation)) hsquare.flip
        ⟨inferInstance, inferInstance, inferInstance⟩
    have := cover_eff hcov
    obtain ⟨b, hb⟩ := hs (snd T U) (F.map p.op y)
    obtain ⟨f, hf⟩ := CocycleTorsor.exists_desc p (b ≫ q) (by
      intro Z c d hcd
      rw [← Category.assoc, ← Category.assoc, he]
      simpa only [op_comp, F.map_comp, ConcreteCategory.comp_apply, hb] using
        congrArg (fun k => F.map k.op y) hcd)
    obtain ⟨h₄, h₅, h₆⟩ := hcov
    refine ⟨f, Presieve.isSeparatedFor_singleton.mp (isSheafFor_singleton hF p).isSeparatedFor ?_⟩
    change F.map p.op (F.map f.op z) = _
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, hf, op_comp, F.map_comp,
      ConcreteCategory.comp_apply, hz, hb]
  exact ⟨{ homEquiv := Equiv.ofBijective _ ⟨inj _, surj _⟩
           homEquiv_comp := by
             intro T W f g
             change F.map (f ≫ g).op z = F.map f.op (F.map g.op z)
             rw [op_comp, F.map_comp, ConcreteCategory.comp_apply] }⟩
end Presentation

variable (A : Action G F)

/-- The chart `G × U` maps to the affine torsor of the extended cocycle.
Its open image represents the original sheaf. -/
lemma affine [IsAffine S] (hF : Presheaf.IsSheaf (fppfTopology S) F)
    {U : Over S} [IsAffine U.left] [Flat U.hom] [Surjective U.hom]
    [LocallyOfFinitePresentation U.hom] (x : F.obj (op U)) (A : Action G F)
    (emb : G ⟶ H) [IsOpenImmersion emb.hom.hom.left] [IsAffineHom H.X.hom] :
    ∃ X, Nonempty (F.RepresentableBy X) := by
  let ξ := (A.cocycle x).map emb
  let j := emb.hom.hom ⊗ₘ 𝟙 U
  have hj : IsOpenImmersion j.left := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    inferInstance inferInstance (Over.w emb.hom.hom).symm (Over.w (𝟙 U)).symm
  have hp : LocallyOfFinitePresentation (CocycleTorsor.proj ξ).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (CocycleTorsor.quotient ξ).isPullback inferInstance
  let q := j ≫ CocycleTorsor.proj ξ
  have : Flat q.left := inferInstanceAs (Flat (j.left ≫ (CocycleTorsor.proj ξ).left))
  have : LocallyOfFinitePresentation q.left := inferInstanceAs
    (LocallyOfFinitePresentation (j.left ≫ (CocycleTorsor.proj ξ).left))
  have hm {T : Over S} (a : T ⟶ G.X ⊗ U) : a ≫ q =
      CocycleTorsor.mk ξ (a ≫ fst _ _ ≫ emb.hom.hom) (a ≫ snd _ _) := by
    unfold q
    rw [CocycleTorsor.mk, ← Category.assoc a j, ← lift_comp_fst_snd (a ≫ j)]
    simp only [j, Category.assoc, tensorHom_fst, tensorHom_snd, Category.comp_id]
  obtain ⟨X, p, k, hcov, hk, he⟩ := openImage q
  refine ⟨X, represent hF p hcov (A.coverSection x) ?_ (U := U) ?_⟩
  · intro T a b
    have : Mono emb.hom.hom := Over.mono_of_mono_left _
    rw [← cancel_mono k, Category.assoc, Category.assoc, he, hm, hm,
      CocycleTorsor.mk_eq_mk_iff, A.coverSection_map, A.coverSection_map]
    change a ≫ fst _ _ ≫ emb.hom.hom = (b ≫ fst _ _ ≫ emb.hom.hom) *
      ((A.cocycle x).toFun (b ≫ snd _ _) (a ≫ snd _ _) ≫ emb.hom.hom) ↔ _
    rw [← Category.assoc, ← Category.assoc b, ← MonObj.mul_comp, cancel_mono]
    constructor
    · intro e
      rw [e, A.mul_act, A.cocycle_act]
    · intro e
      apply (A.simplyTransitive _ _).unique e
      rw [A.mul_act, A.cocycle_act]
  · intro T a y
    refine ⟨lift (A.diff (F.map a.op x) y) a, ?_⟩
    rw [A.coverSection_map, lift_fst, lift_snd, A.diff_act]

/-- Restrict a simply transitive action to schemes over a new base. -/
def restrict {B : Scheme.{u}} (b : B ⟶ S) :
    Action ((baseChange b).obj G) ((Over.map b).op ⋙ F) where
  act {T} g x := A.act (baseChangePointsEquiv b G T g) x
  one_act x := by rw [map_one, A.one_act]
  mul_act g h x := by rw [map_mul, A.mul_act]
  naturality := by
    intro Z W t g x
    rw [baseChangePointsEquiv_naturality]
    exact A.naturality ((Over.map b).map t) _ _
  simplyTransitive := by
    intro Z x y
    obtain ⟨g, hg, hu⟩ := A.simplyTransitive (Z := (Over.map b).obj Z) x y
    refine ⟨(baseChangePointsEquiv b G Z).symm g, by simpa only [MulEquiv.apply_symm_apply] using hg, ?_⟩
    intro h hh
    apply (baseChangePointsEquiv b G Z).injective
    rw [MulEquiv.apply_symm_apply]
    exact hu _ hh

variable (emb : G ⟶ H) [IsOpenImmersion emb.hom.hom.left] [IsAffineHom H.X.hom]
include emb A in
lemma globalModel (hF : Presheaf.IsSheaf (fppfTopology S) F)
    (V : Over S) [Flat V.hom] [Surjective V.hom] [LocallyOfFinitePresentation V.hom]
    (x : F.obj (op V)) : ∃ X, Nonempty (F.RepresentableBy X) := by
  have localRep {B : Scheme.{u}} [IsAffine B] (b : B ⟶ S) :
      ∃ X, Nonempty (((Over.map b).op ⋙ F).RepresentableBy X) := by
    let W := (Over.pullback b).obj V
    have : Flat W.hom := inferInstanceAs (Flat (pullback.snd V.hom b))
    have : Surjective W.hom := inferInstanceAs (Surjective (pullback.snd V.hom b))
    have : LocallyOfFinitePresentation W.hom :=
      inferInstanceAs (LocallyOfFinitePresentation (pullback.snd V.hom b))
    let r := Langlands.AlgebraicGeometry.affineFppfRefinement W
    have := r.isAffine
    have := r.flat
    have := r.surjective
    have := r.locallyOfFinitePresentation
    let t := (Over.mapPullbackAdj b).homEquiv r.cover V |>.symm r.map
    have : IsOpenImmersion ((baseChange b).map emb).hom.hom.left := by
      have houter : IsPullback
          (((baseChange b).map emb).hom.hom.left ≫ pullback.snd H.X.hom b)
          (pullback.fst G.X.hom b) b (emb.hom.hom.left ≫ H.X.hom) := by
        change IsPullback (((Over.pullback b).map emb.hom.hom).left ≫ _) _ _ _
        rw [Over.w emb.hom.hom]
        have e : ((Over.pullback b).map emb.hom.hom).left ≫ pullback.snd H.X.hom b =
            pullback.snd G.X.hom b := Over.w _
        rw [e]
        exact (IsPullback.of_hasPullback G.X.hom b).flip
      exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
        (houter.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback H.X.hom b).flip).flip
        inferInstance
    have : IsAffineHom ((baseChange b).obj H).X.hom :=
      inferInstanceAs (IsAffineHom (pullback.snd H.X.hom b))
    exact affine (F := (Over.map b).op ⋙ F)
      (((Scheme.fppfTopology.overMapPullback (Type (u + 1)) b).obj ⟨F, hF⟩).property)
      (U := r.cover) (F.map t.op x) (restrict A b) ((baseChange b).map emb)
  choose Y hY using fun i => localRep (S.affineCover.f i)
  let e := fun i => (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _)
    (Classical.choice (hY i))
  obtain ⟨Z, ⟨eZ⟩⟩ := LocalRepresentation.exists_representation hF S.affineCover Y e
  exact ⟨Z, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm eZ⟩⟩

end Langlands.GroupScheme.PresheafTorsor.OpenModel
