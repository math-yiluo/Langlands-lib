import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.SchemeActionQuotientGeometry
import Langlands.GroupScheme.NormalQuotientOpenGluing
import Langlands.GroupScheme.HomogeneousQuotientBaseChange
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

/-! # Quotients of torsors by subgroups with quasi-affine homogeneous space -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

namespace Langlands.GroupScheme.FppfTorsor

namespace Orbit

variable {S : Scheme.{u}} {H G : GroupScheme S} (P : FppfTorsor G)

/-- The tautological point of the torsor over its own total space. -/
private def point (T : Over P.X.left) : (Over.map P.X.hom).obj T ⟶ P.X :=
  Over.homMk T.hom rfl

/-- Trivialize by sending `x` to the group element sending `x` to the tautological
point. The order here turns the left action into right multiplication by inverses. -/
private theorem trivialize :
    ∃ e : (Over.pullback P.X.hom).obj P.X ≅ (Over.pullback P.X.hom).obj G.X,
      ∀ (T : Over P.X.left) (x : T ⟶ (Over.pullback P.X.hom).obj P.X),
        ((Over.mapPullbackAdj P.X.hom).homEquiv T G.X).symm (x ≫ e.hom) •
          ((Over.mapPullbackAdj P.X.hom).homEquiv T P.X).symm x = point P T := by
  let b := P.X.hom
  let X := (Over.pullback b).obj P.X
  let a := Over.mapPullbackAdj b
  obtain ⟨g, hg, _⟩ := P.simplyTransitive ((a.homEquiv X P.X).symm (𝟙 X)) (point P X)
  let f := a.homEquiv X G.X g
  have hf (T : Over P.X.left) (x : T ⟶ X) :
      (a.homEquiv T G.X).symm (x ≫ f) • (a.homEquiv T P.X).symm x = point P T := by
    have h := congrArg ((Over.map b).map x ≫ ·) hg
    rw [ModObj.comp_smul, ← a.homEquiv_naturality_left_symm, Category.comp_id] at h
    have hpt : (Over.map b).map x ≫ point P X = point P T := Over.OverMorphism.ext (Over.w x)
    rw [a.homEquiv_naturality_left_symm, show (a.homEquiv X G.X).symm f = g from
      Equiv.symm_apply_apply _ _, h, hpt]
  have : IsIso f := by
    apply isIso_of_yoneda_map_bijective
    intro T
    constructor
    · intro x y he
      change x ≫ f = y ≫ f at he
      have h := hf T x
      rw [he, ← hf T y] at h
      exact (a.homEquiv T P.X).symm.injective (MulAction.injective _ h)
    · intro z
      let x := a.homEquiv T P.X (((a.homEquiv T G.X).symm z)⁻¹ • point P T)
      refine ⟨x, ?_⟩
      apply (a.homEquiv T G.X).symm.injective
      apply (P.simplyTransitive _ (point P T)).unique (hf T x)
      rw [show (a.homEquiv T P.X).symm x = _ from Equiv.symm_apply_apply _ _, smul_inv_smul]
  exact ⟨asIso f, hf⟩

private theorem orbit_iff {i : H ⟶ G} (Q : HomogeneousQuotientFromEmbedding.HomogeneousQuotient i)
    {T : Over S} (p x y : T ⟶ P.X) (g k : T ⟶ G.X) (hg : g • x = p) (hk : k • y = p) :
    (∃ h : T ⟶ H.X, (h ≫ i.hom.hom) • x = y) ↔ g ≫ Q.projection = k ≫ Q.projection := by
  rw [eq_comm (a := g ≫ Q.projection), Q.fibers, SubgroupFunctor.mem_range]
  apply exists_congr
  intro h
  rw [eq_inv_mul_iff_mul_eq]
  constructor
  · intro he
    apply (P.simplyTransitive x p).unique _ hg
    rw [mul_smul, he, hk]
  · intro he
    apply MulAction.injective k
    dsimp only
    rw [← mul_smul, he, hg, hk]

private abbrev action (i : H ⟶ G) : SchemeAction H P.X :=
  SchemeAction.restrict (H := G) P.action i

private theorem act {i : H ⟶ G} {T : Over S} (h : T ⟶ H.X) (x : T ⟶ P.X) :
    (action P i).act h x = (h ≫ i.hom.hom) • x :=
  SchemeAction.restrict_act (H := G) P.action i h x

private theorem free {i : H ⟶ G} [Mono i.hom.hom] (T : Over S) (p : T ⟶ P.X) :
    Function.Injective (fun h : T ⟶ H.X => (action P i).act h p) := by
  intro a b hab
  dsimp only at hab
  rw [act, act] at hab
  exact (cancel_mono i.hom.hom).mp ((P.simplyTransitive p _).unique hab rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the orbit sheaf to the torsor is represented by the
base change of the homogeneous quotient. -/
private theorem localIso {i : H ⟶ G} [Mono i.hom.hom]
    (Q : HomogeneousQuotientFromEmbedding.HomogeneousQuotient i) :
    Nonempty ((schemeYoneda P.X.left).obj ((Over.pullback P.X.hom).obj Q.scheme) ≅
      (Over.map P.X.hom).op ⋙ (action P i).quotientSheaf.obj) := by
  obtain ⟨e, he⟩ := trivialize P
  let b := P.X.hom
  let q := e.hom ≫ (Over.pullback b).map Q.projection
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : Smooth ((Over.pullback b).map Q.projection).left := (Q.baseChange b).smooth_projection
  have : Surjective ((Over.pullback b).map Q.projection).left := (Q.baseChange b).surjective_projection
  have : Smooth q.left := by dsimp only [q, Over.comp_left]; infer_instance
  have : Surjective q.left := by dsimp only [q, Over.comp_left]; infer_instance
  suffices ∃ d : (schemeYoneda P.X.left).obj ((Over.pullback b).obj Q.scheme) ≅
      (Over.map b).op ⋙ (action P i).quotientSheaf.obj,
      (schemeYoneda P.X.left).map q ≫ d.hom =
        NormalQuotient.restrictedPresentation b (action P i).quotientMap.hom from
    ⟨this.choose⟩
  apply NormalQuotient.exists_restriction_iso b (F := (action P i).quotientSheaf)
    _ (action P i).quotientMap_isLocallySurjective q
  intro T x y
  let a := Over.mapPullbackAdj b
  change (action P i).quotientMap.hom.app (op ((Over.map b).obj T))
      ⟨(a.homEquiv T P.X).symm x⟩ =
    (action P i).quotientMap.hom.app (op ((Over.map b).obj T))
      ⟨(a.homEquiv T P.X).symm y⟩ ↔ x ≫ _ = y ≫ _
  rw [(action P i).quotientMap_eq_iff (free P), ← (a.homEquiv T Q.scheme).symm.injective.eq_iff]
  dsimp only [q]
  rw [← Category.assoc, ← Category.assoc, a.homEquiv_naturality_right_symm,
    a.homEquiv_naturality_right_symm, ← orbit_iff P Q _ _ _ _ _ (he T x) (he T y)]
  simp only [act, a, b]

set_option backward.isDefEq.respectTransparency false in
private theorem affine_of_trivialization [IsAffine S] [IsAffineHom G.X.hom]
    {Z Q : Over S} (e : (Over.pullback P.X.hom).obj Z ≅ (Over.pullback P.X.hom).obj Q)
    [IsAffine Q.left] : IsAffine Z.left := by
  have : MorphismProperty.DescendsAlong (@IsAffineHom.{u})
      (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @IsAffineHom
  suffices IsAffineHom Z.hom from isAffine_of_isAffineHom Z.hom
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) (g := P.X.hom)
    ⟨⟨P.surjective, P.flat⟩, P.lfp⟩
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsAffineHom Q.hom := isAffineHom_of_isAffine Q.hom
  change IsAffineHom ((Over.pullback P.X.hom).obj Z).hom
  rw [← Over.w e.hom]
  have : IsAffineHom ((Over.pullback P.X.hom).obj Q).hom :=
    MorphismProperty.pullback_snd Q.hom P.X.hom inferInstance
  infer_instance

end Orbit

open Orbit

set_option backward.isDefEq.respectTransparency false in
/-- The orbit quotient of a torsor by a subgroup with quasi-affine homogeneous
space is quasi-affine. Affineness of the homogeneous space also descends. -/
theorem exists_orbit_quotient {S : Scheme.{u}} [IsAffine S] {H G : GroupScheme S}
    [IsAffineHom G.X.hom] {i : H ⟶ G} [Mono i.hom.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom]
    (Q : HomogeneousQuotientFromEmbedding.HomogeneousQuotient i)
    [Q.scheme.left.IsQuasiAffine] (P : FppfTorsor G) :
    ∃ (Z : Over S) (q : P.X ⟶ Z), Z.left.IsQuasiAffine ∧
      (IsAffine Q.scheme.left → IsAffine Z.left) ∧ Flat q.left ∧
      LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
      ∀ (T : Over S) (x y : T ⟶ P.X),
        x ≫ q = y ≫ q ↔ ∃ h : T ⟶ H.X, (h ≫ i.hom.hom) • x = y := by
  let b := Orbit.action P i
  obtain ⟨e⟩ := localIso P Q
  have := P.affine
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : IsAffineHom (pullback.fst Q.scheme.hom P.X.hom) :=
    MorphismProperty.pullback_fst _ _ P.affine
  have : (Limits.pullback Q.scheme.hom P.X.hom).IsQuasiAffine :=
    Scheme.IsQuasiAffine.of_isAffineHom (pullback.fst Q.scheme.hom P.X.hom)
  obtain ⟨Z, w, d, hZ⟩ := exists_representableBy_of_baseChange
    (π := P.X.hom) (F := b.quotientSheaf.obj) (q' := pullback.snd Q.scheme.hom P.X.hom)
    ((Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm e) b.quotientSheaf.property
  let f : (schemeYoneda S).obj (Over.mk w) ≅ b.quotientSheaf.obj :=
    Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _ d
  let R : b.QuotientRepresentation := {
    parameter := Over.mk w
    classMap := (schemeYoneda S).preimage (b.quotientMap.hom ≫ f.inv)
    iso := f
    comm := by rw [Functor.map_preimage, Category.assoc, f.inv_hom_id, Category.comp_id] }
  refine ⟨R.parameter, R.classMap, hZ, ?_, R.flat (free P),
    R.locallyOfFinitePresentation (free P), R.surjective, ?_⟩
  · intro hQ
    exact affine_of_trivialization P (Q := Q.scheme)
      (LocalRepresentation.localRepresentativeIso P.X.hom (Over.mk w) f _ e)
  · intro T x y
    rw [R.classMap_eq_iff, b.quotientMap_eq_iff (free P)]
    simp only [b, act]

end Langlands.GroupScheme.FppfTorsor
