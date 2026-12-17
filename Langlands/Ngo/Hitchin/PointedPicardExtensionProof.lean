import Langlands.Ngo.Hitchin.PointedPicardExtension
import Langlands.Ngo.Hitchin.PicardExtension
import Langlands.Ngo.Hitchin.CocharacterInterpolationProof
import Langlands.Ngo.Hitchin.PointedPicardSheavesProof
import Langlands.Ngo.Hitchin.ComponentRelationsProof
import Langlands.GroupScheme.TorsorModificationProof
import Langlands.AlgebraicGeometry.EtaleFamilyComponentMapProof

/-! # Extension of Picard components and the projection on the pointed base -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u v w d e

namespace Langlands.Ngo.Hitchin

/-- Sections on both pieces push forward along the equivariant map. -/
private theorem map_modification {S : Scheme.{u}} {G' G : GroupScheme S} {φ : G' ⟶ G}
    {F' : FppfTorsor G'} {F : FppfTorsor G} (α : Along φ F' F)
    {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D} {g : K ⟶ G'.X}
    (h : IsModification i j g F') : IsModification i j (g ≫ φ.hom.hom) F := by
  obtain ⟨s, t, ht⟩ := h
  refine ⟨s ≫ α.hom, t ≫ α.hom, ?_⟩
  rw [← Category.assoc, ht, α.equivariant, Category.assoc]

/-- Glue over one geometric curve, using the group itself as affine ambient group. -/
private theorem exists_modification_on_square {S : Scheme.{u}} (G : GroupScheme S)
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (Q : ModificationSquare S) (g : Q.K ⟶ G.X) :
    ∃ F : FppfTorsor G, IsModification Q.i Q.j g F := by
  have : IsOpenImmersion (𝟙 G : G ⟶ G).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 G.X.left))
  exact (torsorModificationStatement S G G (𝟙 G) Q.U Q.D Q.K Q.i Q.j Q.overlap Q.excision g).1

section

variable {B : Scheme.{u}} {X A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J J' : CommGroupScheme C.left} (i : J' ⟶ J)
  {a : Parameter X C A} {x : A ⟶ X} {b : A.left ⟶ T.left} {w : A.left ⟶ P.left}
  {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  {R : RootDatum I M N}

/-- After the pullback adjunction, the transition is postcomposed with the
original group map, where the chart compatibility applies. -/
private theorem map_values {H' : RegularTorusChart rs π P J' M}
    {H : RegularTorusChart rs π P J M} (h : CompatibleTorusCharts i H' H)
    (E : FramedModification X rs π P a x b w) (ν : N) (g : E.Q.K ⟶ (centralizer X J' a).X)
    (hg : HasCocharacterValues X a x b w R H' E ν g) :
    HasCocharacterValues X a x b w R H E ν
      (g ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange a.left).map i)).hom.hom) := by
  have he : baseChangePointsEquiv a.left J.toGrp E.Q.K
        (g ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange a.left).map i)).hom.hom) =
      baseChangePointsEquiv a.left J'.toGrp E.Q.K g ≫ (CommGroupScheme.groupHom i).hom.hom :=
    Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj a.left) g
      (CommGroupScheme.groupHom i).hom.hom
  intro χ
  let e := E.E.restrict ((Over.map a.left).map E.Q.j)
  have ev := (congrArg (H.ev e) he).trans (h e _)
  exact (congrArg (fun k => k (Multiplicative.ofAdd χ)) ev).trans (hg χ)

variable [Smooth J.X.hom] [Smooth J'.X.hom]

/-- On each curve use extension of structure group on components. Its formula
on representatives determines the homomorphism uniquely. -/
private theorem unique_extension (a : Parameter X C A) (h' : GeometricCentralizersAffine X J' a)
    (h : GeometricCentralizersAffine X J a) : ∃! f, IsPicardExtensionMap i a h' h f := by
  let f : GeometricComponentHom (geometricPicardGroup X J' a h') (geometricPicardGroup X J a h) :=
    fun t => by
      letI := h' t
      letI := h t
      letI := centralizer_smooth X J' (testParameter X a (Over.mk t.s))
      letI := centralizer_smooth X J (testParameter X a (Over.mk t.s))
      exact picardComponentsMap (testCurve X A (Over.mk t.s))
        ((CommGroupScheme.baseChange (testParameter X a (Over.mk t.s)).left).map i)
  have hf : IsPicardExtensionMap i a h' h f := by
    intro t U Y H' H j F'
    have : IsAffineHom H'.X.hom := h' t
    have : IsAffineHom H.X.hom := h t
    have : Smooth H'.X.hom := centralizer_smooth X J' (testParameter X a U)
    have : Smooth H.X.hom := centralizer_smooth X J (testParameter X a U)
    exact ⟨Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom j) F',
      fun _ α => picardComponentsMap_class Y j α⟩
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  funext t
  refine DFunLike.ext (f' t) (f t) ?_
  intro z
  obtain ⟨F', rfl⟩ := picardClass_surjective (testCurve X A (Over.mk t.s))
    (testCentralizer X J' a (Over.mk t.s)) z
  obtain ⟨F, ⟨α⟩⟩ := (hf t F').1
  exact ((hf' t F').2 F α).trans ((hf t F').2 F α).symm

/-- A transition realizing the cocharacter on the geometric curve gives
representatives in both torsor groupoids with the same label. -/
private theorem map_label_on_square (D' : PicardModel X rs π P a x b w R J')
    (D : PicardModel X rs π P a x b w R J) (h : CompatibleTorusCharts i D'.chart D.chart)
    {f : GeometricComponentHom (geometricPicardGroup X J' a D'.affine)
      (geometricPicardGroup X J a D.affine)} (hf : IsPicardExtensionMap i a D'.affine D.affine f)
    (t : Geometric A.left) (ν : N)
    (E : FramedModification X rs π P (testParameter X a (Over.mk t.s))
      (testProjection A (Over.mk t.s) ≫ x) (t.s ≫ b) (t.s ≫ w))
    (g : E.Q.K ⟶ (testCentralizer X J' a (Over.mk t.s)).X)
    (hg : HasCocharacterValues X (testParameter X a (Over.mk t.s))
      (testProjection A (Over.mk t.s) ≫ x) (t.s ≫ b) (t.s ≫ w) R D'.chart E ν g) :
    f t (D'.q t ν) = D.q t ν := by
  let H := (testCentralizer X J' a (Over.mk t.s)).toGrp
  have : IsAffineHom H.X.hom := D'.affine t
  have : Smooth H.X.hom := centralizer_smooth X J' (testParameter X a (Over.mk t.s))
  obtain ⟨F', hF'⟩ := exists_modification_on_square H E.Q g
  obtain ⟨F, ⟨α⟩⟩ := (hf t F').1
  have hF := map_modification α hF'
  have hq' := D'.modification t E ν g F' hg hF'
  have hq := D.modification t E ν _ F (map_values i h E ν g hg) hF
  exact (congrArg (f t) hq'.symm).trans (((hf t F').2 F α).trans hq)

end

/-- Extension from the relative identity component induces the projection
between the two étale quotients of the cocharacter lattice. -/
theorem pointedPicardExtension : PointedPicardExtensionStatement.{u,v,w,d,e} := by
  intro k _ X _ _ A T C π rs _ P _ a x r hr S c z b w J J' _ _ _ i hι
    I M _ N _ _ _ R D D' h S' G _ _ ρ K _ _ _ W₀ F hF p hd' hd
  refine ⟨unique_extension i c D'.affine D.affine, ?_⟩
  intro f hf
  have hq : ∀ t ν, f t (D'.q t ν) = D.q t ν := by
    obtain ⟨E, g, hg, _⟩ := cocharacterInterpolation k X A T C π rs P a x r hr J' I M N R
      D'.chart D'.affine D'.q D'.modification
    intro t ν
    obtain ⟨E', g', hg', _⟩ := E.exists_test R D'.chart (Over.mk t.s) g hg
    exact map_label_on_square i D' D h hf t ν E' (g' ν) (hg' ν)
  obtain ⟨⟨_, _, hreal', ho'⟩, ⟨_, _, hreal, ho⟩, _⟩ :=
    pointedPicardSheaves k X A T C π rs P a x r hr J J' (CommGroupScheme.groupHom i)
      hι I M N R D D' S' G ρ K W₀ F hF hd' hd
  obtain ⟨_, _, _, _, hrel⟩ := (cocharacterRelations.{d,u,e,u+1} N K).2 G ρ W₀
  exact ⟨hq, Langlands.AlgebraicGeometry.etaleFamilyComponentMap S.left _ _ _ _ N D'.q D.q
    (neutralRelations ρ ∘ p) (componentRelations ρ W₀ ∘ p) ho'.1 ho.1
    (fun y => (hrel (p y)).2) hreal' hreal f hq⟩

end Langlands.Ngo.Hitchin
