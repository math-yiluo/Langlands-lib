import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Langlands.Geometry.EtaleGodement
import Langlands.Shimura.Coefficients.TorsorSectionSplittingStatement
import Langlands.Topology.LocalHomeomorphPoints

/-! # Torsor sections on the local-homeomorphism site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.Shimura.Coefficients
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Topological

open TopCat.LocalHomeomorphOver

variable {B : TopCat.{0}} {G : Type} [Group G]

private theorem product_point_ext {U V : B.LocalHomeomorphOver} {a b : (U ⨯ V).left}
    (ha : (prod.fst : U ⨯ V ⟶ U).left a = (prod.fst : U ⨯ V ⟶ U).left b)
    (hb : (prod.snd : U ⨯ V ⟶ V).left a = (prod.snd : U ⨯ V ⟶ V).left b) : a = b := by
  let x := (U ⨯ V).hom a
  let incl := MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ B
  have hw : (U ⨯ V).hom b = x := by
    calc
      _ = U.hom ((prod.fst : U ⨯ V ⟶ U).left b) :=
        (ConcreteCategory.congr_hom (MorphismProperty.Over.w (prod.fst : U ⨯ V ⟶ U)) b).symm
      _ = U.hom ((prod.fst : U ⨯ V ⟶ U).left a) :=
        congrArg (fun y : U.left => U.hom y) ha.symm
      _ = x := ConcreteCategory.congr_hom (MorphismProperty.Over.w (prod.fst : U ⨯ V ⟶ U)) a
  let a' : singletonOver x ⟶ incl.obj (U ⨯ V) := (fiberAtEquiv x (U ⨯ V)).symm ⟨a, rfl⟩
  let b' : singletonOver x ⟶ incl.obj (U ⨯ V) := (fiberAtEquiv x (U ⨯ V)).symm ⟨b, hw⟩
  have h : a' = b' := by
    apply BinaryFan.IsLimit.hom_ext (isLimitOfHasBinaryProductOfPreservesLimit incl U V)
    · apply Over.OverMorphism.ext
      ext z
      exact ha
    · apply Over.OverMorphism.ext
      ext z
      exact hb
  exact congrArg (fun f : singletonOver x ⟶ incl.obj (U ⨯ V) => f.left PUnit.unit) h

variable (Y : Action B.LocalHomeomorphOver G)

/-- The deck action is free and transitive in each nonempty fibre of the local homeomorphism. -/
def FibresSimplyTransitive : Prop :=
  ∀ a b : Y.V.left, Y.V.hom a = Y.V.hom b → ∃! g : G, (Y.ρ g).asHom.left a = b

private abbrev graph (U : Over Y.V) (g : G) : U.left ⟶ Y.V ⨯ U.left :=
  prod.lift (U.hom ≫ (Y.ρ g).asHom) (𝟙 U.left)

private theorem graphs_cover (hY : FibresSimplyTransitive Y) (U : Over Y.V) :
    Sieve.ofArrows (fun _ : G => U.left) (graph Y U) ∈ (topology B) (Y.V ⨯ U.left) := by
  apply mem_topology_iff.mpr
  intro z
  let v := (prod.snd : Y.V ⨯ U.left ⟶ U.left).left z
  let y := (prod.fst : Y.V ⨯ U.left ⟶ Y.V).left z
  have e : Y.V.hom (U.hom.left v) = Y.V.hom y :=
    (ConcreteCategory.congr_hom (MorphismProperty.Over.w U.hom) v).trans
      ((ConcreteCategory.congr_hom (MorphismProperty.Over.w
        (prod.snd : Y.V ⨯ U.left ⟶ U.left)) z).trans
      (ConcreteCategory.congr_hom (MorphismProperty.Over.w
        (prod.fst : Y.V ⨯ U.left ⟶ Y.V)) z).symm)
  obtain ⟨g, hg, _⟩ := hY _ _ e
  refine ⟨U.left, graph Y U g, Sieve.ofArrows_mk _ _ g, v, ?_⟩
  apply product_point_ext
  · change ((graph Y U g ≫ prod.fst).left v) = y
    rw [prod.lift_fst]
    exact hg
  · change ((graph Y U g ≫ prod.snd).left v) = v
    simp

private instance (R : Type) [CommRing R] : (forget (ModuleCat.{0} R)).IsCorepresentable :=
  (Langlands.Geometry.EtaleGodement.moduleForgetCorepresentable R).isCorepresentable

/-- Restriction to the deck graphs splits sections on the product with the torsor. -/
theorem topologicalTorsorSectionSplitting (hY : FibresSimplyTransitive Y)
    (R : Type) [CommRing R] : TorsorSectionSplitting (R := R) (topology B) Y := by
  intro H U
  let P := H.obj ⋙ forget (ModuleCat.{0} R)
  have hP : Presieve.IsSheaf (topology B) P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose (topology B) (forget (ModuleCat.{0} R))).obj H).property
  have hγ := hP.isSheafFor _ (graphs_cover Y hY U)
  rw [Function.bijective_iff_existsUnique]
  intro t
  have ht : Presieve.Arrows.Compatible P (graph Y U) t := by
    intro g h V f k heq
    have hfk : f = k := by
      simpa only [Category.assoc, prod.lift_snd, Category.comp_id] using
        congrArg (fun a => a ≫ prod.snd) heq
    subst k
    by_cases hV : Nonempty V.left
    · obtain ⟨z⟩ := hV
      let a := U.hom.left (f.left z)
      have eq : (Y.ρ g).asHom.left a = (Y.ρ h).asHom.left a := by
        have e := congrArg (fun a : V ⟶ Y.V ⨯ U.left => (a ≫ prod.fst).left z) heq
        simp only [Category.assoc, prod.lift_fst] at e
        exact e
      obtain ⟨j, _, hj⟩ := hY a ((Y.ρ g).asHom.left a)
        (ConcreteCategory.congr_hom (MorphismProperty.Over.w (Y.ρ g).asHom) a).symm
      obtain rfl : h = g := (hj h eq.symm).trans (hj g rfl).symm
      rfl
    · have hEmpty : (⊥ : Sieve V) ∈ (topology B) V :=
        mem_topology_iff.mpr (fun z => (hV ⟨z⟩).elim)
      have hcover : Sieve.generate (⊥ : Presieve V) ∈ (topology B) V := by
        simpa only [Sieve.generate_bot] using hEmpty
      apply (hP.isSheafFor _ hcover).isSeparatedFor.ext
      exact fun _ _ h => h.elim
  obtain ⟨s, hs, hu⟩ := (Presieve.isSheafFor_arrows_iff P (graph Y U)).mp hγ t ht
  exact ⟨s, funext hs, fun r hr => hu r (fun g => congrFun hr g)⟩

end Topological

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] {G : Type} [Group G]
  (Y : Action X.left.Etale G)

/-- Analytification retains the geometric free-transitive action on each fibre. -/
theorem classicalAction_fibresSimplyTransitive (hY : IsFiniteGeometricTorsor X.left Y) :
    FibresSimplyTransitive (((classicalSiteMap X).mapAction G).obj Y) := by
  intro a b hab
  let a' : RingPoint ℂ ((complexEtaleOver X).obj Y.V).left ℂ := a
  let b' : RingPoint ℂ ((complexEtaleOver X).obj Y.V).left ℂ := b
  have e : a'.left ≫ Y.V.hom = b'.left ≫ Y.V.hom :=
    congrArg (fun x : RingPoint ℂ X ℂ => x.left) hab
  obtain ⟨g, hg, hu⟩ := hY.2.2.2 ℂ a'.left b'.left e
  refine ⟨g, ?_, fun g' h => hu g'
    (congrArg (fun x : RingPoint ℂ ((complexEtaleOver X).obj Y.V).left ℂ => x.left) h)⟩
  apply RingPoint.ext
  exact hg

/-- The complex points of a geometric torsor cover the complex points of its base. -/
theorem classicalAction_surjective (hY : IsFiniteGeometricTorsor X.left Y) :
    Function.Surjective (((classicalSiteMap X).obj Y.V).hom) := by
  intro x
  let x' : RingPoint ℂ X ℂ := x
  obtain ⟨y, hy⟩ := hY.2.2.1 (x'.left (default : Spec (.of ℂ)))
  have : Etale Y.V.hom := Y.V.prop
  obtain ⟨a, ha, _⟩ :=
    Scheme.exists_fac_of_etale_of_isSepClosed Y.V.hom x'.left y hy
  let a' : RingPoint ℂ ((complexEtaleOver X).obj Y.V).left ℂ :=
    Over.homMk a (by
      change a ≫ (Y.V.hom ≫ X.hom) = _
      rw [← Category.assoc, ha]
      exact Over.w x')
  refine ⟨a', ?_⟩
  apply RingPoint.ext
  exact ha

end Langlands.Cohomology.ArtinComparison
