import Langlands.GroupScheme.Loop.CameralTangent
import Langlands.Ngo.CameralLieCentralizer
import Langlands.Ngo.CameralEvaluation

/-! # Invariance of the section vector under generically conjugate cameral transport -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop.CameralFrameMap

open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.Lie SectionTangent ActionStabilizer

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T U V : Over S} {c d : T ⟶ A.base.bundle} (F : CameralFrameMap d c)

variable {G : GroupScheme S} [b : SchemeAction G V] (ε : A.base.bundle ⟶ V)
  (L : LieChart G V) {E : Evaluation A (fibreGroup b ε)} (hE : E.IsRoot)

/-- Conjugacy of the two ambient tangent elements can be tested after base change. -/
def ConjugateAt (j : relativeKernel (fibreGroup b ε) (Over.mk c.left)) (g : U ⟶ T) : Prop :=
  ∃ r : U ⟶ G.X,
    (infinitesimalProj U ≫ r) * (infinitesimalMap g ≫ (differential ε c j).val) *
      (infinitesimalProj U ≫ r)⁻¹ =
      infinitesimalMap g ≫ (differential ε d (F.pullTangent hE j)).val

/-- It suffices to recognize conjugacy from equality of the character values at
one pair of matching frames after pulling back to the thickening of the test. -/
theorem conjugateAt_of_evaluation
    (j : relativeKernel (fibreGroup b ε) (Over.mk c.left)) (g : U ⟶ T)
    (p : Frame A (.id ρ) (g ≫ d))
    (matchEval : ∀ (y : Over.mk (infinitesimalProj U ≫ g ≫ d).left ⟶ (fibreGroup b ε).X)
      (x : Over.mk (infinitesimalProj U ≫ g ≫ c).left ⟶ (fibreGroup b ε).X),
      E.eval (p.restrict (infinitesimalProj U) rfl) y =
        E.eval ((F.map g rfl rfl p).restrict (infinitesimalProj U) rfl) x →
      ∃ r : U ⟶ G.X,
        (infinitesimalProj U ≫ r) * ambient ε (infinitesimalProj U ≫ g ≫ c) x *
          (infinitesimalProj U ≫ r)⁻¹ = ambient ε (infinitesimalProj U ≫ g ≫ d) y) :
    F.ConjugateAt ε hE j g := by
  have hc : infinitesimalMap g ≫ infinitesimalProj T ≫ c = infinitesimalProj U ≫ g ≫ c :=
    infinitesimalMap_proj_assoc g c
  have hd : infinitesimalMap g ≫ infinitesimalProj T ≫ d = infinitesimalProj U ≫ g ≫ d :=
    infinitesimalMap_proj_assoc g d
  have hv := F.eval_pullTangent hE j (infinitesimalMap g) hd hc
    (p.restrict (infinitesimalProj U) rfl)
  have hm := F.naturality g rfl rfl p (infinitesimalProj U) rfl rfl
  have hm' : F.map (infinitesimalMap g ≫ infinitesimalProj T)
      ((Category.assoc _ _ _).trans hd) ((Category.assoc _ _ _).trans hc)
      (p.restrict (infinitesimalProj U) rfl) = (F.map g rfl rfl p).restrict (infinitesimalProj U) rfl := by
    refine Eq.trans ?_ hm
    generalize_proofs hd' hc' hd'' hc''
    congr 1
    exact infinitesimalMap_proj g
  rw [hm'] at hv
  obtain ⟨r, hr⟩ := matchEval _ _ hv
  refine ⟨r, ?_⟩
  unfold overParameter at hr
  rw [ambient_comp ε _ _ hc, ambient_comp ε _ _ hd] at hr
  exact hr

/-- The transported vector has the original invariant if the tests on which the
ambient tangents are conjugate jointly detect maps to the invariant base. -/
theorem vector_invariant_of_conjugate (χ : V ⟶ A.base.bundle)
    (hi : b.hom ≫ χ = snd G.X V ≫ χ) (hε : ε ≫ χ = 𝟙 _)
    (j : relativeKernel (fibreGroup b ε) (Over.mk c.left))
    (hj : differential ε c j = L.points T (c ≫ ε))
    (detect : ∀ x y : T ⟶ A.base.bundle,
      (∀ {U : Over S} (g : U ⟶ T), F.ConjugateAt ε hE j g → g ≫ x = g ≫ y) → x = y) :
    F.vector ε L hE j ≫ χ = c := by
  apply detect
  intro U g hg
  obtain ⟨r, hr⟩ := hg
  have eq : g ≫ F.vector ε L hE j = r • (g ≫ c ≫ ε) := by
    apply (L.points U).injective
    apply Subtype.ext
    rw [L.naturality, F.vector_points, L.adjoint, L.naturality, ← hj, hr]
  rw [← Category.assoc, eq]
  change (lift r (g ≫ c ≫ ε) ≫ b.hom) ≫ χ = _
  rw [Category.assoc, hi, lift_snd_assoc, Category.assoc, Category.assoc, hε, Category.comp_id]

end Langlands.GroupScheme.Loop.CameralFrameMap

namespace Langlands.GroupScheme.Loop.CameralFrameMap

open Langlands.GroupScheme.Lie
open ToralTwist
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {C : Type u} [CommRing C] [Algebra k C]
  {c d : T ⟶ A.base.bundle} {E : Evaluation A K.centralizer}
  (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))

/-- Express the lift in a frame as a point of the split Cartan. -/
def Coordinates (r : Frame A (.id ρ) c) (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C) : Prop :=
  ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom =
    i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op

/-- A group point carrying the specified regular toral element to the split
Kostant section. The equation uses the adjoint representation on dual numbers. -/
def Diagonalizes (ε : toralBase k p.rootDatum ⟶ vectorScheme G)
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C) (g : Lie.AffinePoints G C) : Prop :=
  IsUnit (x (rootDiscriminant k p.rootDatum).val) ∧
    ∃ ξ : lieKernel p.torus.toGrp C, IsToralTangent ξ x ∧
      Lie.vectorPoints G C (G.adjoint C g (toralVector p ξ)) =
        (algSpec (CommRingCat.of k)).map
          (CommAlgCat.ofHom (x.comp (toralInvariants k p.rootDatum).val)).op ≫ ε

variable {K i}

private theorem toral_point (hE : K.IsCameralEvaluation E)
    {r : Frame A (.id ρ) c} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C}
    (hx : Coordinates (e := e) i r x) {g : Lie.AffinePoints G C}
    (hg : Diagonalizes (p := p) ε x g) (y : Over.mk c.left ⟶ K.centralizer.X) :
    ∃ t : Lie.AffinePoints p.torus.toGrp C,
      (B.splitGroupFrame r.s).symm (K.groupElement y) =
        i.hom ≫ (g * (t ≫ p.inclusion.hom.hom) * g⁻¹) ∧
      ∀ lam : characterLattice p.torus,
        E.eval r y (.ofAdd (e.weightEquiv lam)) =
          Units.map i.hom.left.appTop.hom.toMonoidHom
            (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom
              (SplitCharacterPoint.value lam t)) := by
  obtain ⟨j, hj, h⟩ := hE
  obtain ⟨z, hz, hv⟩ := h r C i x hx y
  obtain ⟨hu, ξ, hξ, hg⟩ := hg
  obtain ⟨t, ht, hm⟩ := hj C x hu ξ hξ g hg z
  refine ⟨t, ?_, fun l => ?_⟩
  · apply Over.OverMorphism.ext
    rw [hz, ht, Over.comp_left]
  · rw [hv, hm]

/-- Equal evaluations in a common outer frame identify the torus points.
The ratio of the two diagonalizing elements then conjugates the original
centralizer elements in the twisted group. -/
theorem conjugate_of_values (hE : K.IsCameralEvaluation E)
    {r : Frame A (.id ρ) c} {r' : Frame A (.id ρ) d} (hs : r'.s = r.s)
    {x x' : toralAlgebra k (characterLattice p.torus) →ₐ[k] C}
    (hx : Coordinates (e := e) i r x) (hx' : Coordinates (e := e) i r' x')
    {g g' : Lie.AffinePoints G C}
    (hg : Diagonalizes (p := p) ε x g) (hg' : Diagonalizes (p := p) ε x' g')
    (y : Over.mk c.left ⟶ K.centralizer.X) (y' : Over.mk d.left ⟶ K.centralizer.X)
    (he : E.eval r y = E.eval r' y') :
    B.splitGroupFrame r.s (i.hom ≫ (g' * g⁻¹)) * K.groupElement y *
      (B.splitGroupFrame r.s (i.hom ≫ (g' * g⁻¹)))⁻¹ = K.groupElement y' := by
  obtain ⟨t, ht, hv⟩ := toral_point hE hx hg y
  obtain ⟨t', ht', hv'⟩ := toral_point hE hx' hg' y'
  have h : t = t' := by
    apply SplitCharacterPoint.ext_of_isSplitTorus p.isSplitTorus
    intro l
    have h1 := hv l
    rw [he, hv'] at h1
    exact Units.map_injective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv).1
      (Units.map_injective (ConcreteCategory.bijective_of_isIso i.hom.left.appTop).1 h1.symm)
  apply (B.splitGroupFrame r.s).symm.injective
  rw [hs, ← h] at ht'
  rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply, ht, ht']
  simp only [MonObj.comp_mul, GrpObj.comp_inv]
  group

end Langlands.GroupScheme.Loop.CameralFrameMap
