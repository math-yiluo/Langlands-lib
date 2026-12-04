import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Reductive.ConnectedFibreLocusFibres
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Base change of a split pinning along a field extension

For a field extension `K / k` and a split pinning `p` of a connected reductive group `G` over
`k`, a base change of `p` is a split pinning of `G_K` whose torus is the base change `T_K` of
the pinned torus, embedded by the base change of the inclusion, whose roots, coroots and simple
roots are the base changes of those of `p`, and whose simple-root vectors are the images
`1 ⊗ X_a` of those of `p` in the Lie algebra of `G_K`. The module records the scalar extension
of rational points `G(k) → G_K(K)` on the pinned torus and states that every split pinning has a
base change along every field extension. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.GroupScheme

/-- The base change of an affine group scheme along a morphism of base schemes is affine. -/
instance isAffineHom_baseChange_obj {S S' : Scheme.{u}} (G : GroupScheme S)
    [IsAffineHom G.X.hom] (b : S' ⟶ S) :
    IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  ConnectedFibreLocus.isAffineHom_baseChange b G

namespace SplitPinning

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)

omit [IsAffineHom G.X.hom] in
/-- A group with a split pinning is locally of finite type over the field. -/
theorem locallyOfFiniteType [IsAffineHom G.X.hom] (p : SplitPinning G) :
    LocallyOfFiniteType G.X.hom := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  infer_instance

/-- The base change `T_K` of the pinned torus. -/
abbrev baseChangeTorus : CommGroupScheme (Spec (CommRingCat.of K)) :=
  (CommGroupScheme.baseChange (baseMap k K)).obj p.torus

/-- The base change `T_K → G_K` of the inclusion of the pinned torus. -/
abbrev baseChangeInclusion : (p.baseChangeTorus K).toGrp ⟶ baseChanged k K G :=
  (GroupScheme.baseChange (baseMap k K)).map p.inclusion

/-- The image `1 ⊗ X` in the Lie algebra of `G_K` of a vector `X` of the Lie algebra of `G`. -/
def lieBaseChange (X : Additive (lieKernel G (CommRingCat.of k))) :
    Additive (lieKernel (baseChanged k K G) (CommRingCat.of K)) :=
  letI := p.locallyOfFiniteType
  Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[k] X)

/-- A base change of the split pinning `p` along `K / k`: a split pinning of `G_K` with an
isomorphism of its torus onto `T_K` carrying its inclusion to the base change of the inclusion
of `p`, and a bijection of root indices under which roots and coroots correspond to the base
changes of those of `p`, simple roots correspond to simple roots, and the simple-root vectors
are the images `1 ⊗ X_a` of the simple-root vectors of `p`. -/
structure BaseChange where
  /-- The split pinning of `G_K`. -/
  pinning : SplitPinning (baseChanged k K G)
  /-- Its torus is the base change of the pinned torus. -/
  torusIso : pinning.torus ≅ p.baseChangeTorus K
  inclusion_eq :
    CommGroupScheme.groupHom torusIso.hom ≫ p.baseChangeInclusion K = pinning.inclusion
  /-- The correspondence of root indices. -/
  indexEquiv : pinning.rootIndex ≃ p.rootIndex
  simple_iff : ∀ i, i ∈ pinning.base.support ↔ indexEquiv i ∈ p.base.support
  root_eq : ∀ i, characterLattice.congr torusIso (pinning.rootDatum.root i) =
    characterLattice.baseChange (baseMap k K) p.torus (p.rootDatum.root (indexEquiv i))
  coroot_eq : ∀ i, cocharacterLattice.congr torusIso (pinning.rootDatum.coroot i) =
    cocharacterLattice.baseChange (baseMap k K) p.torus (p.rootDatum.coroot (indexEquiv i))
  rootVector_eq : ∀ a : pinning.base.support,
    pinning.pinning.rootVector a =
      p.lieBaseChange K (p.pinning.rootVector ⟨indexEquiv a, (simple_iff a).1 a.2⟩)

namespace BaseChange

variable {K p} (q : p.BaseChange K)

/-- The correspondence of simple roots. -/
def simpleEquiv : q.pinning.base.support ≃ p.base.support :=
  q.indexEquiv.subtypeEquiv q.simple_iff

@[simp] theorem coe_simpleEquiv (a : q.pinning.base.support) :
    (q.simpleEquiv a : p.rootIndex) = q.indexEquiv a :=
  rfl

/-- The scalar extension `T(k) → T'(K)` of torus points into the torus of the base-changed
pinning. -/
def torusPointMap : rationalPoints p.torus.toGrp →* rationalPoints q.pinning.torus.toGrp :=
  (rationalPoints.map (CommGroupScheme.groupHom q.torusIso.inv)).comp
    (rationalExtend k K p.torus.toGrp)

omit [IsAffineHom G.X.hom] in
private theorem map_points_comp {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of K))}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Category.assoc, Grp.comp_hom_hom]

/-- Scalar extension of rational points commutes with the inclusions of the pinned tori. -/
theorem rationalExtend_inclusion (x : rationalPoints p.torus.toGrp) :
    rationalExtend k K G (rationalPoints.map p.inclusion x) =
      rationalPoints.map q.pinning.inclusion (q.torusPointMap x) := by
  have h : CommGroupScheme.groupHom q.torusIso.inv ≫ q.pinning.inclusion =
      p.baseChangeInclusion K := by
    rw [← q.inclusion_eq, ← Category.assoc]
    change CommGroupScheme.groupHom (q.torusIso.inv ≫ q.torusIso.hom) ≫ _ = _
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  rw [rationalExtend_map, torusPointMap, MonoidHom.comp_apply, map_points_comp, h]
  rfl

end BaseChange

end SplitPinning

/-- **Existence of base changes of split pinnings.** Every split pinning of a connected
reductive group over a field `k` has a base change along every field extension `K / k`. -/
def SplitPinning.BaseChangeExistsStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (p : SplitPinning G),
    Nonempty (p.BaseChange K)

end Langlands.GroupScheme
