import Langlands.AlgebraicGeometry.EtaleFamilyComponentMap
import Langlands.AlgebraicGeometry.EtaleRelationQuotientProof

/-!
# The map between component sheaves for nested relations

The projection identity determines the geometric action for every pair
of identifications respecting the labels. This allows comparison of maps
whose realizations may use different identifications.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u v w

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient EtaleFamilyComponents

namespace EtaleFamilyComponents

variable {X : Scheme.{u}} {M : Type u} [AddCommGroup M] {N N' : X → AddSubgroup M}
  {A : Geometric X → AddCommGrpCat.{v}} {B : Geometric X → AddCommGrpCat.{w}}
  {R : ∀ U, Set (Values A U)} {S : ∀ U, Set (Values B U)}
  {q : ∀ p, M →+ A p} {q' : ∀ p, M →+ B p} {i : ∀ p, A p →+ B p}

/-- A map commuting with projections takes each labelled germ to the same label. -/
private lemma map_germ {f : sheaf N ⟶ sheaf N'} (hf : projection N ≫ f = projection N')
    (p : Geometric X) (U : X.Etale) (t : (Scheme.pointSmallEtale p.s).fiber.obj U) (m : M) :
    (Scheme.pointSmallEtale p.s).sheafFiber.map f (germ (projection N) p.s U t m) =
      germ (projection N') p.s U t m := by
  rw [← hf]
  exact (Scheme.pointSmallEtale p.s).toPresheafFiber_naturality_apply f.hom U t
    ((projection N).hom.app (op U) ((toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M))).app (op U) m))

/-- Compute both actions using any identifications compatible with the labels. -/
private lemma actions (hN : Presents N (projection N))
    (hi : ∀ p m, i p (q p m) = q' p m)
    {f : sheaf N ⟶ sheaf N'} (hf : projection N ≫ f = projection N')
    {e e'} (he : Identifies R q N e) (he' : Identifies S q' N' e') :
    (∀ (p : Geometric X)
      (a : ↑((Scheme.pointSmallEtale p.s).sheafFiber.obj (sheaf N) : AddCommGrpCat.{u})),
      e' p ((Scheme.pointSmallEtale p.s).sheafFiber.map f a) = i p (e p a)) ∧
    ∀ (U : X.Etale) (a : (sheaf N).obj.obj (op U)) (p : Geometric X)
      (t : (Scheme.pointSmallEtale p.s).fiber.obj U),
      values e' U (f.hom.app (op U) a) p t = i p (values e U a p t) := by
  suffices stalk : ∀ (p : Geometric X)
      (a : ↑((Scheme.pointSmallEtale p.s).sheafFiber.obj (sheaf N) : AddCommGrpCat.{u})),
      e' p ((Scheme.pointSmallEtale p.s).sheafFiber.map f a) = i p (e p a) by
    refine ⟨stalk, ?_⟩
    intro U a p t
    exact (congrArg (e' p)
      ((Scheme.pointSmallEtale p.s).toPresheafFiber_naturality_apply f.hom U t a).symm).trans
        (stalk p _)
  intro p a
  let T : (Scheme.pointSmallEtale p.s).fiber.Elements := IsCofiltered.nonempty.some
  obtain ⟨m, rfl⟩ := (hN p.K p.s T.obj T.val).1 a
  rw [map_germ hf, he'.1, he.1, hi]

end EtaleFamilyComponents

/-- The quotient epimorphism is exactly the unique realization of the maps on components. -/
theorem etaleFamilyComponentMap : EtaleFamilyComponentMapStatement.{u,v,w} := by
  intro X A B R S M _ q q' N N' hN hN' hle hR hS i hi
  obtain ⟨_, hp, _, enlarge⟩ := etaleRelationQuotient X M N hN
  obtain ⟨f, hf, huniq⟩ := enlarge N' hN' hle
  have realizes : RealizesMap R S q q' i f := by
    obtain ⟨e, he⟩ := hR
    obtain ⟨e', he'⟩ := hS
    exact ⟨e, e', he, he', actions hp hi hf.2 he he'⟩
  have unique (g : sheaf N ⟶ sheaf N') (hg : RealizesMap R S q q' i g) : g = f := by
    obtain ⟨e, e', he, he', _, hgsec⟩ := hg
    have hfsec := (actions hp hi hf.2 he he').2
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro a
    apply (he'.2 U.unop).1
    funext p t
    exact (hgsec U.unop a p t).trans (hfsec U.unop a p t).symm
  refine ⟨⟨f, realizes, unique⟩, ?_⟩
  intro g
  constructor
  · intro hg
    rw [unique g hg]
    exact hf
  · intro hg
    rw [huniq g hg]
    exact realizes

end Langlands.AlgebraicGeometry
