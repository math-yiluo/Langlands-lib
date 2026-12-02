import Langlands.GroupScheme.AffineNormalSubgroupQuotientProof
import Langlands.GroupScheme.Commutative.MultiplicativePartQuotient
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.SchematicImageBaseChange
import Langlands.GroupScheme.Torus.RelativeQuotient

/-! # Affine commutative cokernels under field extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

namespace Langlands.GroupScheme

open GaloisPointComparison

section Original

variable {k : Type u} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]

/-- The schematic image of a homomorphism into a commutative affine group of
finite type has an affine fppf quotient. -/
private theorem exists_affineCokernelQuotient [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X]
    (f : H ⟶ G) :
    ∃ (Q : GroupScheme (Spec (CommRingCat.of k))) (q : G ⟶ Q),
      LocallyOfFiniteType Q.X.hom ∧ IsAffineHom Q.X.hom ∧
        RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SchematicImage.inclusion f)) q :=
  affineNormalSubgroupQuotient k G (SchematicImage.image f) (SchematicImage.inclusion f)
    (inferInstanceAs (IsClosedImmersion (SchematicImage.inclusion f).hom.hom.left))
    (MultiplicativePart.isNormal_of_isCommMonObj _)

/-- The affine cokernel of a homomorphism `f : H ⟶ G` into a commutative affine
group of finite type over a field: a chosen affine fppf quotient of `G` by the
schematic image of `f`. -/
def affineCokernel [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X] (f : H ⟶ G) :
    GroupScheme (Spec (CommRingCat.of k)) :=
  (exists_affineCokernelQuotient f).choose

/-- The quotient map from the target onto the affine cokernel. -/
def affineCokernelMap [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X] (f : H ⟶ G) :
    G ⟶ affineCokernel f :=
  (exists_affineCokernelQuotient f).choose_spec.choose

variable [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X] (f : H ⟶ G)

instance : IsAffineHom (affineCokernel f).X.hom :=
  (exists_affineCokernelQuotient f).choose_spec.choose_spec.2.1

instance : LocallyOfFiniteType (affineCokernel f).X.hom :=
  (exists_affineCokernelQuotient f).choose_spec.choose_spec.1

/-- The cokernel map is the fppf quotient of `G` by the schematic image of `f`:
it is flat, surjective and locally of finite presentation, and its kernel is
the image on all tests. -/
theorem isFppfQuotient_affineCokernelMap :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (SchematicImage.inclusion f))
      (affineCokernelMap f) :=
  (exists_affineCokernelQuotient f).choose_spec.choose_spec.2.2

instance : Flat (affineCokernelMap f).hom.hom.left :=
  (isFppfQuotient_affineCokernelMap f).1

instance : Surjective (affineCokernelMap f).hom.hom.left :=
  (isFppfQuotient_affineCokernelMap f).2.1

instance : LocallyOfFinitePresentation (affineCokernelMap f).hom.hom.left :=
  (isFppfQuotient_affineCokernelMap f).2.2.1

/-- The affine cokernel of a commutative group is commutative. -/
instance isCommMonObj_affineCokernel : IsCommMonObj (affineCokernel f).X :=
  isCommMonObj_target_of_fppfHom (affineCokernelMap f)

/-- The affine cokernel of a smooth group is smooth. -/
instance smooth_affineCokernel [Smooth G.X.hom] : Smooth (affineCokernel f).X.hom :=
  (isFppfQuotient_affineCokernelMap f).smooth_target

/-- The affine cokernel of a connected group is connected. -/
instance connectedSpace_affineCokernel [ConnectedSpace G.X.left] :
    ConnectedSpace (affineCokernel f).X.left :=
  (affineCokernelMap f).hom.hom.left.surjective.connectedSpace
    (affineCokernelMap f).hom.hom.left.continuous

end Original

section Extension

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
    {H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    {Q : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom Q.X.hom]

local notation "b" => baseMap k L

local instance {D : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom D.X.hom] :
    IsAffineHom (baseChanged k L D).X.hom := by
  change IsAffineHom (pullback.snd D.X.hom b)
  infer_instance

/-- After field extension, the base change of the cokernel map is the fppf
quotient by the schematic image of the base-changed homomorphism. -/
theorem isFppfQuotient_baseChange_affineCokernelMap [LocallyOfFiniteType G.X.hom]
    [IsCommMonObj G.X] (f : H ⟶ G) :
    RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (SchematicImage.inclusion ((GroupScheme.baseChange b).map f)))
      ((GroupScheme.baseChange b).map (affineCokernelMap f)) := by
  let : Flat b := (fieldExtension_fpqc k L).2.1
  have h := (isFppfQuotient_affineCokernelMap f).baseChange b
  change RelativeRoot.IsFppfQuotient
    ((SubgroupFunctor.range (SchematicImage.inclusion f)).baseChange b)
    ((GroupScheme.baseChange b).map (affineCokernelMap f)) at h
  rwa [SchematicImage.baseChange_range_inclusion f b] at h

/-- An affine fppf quotient `q` of the base change of `G` by the schematic image
of the base-changed homomorphism is identified with the base change of the
affine cokernel over the original field. -/
def affineCokernelBaseChangeIso [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X]
    (f : H ⟶ G) (q : baseChanged k L G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (SchematicImage.inclusion ((GroupScheme.baseChange b).map f))) q) :
    Q ≅ baseChanged k L (affineCokernel f) :=
  FppfQuotientComparison.iso hq (isFppfQuotient_baseChange_affineCokernelMap f)

/-- The comparison isomorphism carries the given quotient map to the base change
of the cokernel map. -/
@[reassoc]
theorem affineCokernelBaseChangeIso_fac [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X]
    (f : H ⟶ G) (q : baseChanged k L G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (SchematicImage.inclusion ((GroupScheme.baseChange b).map f))) q) :
    q ≫ (affineCokernelBaseChangeIso f q hq).hom =
      (GroupScheme.baseChange b).map (affineCokernelMap f) :=
  FppfQuotientComparison.iso_fac hq (isFppfQuotient_baseChange_affineCokernelMap f)

/-- The factorization equation determines the comparison isomorphism. -/
theorem affineCokernelBaseChangeIso_unique [LocallyOfFiniteType G.X.hom] [IsCommMonObj G.X]
    (f : H ⟶ G) (q : baseChanged k L G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (SchematicImage.inclusion ((GroupScheme.baseChange b).map f))) q)
    (e : Q ≅ baseChanged k L (affineCokernel f))
    (he : q ≫ e.hom = (GroupScheme.baseChange b).map (affineCokernelMap f)) :
    e = affineCokernelBaseChangeIso f q hq :=
  FppfQuotientComparison.iso_unique hq (isFppfQuotient_baseChange_affineCokernelMap f) e he

/-- A quotient by the schematic image of a base-changed homomorphism
has a form over the original field, with its actual quotient map.
Smoothness, commutativity and connectedness here come from the original target. -/
theorem exists_affineCokernelForm [Smooth G.X.hom] [IsCommMonObj G.X]
    [ConnectedSpace G.X.left]
    (f : H ⟶ G) (q : baseChanged k L G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient
      (SubgroupFunctor.range (SchematicImage.inclusion ((GroupScheme.baseChange b).map f))) q) :
    ∃ (Q₀ : GroupScheme (Spec (CommRingCat.of k))) (q₀ : G ⟶ Q₀),
      IsAffineHom Q₀.X.hom ∧ Smooth Q₀.X.hom ∧ IsCommMonObj Q₀.X ∧
        ConnectedSpace Q₀.X.left ∧
          ∃ e : Q ≅ baseChanged k L Q₀, q ≫ e.hom = (GroupScheme.baseChange b).map q₀ :=
  ⟨affineCokernel f, affineCokernelMap f, inferInstance, inferInstance, inferInstance,
    inferInstance, affineCokernelBaseChangeIso f q hq, affineCokernelBaseChangeIso_fac f q hq⟩

end Extension

end Langlands.GroupScheme
