import Langlands.AbelianScheme.GroupScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Morphisms over an algebraically closed field are determined by rational points

Over an algebraically closed field `K`, a morphism of `K`-schemes out of a reduced scheme locally
of finite type into a separated scheme locally of finite type is determined by its values on the
`K`-points (sections over the base) of the source. The same holds for homomorphisms of group
schemes over `K`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Two morphisms of `K`-schemes from a reduced scheme locally of finite type to a separated
scheme locally of finite type are equal if they agree on every `K`-point of the source. -/
theorem over_hom_ext_of_basePoints {X Y : Over (Spec (CommRingCat.of K))}
    [IsReduced X.left] [LocallyOfFiniteType X.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] {f g : X ⟶ Y}
    (h : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X, p ≫ f = p ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  have hw : f.left ≫ Y.hom = g.left ≫ Y.hom := by rw [Over.w f, Over.w g]
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
  refine ext_of_apply_eq Y.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
    (fun x _ hx => ?_) hw
  let p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x hx) (by simp)
  obtain ⟨a⟩ : Nonempty (Spec (CommRingCat.of K)) := ⟨IsLocalRing.closedPoint K⟩
  have hp : (pointOfClosedPoint X.hom x hx ≫ f.left) a =
      (pointOfClosedPoint X.hom x hx ≫ g.left) a :=
    congrArg (fun q => q.left a) (h p)
  rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, pointOfClosedPoint_apply] at hp

/-- Two homomorphisms of group schemes over `K` from a reduced group scheme locally of finite
type to a separated group scheme locally of finite type are equal if they agree on every
`K`-point of the source. -/
theorem hom_ext_of_basePoints {H G : GroupScheme (Spec (CommRingCat.of K))}
    [IsReduced H.X.left] [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom]
    [LocallyOfFiniteType G.X.hom] {f g : H ⟶ G}
    (h : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X,
      p ≫ f.hom.hom = p ≫ g.hom.hom) : f = g :=
  Grp.hom_ext f g (over_hom_ext_of_basePoints h)

end Langlands.GroupScheme
