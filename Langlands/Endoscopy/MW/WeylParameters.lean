import Langlands.Endoscopy.MW.LeviWeyl
import Langlands.Endoscopy.MW.SplitCenter

/-! # Transport on the split centers and parameters of Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise

universe u

namespace Langlands.Endoscopy.MW

namespace LeviSpace

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- The split center for the restricted twist of the ordinary Levi. -/
abbrev Center (A : LeviSpace θ) := SplitCenter A.origin.actM

/-- The embedding of the split center into the ambient group. -/
abbrev inclusion (A : LeviSpace θ) (C : A.Center) : C.torus.toGrp ⟶ G := C.i ≫ A.m

/-- Transport along a rational Weyl coset. The isomorphism must realize
conjugation by every representative, and its scalar extension is prescribed. -/
structure ParameterMap {A B : LeviSpace θ} (C : A.Center) (D : B.Center)
    (s : Set (rationalPoints G)) where
  torusIso : C.torus ≅ D.torus
  linear : C.parameters ≃ₗ[ℝ] D.parameters
  conjugates : ∀ g ∈ s, CommGroupScheme.groupHom torusIso.hom ≫ B.inclusion D =
    A.inclusion C ≫ (G.innerIso g).hom
  induced : linear.toLinearMap = RealTorusSpace.cocharacterMapReal torusIso.hom

end LeviSpace

open LeviSpace

/-- The rational Weyl sets act on split centers and on their real parameter
spaces. All presentations of both the Levis and their centers are allowed. -/
def WeylParametersStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A : LeviSpace θ),
    Nonempty A.Center ∧
    (∀ (B : LeviSpace θ) (C : A.Center) (D : B.Center) (s : Set (rationalPoints G)),
      s ∈ A.weyl B → Nonempty (ParameterMap C D s) ∧ Subsingleton (ParameterMap C D s)) ∧
    (∀ (C : A.Center) (p : ParameterMap C C ↑A.points),
      p.torusIso = Iso.refl _ ∧ p.linear = LinearEquiv.refl ℝ _) ∧
    ∀ (B H : LeviSpace θ) (C : A.Center) (D : B.Center) (E : H.Center)
      (s t : Set (rationalPoints G)), s ∈ A.weyl B → t ∈ B.weyl H →
      t * s ∈ A.weyl H ∧
      ∀ (p : ParameterMap C D s) (q : ParameterMap D E t) (r : ParameterMap C E (t * s)),
        r.torusIso = p.torusIso ≪≫ q.torusIso ∧ r.linear = p.linear.trans q.linear

end Langlands.Endoscopy.MW
