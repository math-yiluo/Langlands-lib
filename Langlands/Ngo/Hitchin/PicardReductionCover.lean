import Langlands.Ngo.Hitchin.CameralPicardRank

/-! # The finite étale cover by reductions -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Every family of sections is fppf locally on the parameter a pullback of a
section over the ground field. The covering criterion uses all sieves containing
the arrows on which the family becomes constant. -/
def HasLocallyConstantSections {k : Type u} [Field k] (X : Over (Spec (.of k)))
    (K : CommGroupScheme X.left) : Prop :=
  ∀ (T : Over (Spec (.of k))) (g : family X T ⟶ K.X) (U : Sieve T),
    (∀ (S : Over (Spec (.of k))) (f : S ⟶ T) (c : family X (Over.mk (𝟙 (Spec (.of k)))) ⟶ K.X),
      (Over.pullback X.hom).map f ≫ g =
        (Over.pullback X.hom).map (Over.homMk S.hom : S ⟶ Over.mk (𝟙 _)) ≫ c → U f) →
    U ∈ Scheme.fppfTopology.over _ T

/-- Local constancy of the target sections suffices for the finite étale
comparison of the stack kernel and the kernel on fppf classes. -/
def PicardReductionCoverStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    (J K : CommGroupScheme X.left) [IsAffineHom J.X.hom] [IsAffineHom K.X.hom]
    [Smooth J.X.hom] [Smooth K.X.hom] (j : J ⟶ K), HasLocallyConstantSections X K →
    ∀ (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K),
      FiniteEtalePicardReduction j P Q

end Langlands.Ngo.Hitchin
