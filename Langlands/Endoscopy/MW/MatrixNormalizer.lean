import Langlands.Endoscopy.MW.MatrixTriplet

/-! # The Weyl component of an endoscopic lift normalizing the smaller torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Data Parameter SimultaneousTransfer
attribute [local instance] geometricAffine

/-- Use the conjugate of the original pinned torus embedding by `R(x)`. -/
def MatrixChart.torusAt {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) (x : DualPoints d) :
    DualTorus (pinningDatum d) →* ComplexGL C.L.n :=
  (C.R.restrict ((DualGroup d).innerIso x).hom).rationalMatrix.comp (dualSection (pinningDatum d))

/-- If the aligned torus is the ambient centralizer of `B`, any lift in
the endoscopic group normalizing `B` acts there by the pinned star followed
by a Weyl element commuting with the pinned twist. -/
def MatrixNormalizerStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
    {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)
    (x : DualPoints d) (B : Subgroup (ComplexGL C.L.n)),
    (C.torusAt x).range = C.L.dual ⊓ Subgroup.centralizer (B : Set _) →
    (∀ t, D.s * C.torusAt x t * D.s⁻¹ =
      C.torusAt x (dualAction (pinningDatum d) ((pinnedTwist d θ)⁻¹).val t)) →
    ∀ (w : W) (g : ComplexGL C.L.n), (g, w) ∈ D.group → g ∈ Subgroup.normalizer (B : Set _) →
    ∃ v : (pinningDatum d).datum.weylGroup, Commute (pinnedTwist d θ).val v.val ∧
      ∀ t, g * C.torusAt x t * g⁻¹ = C.torusAt x
        (dualAction (pinningDatum d) (v.val * (pinningStar d (ρ w)).val) t)

end Langlands.Endoscopy.MW
