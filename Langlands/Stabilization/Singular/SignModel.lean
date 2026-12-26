import Langlands.Stabilization.Singular.GeometricRho
import Langlands.Stabilization.Singular.SignLocalization
import Langlands.GroupScheme.Rational.QuasiSplitInnerForm
import Langlands.GroupScheme.GaloisCocycleRefinement

/-! # Geometric data for the sign of an inner form -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The Galois action on the points used for the central boundary. -/
def signAction (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]
    (C : GroupScheme (Spec (CommRingCat.of F))) : Gal(Ω/F) →* MulAut (Lie.AffinePoints C Ω) :=
  MulDistribMulAction.toMulAut (Gal(Ω/F)) (C.affinePoints (CommAlgCat.of F Ω))

/-- The given finite discrepancy cocycle evaluated over the larger field. -/
def signDiscrepancy {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {G : GroupScheme (Spec (CommRingCat.of F))} (d : QuasiSplitInnerForm G)
    (j : d.carrier →ₐ[F] Ω) : Gal(Ω/F) → Lie.AffinePoints d.adjoint Ω :=
  GaloisCocycle.value (d.cocycle.refine
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom j).op))

/-- Choices for the sign of `G` via the adjoint group of a quasi-split inner form. -/
structure SignModel (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  d : QuasiSplitInnerForm G
  j : d.carrier →ₐ[F] Ω
  C : GroupScheme (Spec (CommRingCat.of F))
  π : C ⟶ d.adjoint
  cover : IsSimplyConnectedCover π
  c : AdjointLift (signAction F Ω C)
  projects : ∀ σ, c.u σ ≫ π.hom.hom = signDiscrepancy d j σ
  χ : Subgroup.center (Lie.AffinePoints C Ω) →* ℤˣ
  rho : GeometricRho F Ω C χ
  orbit : ∀ x, IsLocallyConstant (fun σ => signAction F Ω C σ x)
  invariant : ∀ σ (z y : Subgroup.center (Lie.AffinePoints C Ω)),
    signAction F Ω C σ z.val = y.val → χ z = χ y

/-- The data entering the continuous cohomology calculation. -/
def SignModel.presentation {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    {G : GroupScheme (Spec (CommRingCat.of F))} (m : SignModel F Ω G) : SignPresentation F Ω where
  H := Lie.AffinePoints m.C Ω
  a := signAction F Ω m.C
  orbit := m.orbit
  c := m.c
  χ := m.χ
  invariant := m.invariant

/-- The sign construction can be carried out over any algebraic closure in
characteristic zero, with a locally constant lift for any of the indicated choices. -/
def SignModelStatement : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosure F Ω]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    Nonempty (SignModel F Ω G) ∧
    (∀ m : SignModel F Ω G, ∃! ε, m.presentation.HasSign ε) ∧
    ∀ (d : QuasiSplitInnerForm G) (j : d.carrier →ₐ[F] Ω)
      (C : GroupScheme (Spec (CommRingCat.of F))) (π : C ⟶ d.adjoint),
      IsSimplyConnectedCover π → ∃ c : AdjointLift (signAction F Ω C),
        ∀ σ, c.u σ ≫ π.hom.hom = signDiscrepancy d j σ

end Langlands.Stabilization.Singular
