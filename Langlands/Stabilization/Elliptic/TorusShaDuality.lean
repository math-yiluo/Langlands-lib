import Langlands.Stabilization.Coefficient.Centre
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.Cohomology.Profinite.Cup.Corestriction
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Functorial duality of degree-one localization kernels for tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open Coefficient ProfiniteCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F

/-- Geometric cocharacters in the source of a torus morphism. -/
abbrev TorusLattice := cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)

/-- Naturality of the finite duality of Kottwitz (1984), (3.4.5.1), for one
morphism of tori. The target cocharacters can be expressed in any equivariant coordinates. -/
def TorusShaDualityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (T D : CommGroupScheme (Spec (CommRingCat.of F))) (p : T ⟶ D),
    IsTorus T.toGrp → IsTorus D.toGrp →
    ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
      (e : M ≃ₗ[ℤ] TorusLattice F D),
      (∀ σ x, e (ρ σ x) = cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) D σ (e x)) →
      let τ := cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T
      ∀ (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
        (hτ : IsOpen (τ.ker : Set Gal(AlgebraicClosure F/F)))
        (f : centreRep ρ ⟶ centreRep τ),
        (∀ (χ : M →ₗ[ℤ] Additive ℂˣ) (x : TorusLattice F T),
          let y : TorusLattice F T →ₗ[ℤ] Additive ℂˣ := f.hom χ
          y x = χ (e.symm (x ≫ (CommGroupScheme.baseChange
            (algebraBaseMap F (AlgebraicClosure F))).map p))) →
        letI := centreRep_smooth ρ hρ
        letI := centreRep_smooth τ hτ
        Finite (kerOne ρ hρ) ∧ Finite (kerOne τ hτ) ∧
        ∃ (u : NumberFieldHasseKernel F T.toGrp ≃ AddChar (kerOne τ hτ) ℂ)
          (v : NumberFieldHasseKernel F D.toGrp ≃ AddChar (kerOne ρ hρ) ℂ),
          u NumberFieldHasseKernel.trivial = 1 ∧ v NumberFieldHasseKernel.trivial = 1 ∧
          ∀ (a : NumberFieldHasseKernel F T.toGrp) (b : kerOne ρ hρ) (c : kerOne τ hτ),
            (coeffMap f 1).hom b.val = c.val →
              v (NumberFieldHasseKernel.map (CommGroupScheme.groupHom p) a) b = u a c

end Langlands.Stabilization.Elliptic
