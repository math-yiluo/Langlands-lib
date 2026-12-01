import Langlands.AbelianScheme.ArtinianDeRhamRationalPullback
import Langlands.AbelianScheme.ArtinianDeRhamQuotient
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationIsoTransport
import Langlands.AbelianScheme.PolarizedFiniteLevel.Pullback
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeMapAdditivityProof

/-! # Filtered degree-one de Rham comparison for a reduced polarization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (P : Prerequisites.{u})

/-- The rational dual endomorphism map for the chosen actual dual presentation. -/
abbrev DualWitness.dualEndomorphismHom0 {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S} (W : DualWitness A) :
    Hom0 A A →ₗ[ℚ] Hom0 (W.dual P) (W.dual P) :=
  dualHom0 P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability W.hasDual W.hasDual
    (relativeDualSchemeMapAdditivity P.preservation P.stability S A A W.hasDual W.hasDual)
    W.inverseBundle W.evaluation W.inverseBundle W.evaluation W.geometry W.geometry

/-- The pairing induced by an actual reduced polarization has compatible
specialization, the Rosati adjunction property, and the isotropic lifting criterion. -/
def ArtinianPolarizationCohomologyStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥) (_ : IsLocalRing.maximalIdeal R * I = ⊥)
    (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (W : DualWitness (quotientBaseChange I A)) (lam₀ : quotientBaseChange I A ⟶ W.dual P),
    W.IsPolarization P lam₀ →
    let T := R ⧸ I
    let A₀ := quotientBaseChange I A
    let D₀ := W.dual P
    let q := quotientBaseMap I
    let f₀ := scalarStructure A.X.hom T
    let U₀ := scalarAffineCover A.X.hom T U
    let H := H1 A.X.hom U
    let H₀ := H1 f₀ U₀
    let red := scalarPullbackH1 A.X.hom T U
    ∃ (B : H ≃ₗ[R] Module.Dual R H) (B₀ : H₀ ≃ₗ[T] Module.Dual T H₀),
      (∀ x y, B x y = -B y x) ∧ (∀ x y, B₀ x y = -B₀ y x) ∧
      (∀ x y, B₀ (red x) (red y) = Ideal.Quotient.mk I (B x y)) ∧
      (∀ y, y ∈ hodgeF1 f₀ U₀ ↔ ∀ x ∈ hodgeF1 f₀ U₀, B₀ x y = 0) ∧
      (∀ (g h : Hom0 A₀ A₀),
        comp0 A₀ A₀ D₀ g (homToHom0 lam₀) = comp0 A₀ D₀ D₀ (homToHom0 lam₀) (W.dualEndomorphismHom0 P h) →
        ∀ x y, B (deRhamRationalPullback (A := A) (B := A) hI U U g x) y =
          B x (deRhamRationalPullback (A := A) (B := A) hI U U h y)) ∧
      ∀ (A' : AbelianScheme (Spec (CommRingCat.of R))) (e : quotientBaseChange I A' ≅ A₀)
        (V : Scheme.AffineOpenCover.{u} A'.X.left) [Finite V.I₀],
        let F := (hodgeF1 A'.X.hom V).comap (deRhamPullbackH1 (A := A') (B := A) hI V U e.hom)
        (∀ y, y ∈ F ↔ ∀ x ∈ F, B x y = 0) →
        ∃ (W' : DualWitness A') (lam' : A' ⟶ W'.dual P),
          W'.pullbackMap P q (W'.pullback P q) lam' =
            DualWitness.transportMap P e (W'.pullback P q) W lam₀

end Langlands.AbelianScheme.PolarizedFiniteLevel
