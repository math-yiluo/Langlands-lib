import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationStatement
import Langlands.AbelianScheme.Tate.WeilRationalPrimeAlongHom
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws
import Langlands.AlgebraicGeometry.Picard.FiniteWeilTransitionStatement

/-! # The toric part is orthogonal to the fixed part under polarization Weil pairings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard

namespace Langlands.AbelianScheme

/-- The inclusion (2.4.6) of Grothendieck's orthogonality theorem in the form of a vanishing
of Weil pairings, for the polarizations of ample line bundles. Let `W` be a strictly
Henselian discrete valuation ring with fraction field `L`, let `A` be an abelian variety over
`L` with Néron model `N` over `W`, and let `ℓ` be a prime invertible in `W`. Let `t` be a
monomorphism from a split torus to the geometric special fibre of `N`. At every geometric
point `s` of `Spec L`, write `V` for the subspace of the rational `ℓ`-adic Tate module of `A`
fixed by the finite étale fundamental group, and `sp : V ≃ V_ℓ(N₀)` for its identification
with the rational Tate module of the geometric special fibre. Let `M` be an ample line bundle
on `A` and `λ_M : A → A^∨` its Mumford homomorphism to the dual of `A` built from the
quasi-separated dual witness. Then for every vector `w` of the rational Tate module of the
torus and every `v ∈ V`, the rational `ℓ`-adic Weil pairing along `λ_M` of
`sp⁻¹ (V_ℓ(t) w)` with `v` vanishes.

The proofs of the prerequisite statements `P` and `compatibility` that the Weil pairing and
the Mumford homomorphism take as arguments are quantified over; they are propositions, so the
statement does not depend on them. -/
def StrictHenselianToricWeilOrthogonalityStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : W)) (μ : ℕ)
    (t : GroupScheme.splitTorus.commGroupScheme
        (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ)) ⟶
      N.geometricSpecialFibre),
    Mono (CommGroupScheme.hom t) →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
      (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
      (w : GroupScheme.Tate.PrimeAdic.Rational
        (GroupScheme.splitTorus.commGroupScheme
          (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin μ))).toGrp
        (Over.mk (𝟙 _)) ℓ)
      (P : PolarizedFiniteLevel.Prerequisites.{u})
      (compatibility : RelativeFiniteWeilTransitionStatement.{u})
      (M : LineBundle A.X.left), M.IsAmple →
      ∀ v ∈ Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu,
        primeRationalWeilAlongHomBilinearMap P.preservation P.composition P.unitCoherence
            P.associativity P.comparison P.symmetry P.stability
            (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).hasDual
            (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).geometry
            (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).inverseBundle
            (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A).evaluation
            compatibility (Over.mk s) ℓ
            (PolarizedFiniteLevel.lineBundleMumford P A
              (PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A) M)
            ((((N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)).symm
                (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
                  (CommGroupScheme.groupHom t) w) : Tate.PrimeAdic.Rational A (Over.mk s) ℓ))
            v = 0

end Langlands.AbelianScheme
