import Langlands.Global.AdelicNormOneCuspidalPairing
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyStatement

/-! # Square-integrable tests of proper-parabolic Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

/-- Delorme (4.6) on the norm-one quotient. A continued Eisenstein series from a proper
parabolic, evaluated at an imaginary parameter, pairs absolutely and to zero with every
square-integrable automorphic form, on every split-central translate. -/
def ProperEisensteinNormOneOrthogonalityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F))) (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    haveI : LocallyOfFiniteType P.X.hom :=
      IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    SubgroupFunctor.range p ≠ ⊤ →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      ∀ (φ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
        ∀ (E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
          (D : Set (ComplexCharacterParameter F P)),
          range (imaginaryParameter F P) ⊆ D →
          (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
          (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
          ∀ (ψ : AdelicGroupPoints F G → ℂ),
            IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
              (K.comap (ofInfinite F G).toMonoidHom) rho ψ →
            IsLeftInvariantUnder F G (RestrictionSplitCentre.canonicalSubgroup F G) ψ →
            MemLp (normOneRationalRestriction ψ) 2 (normOneRationalQuotientHaarMeasure F G) →
            ∀ (t : RealCharacterParameter F P) (z : RestrictionSplitCentre.canonicalSubgroup F G),
              let integrand := normOneCuspidalPairingIntegrand (E (imaginaryParameter F P t)) ψ z.val
              let dG := normOneRationalQuotientHaarMeasure F G
              Integrable integrand dG ∧ ∫ x, integrand x ∂dG = 0

end Langlands.Global
