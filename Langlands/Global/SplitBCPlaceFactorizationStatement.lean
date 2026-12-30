import Langlands.Global.SplitBCPlaceMeasureExistenceStatement
import Langlands.Global.AdelicIntertwiningCocycleStatement

/-!
# Place factorization of the same-Levi intertwining operators of split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, the integral form of the factorization
`M_{P'|P}(λ) = ⊗_v M_{P'|P,v}(λ)` behind Arthur, *The endoscopic classification of
representations* (§2.3, pp. 82–86, (2.3.13)–(2.3.14)), for the same-Levi global intertwining
operators `sameLeviIntertwiningOperator` of the split groups `Sp_{2n}` and `SO_{2n+1}` over a
number field, with one finite place `u` singled out: for measures on the archimedean and on the
finite-away quotients that are Fubini compatible, with Arthur's measure at `u`, with the global
measure, the global operator is, for `Re λ` sufficiently regular, the iterated integral over the
local quotient at `u`, the archimedean quotient and the finite-away quotient.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open scoped Langlands.PadicField.CanonicalLocalField

/-- **Place factorization of the global intertwining operator (Arthur, (2.3.13)–(2.3.14), the
integral form), split `B` and `C` families.** Let `K`, `G = splitBC K b n`, `c`, `e`, `e'`, `P`,
`P'`, the parabolic root presentation `r` of `(P, M)`, `𝒦` and the automorphic function
`φ ∈ 𝒜_P` be as in the statement of Langlands' functional equation for these groups
(module `Langlands.Global.SplitBCIntertwiningInverseStatement`). Let `u` be a finite place, `F` a
`p`-adic field identified with `K_u` by `eF`, and `μF_u` the Haar measure on `F` self-dual for a
nontrivial character `ψ_u`. For all Borel measures `mu_inf`, `mu_fin` on the archimedean and the
finite-away quotients which, with Arthur's measure `splitBCArthurMeasure F b n μF_u` on the local
quotient `(N_Q ∩ N_{Q'}) \ N_{Q'}` at `u`, are Fubini compatible with the global measure
(`IsFubiniCompatible`), there is `R` such that for every `λ` with `Re λ` `R`-regular and every
`x ∈ G(𝔸_K)`,
`M_{P'|P}(λ)φ(x) = m_{P'}(x)^{-λ'} ∫_{u} ∫_{∞} ∫_{∞,u} φ_λ(n^{∞,u} n_∞ ι_u(n_u) x)`,
the three integrals taken against `splitBCArthurMeasure F b n μF_u`, `mu_inf` and `mu_fin`
(`weylQuotientIntegral`), with `λ'` the transport of `λ` to `X^*(P') ⊗ ℂ` through `M` and
`φ_λ = φ · m_P^λ`. -/
def SplitBCPlaceFactorizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (A : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (splitBC K b n).X.hom]
    (a : A.toGrp ⟶ standardLevi K b n c)
    (r : ParabolicRootPresentation (chamberParabolicHom K b n e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive (splitBC K b n) →
    IsParabolicSubgroup (chamberParabolicHom K b n e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K b n e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K b n e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (splitBC K b n)))
      (hK : IsIwasawaCompact (chamberParabolicHom K b n e) 𝒦)
      (hK' : IsIwasawaCompact (chamberParabolicHom K b n e') 𝒦) {N d : ℕ}
      (rho : MatrixRepresentation (splitBC K b n) (Fin N))
      (hsmooth : SmoothOfRelativeDimension d (splitBC K b n).X.hom)
      (hcalc : AdelicDifferentialCommutator K (splitBC K b n) hsmooth)
      (φ : AdelicGroupPoints K (splitBC K b n) → ℂ),
      IsMaximalCompactSubgroup K (splitBC K b n) 𝒦 → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn K (splitBC K b n) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K b n e) (chamberUnipotentHom K b n e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (splitBC K b n)).toMonoidHom) rho φ →
    ∀ (u : FinitePlace K) (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
      (eF : F.Carrier ≃+* placeCompletion K (.inr u)) (heF : Continuous eF)
      (heF' : Continuous eF.symm) (ψ_u : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
      (μF_u : LocalFactor.PadicAbelian.SelfDualHaar (PadicField.canonicalTopologicalData F) ψ_u)
      (mu_inf : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
      (mu_fin : @Measure (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) (borel _)),
      IsFubiniCompatible F u eF heF heF' he he'
          (splitBCArthurMeasure F b n μF_u
            (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg)
            (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg))
          mu_inf mu_fin →
      letI : MeasurableSpace (LocalQuotient F he he') := borel _
      letI : MeasurableSpace (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) := borel _
      letI : MeasurableSpace (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) := borel _
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ x : AdelicGroupPoints K (splitBC K b n),
          sameLeviIntertwiningOperator he he' hK hK' φ lam x =
            hK'.heightPower
                (-weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) x *
              weylQuotientIntegral (finitePlaceEmbedding F u eF heF heF')
                (splitBCArthurMeasure F b n μF_u
                  (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg)
                  (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg))
                (weylQuotientIntegral (archimedeanSubgroup K b n).subtype mu_inf
                  (weylQuotientIntegral (finiteAwaySubgroup K b n u).subtype mu_fin
                    (hK.parameterTwist φ lam))) x

end Langlands.Global.ClassicalMatrixModel
