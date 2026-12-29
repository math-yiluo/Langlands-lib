import Langlands.Global.SplitBCPlaceIntertwining
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter

/-!
# Compatible place measures for the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, that the measure of the same-Levi global intertwining operator
`sameLeviIntertwiningOperator` of the split groups `Sp_{2n}` and `SO_{2n+1}` over a number field
is, for one finite place `u` singled out, the product of Arthur's local measure at `u`
(J. Arthur, *The endoscopic classification of representations*, §2.3, p. 82), a measure on the
archimedean quotient, and a measure on the finite-away quotient pinned by the volumes of the
integral points: the compatibility of local and global measures of Arthur, p. 85.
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

/-- **Existence of compatible place measures (Arthur, §2.3, p. 82), split `B` and `C`
families.** Let `K` be a number field, `G = splitBC K b n`, `c` cuts and `e, e'` chamber weights
of `c` (parabolics `P = P_e`, `P' = P_{e'}` with the common standard Levi), `u` a finite place of
`K`, `F` a `p`-adic field identified with `K_u` by the bicontinuous isomorphism `eF`, and `μF_u` the
Haar measure on `F` self-dual for a nontrivial character `ψ_u`. Let `ψ v` be the local components
`CuspidalWhittaker.localCharacter K v` of the standard character of `𝔸_K / K` at the finite places
`v`, with self-dual Haar measures `μF v`. Then there are Borel measures `mu_inf` on
`(N_P ∩ N_{P'})(𝔸_∞) \ N_{P'}(𝔸_∞)` and `mu_fin` on
`(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` such that `mu_fin` is pinned by the volumes
`∏_{v ≠ u} vol((N_P ∩ N_{P'})(𝒪_v) \ N_{P'}(𝒪_v))` (`IsPinnedAwayMeasure`) and Arthur's measure
`splitBCArthurMeasure F b n μF_u` at `u`, `mu_inf` and `mu_fin` are Fubini compatible with the
global measure of `sameLeviIntertwiningOperator` (`IsFubiniCompatible`). -/
def SplitBCPlaceMeasureExistenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (u : FinitePlace K) (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    (eF : F.Carrier ≃+* placeCompletion K (.inr u)) (heF : Continuous eF)
    (heF' : Continuous eF.symm) (ψ_u : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
    (μF_u : LocalFactor.PadicAbelian.SelfDualHaar (PadicField.canonicalTopologicalData F) ψ_u)
    (ψ : ∀ v : FinitePlace K,
      @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
        (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology)
    (μF : ∀ v : FinitePlace K, LocalFactor.PadicAbelian.SelfDualHaar
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) (ψ v)),
    (∀ (v : FinitePlace K) (t : FiniteCompletion K v),
      @HarmonicAnalysis.UnitaryAdditiveCharacter.toAddChar _ _
          (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology (ψ v) t =
        _root_.Langlands.Automorphic.CuspidalWhittaker.localCharacter K v t) →
    ∃ (mu_inf : @Measure (AwayQuotient K b n e e' (archimedeanSubgroup K b n)) (borel _))
      (mu_fin : @Measure (AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)) (borel _)),
      IsPinnedAwayMeasure u μF he he' mu_fin ∧
        IsFubiniCompatible F u eF heF heF' he he'
          (splitBCArthurMeasure F b n μF_u
            (SplitBC.chamberParabolic F c (fun x => -e x) he.isChamberLabel_neg)
            (SplitBC.chamberParabolic F c (fun x => -e' x) he'.isChamberLabel_neg))
          mu_inf mu_fin

end Langlands.Global.ClassicalMatrixModel
