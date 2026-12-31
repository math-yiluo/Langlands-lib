import Langlands.Endoscopy.TwistedTransferFactor.OrbitChange
import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms
import Langlands.Endoscopy.TwistedTransferFactor.Covariance

/-! # Stable and rational laws of the corrected absolute factors

The geometric data quantified over in `FactorLawsStatement` carry the
torus correspondence. `AlongOrbits` relates the terms and source data for
the same datum. The rational law also requires the stated normalization tests.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {F : Type u} [Field F]

/-- Identification of the data of a single root orbit across a change of diagrams. -/
def SameOrbitTerm (x y : RootTerm F) : Prop :=
  ∃ e : x.K ≃ₐ[F] y.K, x.typeTwo = y.typeTwo ∧ x.dualNorm = y.dualNorm ∧
    e x.norm = y.norm ∧ e x.a = y.a ∧
    ∀ t, x.χ t = y.χ (Units.map e.toAlgHom.toMonoidHom t)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  {N : NormData α θ} {E : Auxiliary θ φ} {M : GeometricDatum N E}

namespace GeometricDatum.Terms

/-- Common splitting data, transport of the restricted-root orbits and comparison
of relative cycles with the diagonal at the starting pair. -/
def AlongOrbits (X : M.Terms) (A : ∀ y : N.Pairs E, M.SourceData y.val.2) : Prop :=
  ∀ (y x : N.Pairs E) (c : rationalPoints E.C.toGrp),
    geometricConjugate φ (E.includeCenter c * y.val.1.val) x.val.1.val →
    geometricConjugate α y.val.2 x.val.2 →
      X.splitting x = X.splitting y ∧
      (∃ e : (X.relativeTerms.data.roots x).Orbit ≃ (X.relativeTerms.data.roots y).Orbit,
        ∀ i, SameOrbitTerm ((X.relativeTerms.data.roots x).term i)
          ((X.relativeTerms.data.roots y).term (e i))) ∧
      ∃ z, (A y).B.IsInv x.val.2 z ∧ Nonempty ((A y).OrbitChange (X.cycles y y) (X.cycles x y) c z)

end GeometricDatum.Terms

/-- Variations on matches and on all regular pairs in the two corrected conventions. -/
def FactorLawsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
    (M : GeometricDatum N E) (X : M.Terms) (A : ∀ y : N.Pairs E, M.SourceData y.val.2),
    X.AlongOrbits A → ∀ n : Convention,
    let R := X.relativeTerms
    (R.data.Transitive → ∀ (y x : N.Pairs E) c,
      geometricConjugate φ (E.includeCenter c * y.val.1.val) x.val.1.val →
      ∀ z, (A y).B.IsInv x.val.2 z → R.relative n x y =
        (M.lambda n c)⁻¹ * n.thirdMultiplier ((A y).value z)) ∧
    (∀ Δ, IsRaw N E M.reductive M.finiteOrder R n Δ →
      (∀ (y : N.Pairs E) (ε : Regular φ) (q : Regular α) c,
        geometricConjugate φ (E.includeCenter c * y.val.1.val) ε.val →
        ∀ z, (A y).B.IsInv q.val z → Δ ε q =
          ((M.lambda n c)⁻¹ * n.thirdMultiplier ((A y).value z) : ℂˣ).val *
            Δ y.val.1 (sourcePoint N E y)) ∧
      (∀ (y : N.Pairs E) (q : Regular α) z, (A y).B.IsInv q.val z →
        Δ y.val.1 q = (n.thirdMultiplier ((A y).value z) : ℂ) * Δ y.val.1 (sourcePoint N E y))) ∧
    ((∀ y, (A y).Normalized) →
      (∀ Δ, IsRaw N E M.reductive M.finiteOrder R n Δ → RawLaw E (M.multiplier n) Δ) ∧
      (∀ [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left] (D : Source α) (S : Stable E),
        D.ω = M.omega n → S.χ = M.lambda n →
        ∀ b, IsAbsolute R n b → Transfer.FactorLaw N D S b) ∧
      ∀ (y : N.Pairs E) h, (rationalTwist α).conj h y.val.2 = y.val.2 → M.omega n h = 1)

end Langlands.Endoscopy.TwistedTransferFactor
