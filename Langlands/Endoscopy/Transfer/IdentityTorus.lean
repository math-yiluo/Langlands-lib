import Langlands.Endoscopy.Transfer.Matching
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.IdentityTorus
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

section Local
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]

local notation "ι" => Iso.refl T.toGrp

/-- Identity norm and auxiliary projection, trivial characters, all points regular,
and compatible measures with mass one on the orbit quotients. -/
structure IdentityData (N : NormData ι ι) (D : Source ι) {E : Auxiliary ι ι} (S : Stable E) : Prop where
  projection : ∀ p, E.project p = p
  sourceChar : D.ω = 1
  targetChar : S.χ = 1
  regular : ∀ p, Nonempty (RegularModel ι p)
  strong : ∀ p, N.Strong p
  related : ∀ p q, N.Related p q ↔ p = q
  compatible : N.CompatibleMeasures D S
  sourceMass : ∀ p, IsProbabilityMeasure (D.full p).ν
  targetMass : ∀ p, IsProbabilityMeasure (S.measures p).ν

end Local

/-- Evaluation of torus orbital integrals and identity transfer in the rational chart. -/
def IdentityTorusStatement : Prop :=
  (∀ {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (dg : Measure A) [dg.IsHaarMeasure] (p : A),
    let Z := (TwistedSpace.ofAut (MulEquiv.refl A)).centralizer p
    Z = ⊤ ∧ Subsingleton (LeftQuotient Z) ∧
    ∀ (m : OrbitMeasure dg Z) [IsProbabilityMeasure m.ν] (f : A → ℂ),
      orbitalIntegral p m f = f p ∧
      ∀ ω : A →* ℂˣ, ω ≠ 1 → twistedOrbitalIntegral (MulEquiv.refl _) p m ω f = 0) ∧
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom T.toGrp.X.hom] [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
    (N : NormData (Iso.refl T.toGrp) (Iso.refl T.toGrp)) (D : Source (Iso.refl T.toGrp))
    (E : Auxiliary (Iso.refl T.toGrp) (Iso.refl T.toGrp)) (S : Stable E), IdentityData N D S →
    (∀ p q : rationalPoints T.toGrp, geometricConjugate (Iso.refl T.toGrp) p q ↔ p = q) ∧
    (∀ p : Regular (Iso.refl T.toGrp),
      (∀ f : SchwartzBruhat (rationalPoints T.toGrp), sourceOrbital D p f = f p.val) ∧
      (∀ (R : N.Representatives E p), R.reps = {p}) ∧
      ∀ (U : StableRepresentatives (Iso.refl T.toGrp) p), U.reps = {p} ∧
        ∀ g : E.testSpace S.χ, stableOrbitalIntegral S p U g = g.val p.val) ∧
    ∀ Δ : Regular (Iso.refl T.toGrp) → Regular (Iso.refl T.toGrp) → ℂ, (∀ p, Δ p p = 1) →
      ∀ f : SchwartzBruhat (rationalPoints T.toGrp),
        (∀ g : E.testSpace S.χ, MatchesWith N D S Δ f g ↔ g.val = f.val) ∧
        ∃! g : E.testSpace S.χ, MatchesWith N D S Δ f g

end Langlands.Endoscopy.Transfer.IdentityTorus
