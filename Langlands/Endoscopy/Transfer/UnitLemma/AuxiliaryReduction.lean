import Langlands.Endoscopy.Transfer.UnitLemma.Datum

/-! # Eliminating the auxiliary character from the two sides of a unit row -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances
universe u

/-- The unit integral on the projected group with the neutral quotient
and its measure already specified by the auxiliary point. -/
def projectedUnit {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : Stable E)
    (K : Set (rationalPoints H)) (q : Regular φ) : ℂ :=
  orbital (rationalTwist θ) (E.project q.val) (S.projection q).le (S.measures q)
    1 (K.indicator (fun _ => (1 : ℂ)))

/-- With a character through a commutative quotient extending the auxiliary
character, the inverse scalar occurs on both sides and cancels. The resulting
raw transfer coefficient is uniquely determined on the projected strong locus. -/
def AuxiliaryReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
    {D : Source α} {S : Stable E} (B : Factors N D S) (U : SourceLevel D)
    {V : AuxiliaryLevel S} (A : Actions V) (M : TargetHyperspecial V)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
    (c : J ⟶ T.toGrp) (χ : rationalPoints T.toGrp →* ℂˣ),
    let Λ := χ.comp (rationalPoints.map c)
    let K : Set (rationalPoints H) := M.endoscopic.integralPoints
    E.project '' (V.L : Set (rationalPoints J)) = K →
    (∀ z, Λ (E.includeCenter z) = S.χ z) → (∀ x ∈ V.L, Λ x = 1) →
    (∀ x y, geometricConjugate φ x y → Λ x = Λ y) ∧
    (∀ x, A.unit.val x = ((Λ x)⁻¹ : ℂˣ).val * K.indicator (fun _ => (1 : ℂ)) (E.project x)) ∧
    (∀ (q : Regular φ) (R : StableRepresentatives φ q),
      stableOrbitalIntegral S q R A.unit =
        ((Λ q.val)⁻¹ : ℂˣ).val * ∑ r ∈ R.reps, projectedUnit S K r) ∧
    ∃! Δ : {b : rationalPoints H // N.Strong b} → Regular α → ℂ,
      (∀ (q : N.rows E) (p : Regular α),
        rawFactor B q.val p = ((Λ q.val.val)⁻¹ : ℂˣ).val *
          Δ ⟨E.project q.val.val, q.property⟩ p) ∧
      (UnitMatches B U A ↔ N.CompatibleMeasures D S ∧ ∀ q : N.rows E,
        Nonempty (N.Representatives E q.val) ∧
        ∀ (R : N.Representatives E q.val) (L : StableRepresentatives φ q.val),
          (∑ r ∈ L.reps, projectedUnit S K r) =
            ∑ p ∈ R.reps, Δ ⟨E.project q.val.val, q.property⟩ p * sourceOrbital D p (U.test 1))

end Langlands.Endoscopy.Transfer.UnitLemma
