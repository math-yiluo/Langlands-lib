import Langlands.Endoscopy.Classification.AubertPacketRows
import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection

/-! # Centralizer measures on rational principal rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer TraceFormula
open scoped PointInstances
universe u g r

/-- The full centralizer measures are normalized on the subgroups, compatibly
with rational conjugations identifying those subgroups. -/
def FullMeasures {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G} (P : Source α) : Prop :=
  ∀ (p q : Regular α) (g : rationalPoints G)
    (e : (rationalTwist α).centralizer p.val ≃ₜ* (rationalTwist α).centralizer q.val),
    (∀ a, (e a).val = g⁻¹ * a.val * g) → MeasurePreserving e (P.full p).dh (P.full q).dh

/-- The compact volume comparison for central translations with unchanged
full centralizer. -/
def Orbit.CommonVolume {A : LocalGroup.{g}} {θ : MulAut A.X} (x y : Orbit A θ) : Prop :=
  (TwistedSpace.ofAut θ).centralizer x.point = (TwistedSpace.ofAut θ).centralizer y.point →
    ∃ K : Set A.X, IsCompact K ∧ 0 < x.measure.dh (Subtype.val ⁻¹' K) ∧
      x.measure.dh (Subtype.val ⁻¹' K) = y.measure.dh (Subtype.val ⁻¹' K)

/-- The rational origins and discriminants survive changes of representatives.
With uniform centralizer measures, equal centralizers have a common positive
compact volume even across different matching rows. -/
def CentralizerVolumesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    {A : LocalGroup.{g}} {B : LocalGroup.{r}} {θ : MulAut A.X}
    [SecondCountableTopology A.X] [SecondCountableTopology B.X]
    (C : OrbitChart (Rational.group P.dg) A (rationalPoints.mapEquiv α) θ)
    (J : OrbitChart (Rational.group S.dg) B 1 1),
    let rows := saturation (Row.push C J '' M.fixed)
    ∀ R ∈ rows,
      (∀ x ∈ R.source, ∃ p : Regular α,
        x.discriminant = (Rational.source P M.trivial M.sourceConverges p).discriminant ∧
        ∃ g : A.X, x.point = twistedConj θ.toMonoidHom g (C.e p.val)) ∧
      (∀ y ∈ R.target, ∃ q : Regular (Iso.refl H),
        y.discriminant = (Rational.target M.ordinary M.targetConverges q).discriminant ∧
        ∃ g : B.X, y.point = twistedConj (1 : MulAut B.X).toMonoidHom g (J.e q.val)) ∧
      ∀ T ∈ rows,
        (FullMeasures P → ∀ x ∈ R.source, ∀ y ∈ T.source, x.CommonVolume y) ∧
        (S.TorusMeasures → ∀ x ∈ R.target, ∀ y ∈ T.target, x.CommonVolume y)

end Langlands.Endoscopy.Classification.PrincipalCuts
