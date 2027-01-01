import Langlands.Endoscopy.MW.CharacterExtensionProof
import Langlands.Endoscopy.MW.PinnedParametersProof
import Langlands.Endoscopy.TorusLLC.Laws
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof

/-! # Characters of local twisted triplets -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open TorusLLC

section Local
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
  [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
  {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
  (L : TorusLaw ρ)

/-- The unique natural reductive extension of the torus correspondence. -/
def TorusLaw.characters : CharacterFamily ρ :=
  (characterExtension_spec ρ L).1.exists.choose

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The homomorphism from pinned central classes to characters of the group. -/
def TorusLaw.pinned (hG : IsConnectedReductive G) (d : GaloisPinningData F (AlgebraicClosure F) G) :
    WeilClass d ρ →* (rationalPoints G →* ℂˣ) :=
  ((pinnedParameters_spec G hG d ρ).2.2 L L.characters
    (characterExtension_spec ρ L).1.exists.choose_spec).1.exists.choose

/-- The character associated to a triplet for the indicated torus normalization. -/
def Triplet.character {d : GaloisPinningData F (AlgebraicClosure F) G} (T : Triplet d ρ)
    (M : TorusLaw ρ) : rationalPoints G →* ℂˣ := M.pinned T.reductive d T.a

/-- The assignment realizes the natural extension in pinned coordinates, and
any presentation in these coordinates gives the same continuous character. -/
def TorusLaw.RealizesLocal : Prop :=
  ExtendsLaw ρ L L.characters ∧
  ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F (AlgebraicClosure F) H)
    (T : Triplet d ρ),
    RealizesCharacters T.reductive d ρ L.characters (L.pinned T.reductive d) ∧
    PointContinuous T.reductive (T.character L) ∧
    ∀ R, ExtendsLaw ρ L R → ∀ ω, RealizesCharacters T.reductive d ρ R ω →
      ω T.a = T.character L

/-- Reversing reciprocity inverts the character, with the triplet unchanged. -/
def TorusLaw.OppositeCharacters (M : TorusLaw ρ) : Prop :=
  L.RealizesLocal ∧ M.RealizesLocal ∧
  ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F (AlgebraicClosure F) H)
    (T : Triplet d ρ), T.character M = (T.character L)⁻¹

end Local

/-- Geometric reciprocity for a nonarchimedean triplet. -/
def nonarchCharacter {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData F (AlgebraicClosure F) G}
    (T : NonarchTriplet d) : rationalPoints G →* ℂˣ :=
  letI := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  T.character (geometricTorusLaw F)

/-- Real reciprocity for a real triplet. -/
def realCharacter {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData ℝ (AlgebraicClosure ℝ) G}
    (T : RealTriplet d) : rationalPoints G →* ℂˣ := T.character realTorusLaw

/-- Identity reciprocity for a complex triplet. -/
def complexCharacter {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData ℂ (AlgebraicClosure ℂ) G}
    (T : ComplexTriplet d) : rationalPoints G →* ℂˣ := T.character complexTorusLaw

/-- The two reciprocity conventions for each of the three local Weil groups. -/
def LocalCharactersStatement : Prop :=
  (∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    letI := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
    (geometricTorusLaw F).OppositeCharacters (arithmeticTorusLaw F)) ∧
  realTorusLaw.OppositeCharacters oppositeRealTorusLaw ∧
  complexTorusLaw.OppositeCharacters oppositeComplexTorusLaw

end Langlands.Endoscopy.MW
