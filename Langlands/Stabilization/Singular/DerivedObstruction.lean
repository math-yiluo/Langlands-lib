import Langlands.Stabilization.Singular.TransporterVariation
import Langlands.Stabilization.Singular.RelativeCentre

/-! # The first obstruction and the invariant of two adelic elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "act" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)

/-- The group `A(I)` of characters of the fixed dual centre components. -/
abbrev ComponentCharacters (hI : IsConnectedReductive I) :=
  Components (centreAction hI) →* ℂˣ

/-- The two evaluations of Kottwitz (1986), (2.2.1) and (2.3.1), the latter
on representatives in the twist defined by `z`. -/
structure AdelicEvaluations (hI : IsConnectedReductive I) where
  beta : AdelicCentreH1 F I → ComponentCharacters hI
  twisted : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I) →
    (Γ → OverAdeles F I) → ComponentCharacters hI

/-- The parts of reductive cohomological duality used for §§6.3–6.4,
formulated for arbitrary cocycles on `I`. -/
def AdelicDualityLaws {hI : IsConnectedReductive I} (E : AdelicEvaluations hI) : Prop :=
  (∀ a, E.beta a = 1 ↔ a ∈ Set.range (diagonalH1 F I)) ∧
  ∀ (z z' : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I))
    (hz : IsLocallyConstant z.val) (hz' : IsLocallyConstant z'.val)
    (b : Γ → OverAdeles F I), IsTwistedAdelicCocycle z b →
    (∀ σ, z'.val σ = centreProjection F I (b σ) * z.val σ) →
    E.beta (lcClass z' hz') = E.beta (lcClass z hz) * E.twisted z b

namespace SemisimpleDatum

variable (r : SemisimpleDatum F G) {hI : IsConnectedReductive r.I}
  (E : AdelicEvaluations hI)

/-- Evaluate the transporter class by (2.2.1). -/
def HasDerivedObstruction (γA : AdelicGroupPoints F G) (o : ComponentCharacters hI) : Prop :=
  ∃ a, r.HasClass γA a ∧ E.beta a = o

/-- Evaluate the difference torsor by (2.3.1) in the coordinates of the first transporter. -/
def HasDerivedInvariant (γA γB : AdelicGroupPoints F G) (v : ComponentCharacters hI) : Prop :=
  ∃ (c : TransporterChart r.d r.geometricPoint r.I) (g h : OverAdeles F r.D), ∃ z b,
    r.Compatible c ∧ c.IsRepresentative γA g z ∧ r.Carries γA γB h ∧
    IsTwistedAdelicCocycle z b ∧ (∀ σ, c.i (b σ) = g * h⁻¹ * act r.D σ h * g⁻¹) ∧
    E.twisted z b = v

end SemisimpleDatum

/-- Existence, uniqueness, rationality and variation for the first obstruction. -/
def DerivedObstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) {hI : IsConnectedReductive r.I} (E : AdelicEvaluations hI),
    AdelicDualityLaws E → ∀ γA, r.InClass γA →
      (∃! o, r.HasDerivedObstruction E γA o) ∧
      (∀ o, r.HasDerivedObstruction E γA o → (o = 1 ↔ r.MeetsByDerived γA)) ∧
      ∀ γB, r.InClass γB → (∃! v, r.HasDerivedInvariant E γA γB v) ∧
        ∀ o o' v, r.HasDerivedObstruction E γA o → r.HasDerivedObstruction E γB o' →
          r.HasDerivedInvariant E γA γB v → o' = o * v

end Langlands.Stabilization.Singular
