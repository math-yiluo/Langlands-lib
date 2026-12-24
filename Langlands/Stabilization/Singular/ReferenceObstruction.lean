import Langlands.Stabilization.Singular.ReferenceCocycles

/-! # Change of rational reference for the projected obstruction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F]
  {I I' G : GroupScheme (Spec (CommRingCat.of F))}

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The cohomological duality input of Kottwitz (1986), §2.8, for inner
forms with the twisting cocycle lifted to the diagonal group. -/
def InnerAdelicDuality {hI : IsConnectedReductive I} {hI' : IsConnectedReductive I'}
    (E : AdelicEvaluations hI) (E' : AdelicEvaluations hI') : Prop :=
  ∀ (φ : InnerIdentification I I') D, InducesComponentMap hI hI' φ D →
    ∀ b, IsDiagonalTwist φ b →
    ∀ (z : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I))
      (z' : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I'))
      (hz : IsLocallyConstant z.val) (hz' : IsLocallyConstant z'.val),
      TwistRelated φ b z z' → E'.beta (lcClass z' hz') = (E.beta (lcClass z hz)).comp D.toMonoidHom

/-- The comparison of obstruction groups is induced by a derived conjugator
through the fixed dual components of the derived centralizers. -/
def SemisimpleDatum.Reference.IsComparison {r : SemisimpleDatum F G} (s : r.Reference)
    {hI : IsConnectedReductive r.I} {hI' : IsConnectedReductive s.I}
    (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
    (f : Components (relativeAction s.hH r.hJ s.j) ≃* Components (centreAction hI'))
    (W : s.datum.obstructionGroup ≃* r.obstructionGroup) : Prop :=
  ∃ p φ D, s.Carries p ∧ s.Restricts p φ ∧ InducesComponentMap hI hI' φ D ∧
    ∀ x, e (W x).val = D (f x.val)

/-- The comparison is independent of the conjugator and identifies the two
obstructions at every point of the common geometric class. -/
def ReferenceObstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (s : r.Reference), s.Stable →
    ∀ (hI : IsConnectedReductive r.I) (hI' : IsConnectedReductive s.I)
      (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
      (f : Components (relativeAction s.hH r.hJ s.j) ≃* Components (centreAction hI')),
    r.IsComponentComparison e → s.datum.IsComponentComparison (hI := hI') f →
    (∃! W, s.IsComparison e f W) ∧
    ∀ W, s.IsComparison e f W → ∀ (E : AdelicEvaluations hI) (E' : AdelicEvaluations hI'),
      InnerAdelicDuality E E' → ∀ γA, r.InClass γA → s.datum.InClass γA ∧
        ∀ χ : r.ObstructionCharacters, r.HasObstruction e E γA χ ↔
          s.datum.HasObstruction (hI := hI') f E' γA (χ.comp W.toMonoidHom)

end Langlands.Stabilization.Singular
