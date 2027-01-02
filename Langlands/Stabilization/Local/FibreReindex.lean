import Langlands.Stabilization.Local.EndoscopicFibre
import Langlands.Stabilization.Local.GeometricIndices

/-! # Changing the base point of the two fibres in X.3.2 -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.FibreReindex
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Parameter
open GeometricIndices

universe u v
variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  {θ : M ≅ M} {g h : Regular θ}

def Rational (e : X g ≃ X h) : Prop :=
  ∀ p : StableFibre g, ∃ q : StableFibre h, q.val = p.val ∧
    e (Quotient.mk (rationalConjugacy g) p) = Quotient.mk (rationalConjugacy h) q

variable [IsAffineHom M.X.hom] {W : Type v} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}

def Matches (A : EllipticCharts θ L b) (e : XE A g ≃ XE A h) : Prop :=
  ∀ (D : ↥A.data) (p : (A.charts D).Points g), ∃ q : (A.charts D).Points h,
    q.val = p.val ∧ e ⟨D, (A.charts D).orbitOf g p⟩ = ⟨D, (A.charts D).orbitOf h q⟩

def Statement : Prop :=
  ∀ {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] {θ : M ≅ M} {W : Type v} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}
    (A : EllipticCharts θ L b) {g h : Regular θ}, geometricConjugate θ g.val h.val →
    (∃! e : X g ≃ X h, Rational e) ∧ k g = k h ∧
    (∃! e : XE A g ≃ XE A h, Matches A e) ∧
    ∀ D, (A.charts D).Free g ↔ (A.charts D).Free h

#check Matches
#check Statement

end Langlands.Stabilization.Local.FibreReindex
