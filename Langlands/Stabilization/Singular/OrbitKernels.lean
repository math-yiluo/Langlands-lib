import Langlands.Stabilization.Singular.DerivedObstruction

/-! # The two cohomology kernels in the full adelic orbit problem -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (r : SemisimpleDatum F G)

local notation "Ω" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)
local notation "act" => TensorGaloisPoint.conjugate F Ω (Adeles F)

/-- A twisted cocycle written in the derived centralizer of the given element. -/
def untwist (c : TransporterChart r.d r.geometricPoint r.I) (g : OverAdeles F r.D)
    (b : Γ → OverAdeles F r.I) (σ : Γ) : OverAdeles F r.D :=
  g⁻¹ * c.i (b σ) * g

/-- Representatives of the intersection of the kernels of (6.6.2) and (6.6.3). -/
def kernelIntersection (γA : AdelicGroupPoints F G)
    (c : TransporterChart r.d r.geometricPoint r.I) (g : OverAdeles F r.D)
    (z : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F r.I)) : Set (Γ → OverAdeles F r.I) :=
  let d := r.D.affinePointsTarget r.d (CommAlgCat.of F B)
  let x := TensorGaloisPoint.extend F Ω (Adeles F) G γA
  {b | IsTwistedAdelicCocycle z b ∧
    (∃ t : OverAdeles F G, t * x * t⁻¹ = x ∧ ∀ σ, d (r.untwist c g b σ) = t⁻¹ * act G σ t) ∧
    ∃ h : OverAdeles F r.D, ∀ σ, r.untwist c g b σ = h⁻¹ * act r.D σ h}

/-- Rational representability of the full adelic conjugacy class. -/
def MeetsRational (γA : AdelicGroupPoints F G) : Prop :=
  ∃ (k : AdelicGroupPoints F G) (x : SectionPoints F G),
    k * γA * k⁻¹ = extendSection F G (Adeles F) x

end SemisimpleDatum

/-- The image of the intersection measures the change of the first obstruction
under full adelic conjugation and gives the rational orbit criterion. -/
def OrbitKernelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) {hI : IsConnectedReductive r.I} (E : AdelicEvaluations hI),
    AdelicDualityLaws E → ∀ γA, r.InClass γA →
    ∀ (c : TransporterChart r.d r.geometricPoint r.I), r.Compatible c →
    ∀ g z, c.IsRepresentative γA g z →
      let S := E.twisted z '' r.kernelIntersection γA c g z
      (∀ v, v ∈ S ↔ ∃ k : AdelicGroupPoints F G, r.HasDerivedInvariant E γA (k * γA * k⁻¹) v) ∧
      ∀ o, r.HasDerivedObstruction E γA o → (SemisimpleDatum.MeetsRational γA ↔ o⁻¹ ∈ S)

end Langlands.Stabilization.Singular
