import Langlands.Stabilization.Singular.OrbitalMeasureProduct
import Langlands.Stabilization.Singular.SignedClassProduct

/-! # Transfer of signed semisimple orbital integrals on product tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Function
open Langlands.Global Langlands.TraceFormula Langlands.BaseChange Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Equation (6.10.1), including finite multiplicative support, on the given
geometric class. The character is tested against the projected obstruction. -/
def IsObstructionNormalization (r : SemisimpleDatum F G) {hI : IsConnectedReductive r.I}
    (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
    (E : AdelicEvaluations hI) (κ : r.parameters)
    (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ) : Prop :=
  ∀ b ω, r.HasAdelicObstruction e E b ω →
    (mulSupport fun v => Δ v (classAt b v)).Finite ∧
    (∏ᶠ v, Δ v (classAt b v)) = (ω κ : ℂ)

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {r : SemisimpleDatum F G}

namespace OrbitMeasureSystem

/-- Product tests with the level of the measures. -/
def IsProductTest (A : OrbitMeasureSystem r) (f : ∀ v, PlaceGroupPoints F G v → ℂ)
    (φ : AdelicGroupPoints F G → ℂ) : Prop :=
  (∀ v ∈ A.S, HasCompactSupport (f v)) ∧
  (∀ v ∉ A.S, f v = (A.U v : Set (PlaceGroupPoints F G v)).indicator (fun _ => 1)) ∧
  IsAdelicFactorization F A.S f A.U φ

/-- The local sum on ordinary conjugacy classes, extended by zero off the matching locus. -/
def signedFactor (A : OrbitMeasureSystem r) (f : ∀ v, PlaceGroupPoints F G v → ℂ)
    (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ) (v : Place F) : ℂ :=
  ∑ᶠ c, Δ v c * ((placeClassSign r.hG v c : ℤ) : ℂ) * placeOrbitalValue r v (A.L v) (f v) c

end OrbitMeasureSystem

/-- Signed stable orbital sum in the geometric class, for the given quotient measures. -/
def stableOrbitalSum {dg : Measure (AdelicGroupPoints F G)} (r : SemisimpleDatum F G)
    (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
    (t : AdelicRepresentatives F G r.geometricClass) (φ : AdelicGroupPoints F G → ℂ) : ℂ :=
  ∑ᶠ b, ((r.classSign b : ℤ) : ℂ) * orbitalValue m φ (adelicPoint F G r.geometricClass t b)

end

/-- Product expansion and the transfer comparison on two nonempty semisimple
classes. The second system may be taken on a simply connected derived cover. -/
def FactoredTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    (r : SemisimpleDatum F G) (A : OrbitMeasureSystem r)
    (f : ∀ v, PlaceGroupPoints F G v → ℂ) (φ : AdelicGroupPoints F G → ℂ),
    A.IsProductTest f φ → ∀ (t : AdelicRepresentatives F G r.geometricClass)
    (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)
    (ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ) (κ : r.parameters),
    let P := orbitalValue A.M φ ∘ adelicPoint F G r.geometricClass t
    ((∀ b, (mulSupport fun v => Δ v (classAt b v)).Finite ∧
        (∏ᶠ v, Δ v (classAt b v)) = (ω b κ : ℂ)) →
      (support P).Finite ∧ (mulSupport (A.signedFactor f Δ)).Finite ∧
      r.kappaOrbitalSum ω P κ = ∏ᶠ v, A.signedFactor f Δ v ∧
      HasSum (fun b => (ω b κ : ℂ) * ((r.classSign b : ℤ) : ℂ) * P b)
        (∏ᶠ v, A.signedFactor f Δ v) ∧ HasProd (A.signedFactor f Δ) (r.kappaOrbitalSum ω P κ)) ∧
    ∀ {hI : IsConnectedReductive r.I}
      (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
      (E : AdelicEvaluations hI), (∀ b, r.HasAdelicObstruction e E b (ω b)) →
      IsObstructionNormalization r e E κ Δ →
      ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
        [LocallyOfFiniteType H.X.hom] [(haar : Measure (AdelicGroupPoints F H)).IsMulRightInvariant]
        (q : SemisimpleDatum F H) (B : OrbitMeasureSystem q)
        (g : ∀ v, PlaceGroupPoints F H v → ℂ) (ψ : AdelicGroupPoints F H → ℂ),
        B.IsProductTest g ψ → (∀ v, B.signedFactor g 1 v = A.signedFactor f Δ v) →
        ∀ u : AdelicRepresentatives F H q.geometricClass,
          stableOrbitalSum q B.M u ψ = r.kappaOrbitalSum ω P κ

end Langlands.Stabilization.Singular
