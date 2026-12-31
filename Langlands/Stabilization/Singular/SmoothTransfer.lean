import Langlands.Stabilization.Singular.SliceMatches
import Langlands.Stabilization.Singular.JointOrbitalProduct

/-! # Signed orbital transfer on smooth adelic tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Function Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula Langlands.BaseChange
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular
open Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  (r : SemisimpleDatum F G) (q : SemisimpleDatum F H)
  {dg : Measure (AdelicGroupPoints F G)} {dh : Measure (AdelicGroupPoints F H)}
  (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
  (n : RegularOrbitalMeasures (MonoidHom.id _) dh (adelicLocus F H q.geometricClass))
  (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)

/-- At arbitrarily large common levels, the local unit equations off the level
and successive slice equations on the level hold for the restricted tests.
The unit subgroups and the adelic quotient measures stay fixed. -/
def IsSliceTransfer (φ : AdelicGroupPoints F G → ℂ) (ψ : AdelicGroupPoints F H → ℂ) : Prop :=
  ∃ (U : ∀ v, Subgroup (PlaceGroupPoints F G v)) (V : ∀ v, Subgroup (PlaceGroupPoints F H v)),
    ∃ᶠ S : Finset (Place F) in atTop, ∃ (A : OrbitMeasureSystem r) (B : OrbitMeasureSystem q),
      S = A.S ∧ S = B.S ∧ U = A.U ∧ V = B.U ∧
      A.M.quotient = m.quotient ∧ B.M.quotient = n.quotient ∧
      (∀ v ∉ S, A.signedLocal Δ v ((U v : Set _).indicator (fun _ => 1)) =
        B.signedLocal 1 v ((V v : Set _).indicator (fun _ => 1))) ∧
      HasSliceMatches (fun i : S => A.signedLocal Δ i) (fun i : S => B.signedLocal 1 i)
        (φ ∘ finiteSetInsertion F G S) (ψ ∘ finiteSetInsertion F H S)

end

/-- For smooth tests the local equations on cofinally many levels and the
obstruction product normalization give the signed adelic comparison. -/
def SmoothTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    [(haar : Measure (AdelicGroupPoints F H)).IsMulRightInvariant]
    (r : SemisimpleDatum F G) (q : SemisimpleDatum F H)
    {dg : Measure (AdelicGroupPoints F G)} {dh : Measure (AdelicGroupPoints F H)}
    (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
    (n : RegularOrbitalMeasures (MonoidHom.id _) dh (adelicLocus F H q.geometricClass))
    (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)
    (ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ) (κ : r.parameters)
    {hI : IsConnectedReductive r.I}
    (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
    (E : AdelicEvaluations hI), (∀ b, r.HasAdelicObstruction e E b (ω b)) →
    IsObstructionNormalization r e E κ Δ →
    ∀ (φ : AdelicGroupPoints F G → ℂ) (ψ : AdelicGroupPoints F H → ℂ),
      IsAdelicTestFunction F G φ → IsAdelicTestFunction F H ψ →
      IsSliceTransfer r q m n Δ φ ψ →
      ∀ (t : AdelicRepresentatives F G r.geometricClass)
        (u : AdelicRepresentatives F H q.geometricClass),
        stableOrbitalSum q n u ψ = r.kappaOrbitalSum ω
          (orbitalValue m φ ∘ adelicPoint F G r.geometricClass t) κ

end Langlands.Stabilization.Singular
