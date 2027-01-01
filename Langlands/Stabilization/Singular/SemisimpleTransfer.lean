import Langlands.Stabilization.Singular.SmoothTransfer
import Langlands.Stabilization.Singular.SemisimpleSolubility

/-! # Signed transfer including empty source classes -/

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

/-- The local zero equation on all target slices at a place without a source match.
The target unit subgroups and adelic quotient measures are fixed as the level grows. -/
def HasVanishingSlices {F : Type} [Field F] [NumberField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (q : SemisimpleDatum F H) {dh : Measure (AdelicGroupPoints F H)}
    (n : RegularOrbitalMeasures (MonoidHom.id _) dh (adelicLocus F H q.geometricClass))
    (ψ : AdelicGroupPoints F H → ℂ) (v : Place F) : Prop :=
  ∃ V : ∀ w, Subgroup (PlaceGroupPoints F H w),
    ∃ᶠ S : Finset (Place F) in atTop, ∃ B : OrbitMeasureSystem q,
      S = B.S ∧ V = B.U ∧ B.M.quotient = n.quotient ∧
      ∀ i : S, i.val = v → ∀ z : ∀ j : S, PlaceGroupPoints F H j,
        B.signedLocal 1 i (fun y => ψ (finiteSetInsertion F H S (update z i y))) = 0

/-- On locally soluble classes use the slice correspondences. At a place with
no matching class require the local zero equation on target slices. -/
def SemisimpleTransferStatement : Prop :=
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
      ((∀ v : Place F, ∃ c, MatchesAt r v c) → IsSliceTransfer r q m n Δ φ ψ) →
      (∀ v : Place F, (¬ ∃ c, MatchesAt r v c) → HasVanishingSlices q n ψ v) →
      ∀ (t : AdelicRepresentatives F G r.geometricClass)
        (u : AdelicRepresentatives F H q.geometricClass),
        stableOrbitalSum q n u ψ = r.kappaOrbitalSum ω
          (orbitalValue m φ ∘ adelicPoint F G r.geometricClass t) κ

end Langlands.Stabilization.Singular
