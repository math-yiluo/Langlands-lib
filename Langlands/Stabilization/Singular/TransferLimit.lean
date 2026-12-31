import Langlands.Stabilization.Singular.FactoredTransfer
import Langlands.Stabilization.Singular.OrbitalStage

/-! # Extension of signed transfer at fixed compact supports -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.BaseChange Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  (r : SemisimpleDatum F G) (q : SemisimpleDatum F H)
  {dg : Measure (AdelicGroupPoints F G)} {dh : Measure (AdelicGroupPoints F H)}
  (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
  (n : RegularOrbitalMeasures (MonoidHom.id _) dh (adelicLocus F H q.geometricClass))
  (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)

/-- Locally matching product pairs. The finite levels may vary, with the adelic
quotient measures fixed throughout. -/
def IsLocalProductPair (φ : AdelicGroupPoints F G → ℂ) (ψ : AdelicGroupPoints F H → ℂ) : Prop :=
  ∃ (A : OrbitMeasureSystem r) (B : OrbitMeasureSystem q),
    A.M.quotient = m.quotient ∧ B.M.quotient = n.quotient ∧
    ∃ (f : ∀ v, PlaceGroupPoints F G v → ℂ) (g : ∀ v, PlaceGroupPoints F H v → ℂ),
      A.IsProductTest f φ ∧ B.IsProductTest g ψ ∧
      ∀ v, B.signedFactor g 1 v = A.signedFactor f Δ v

/-- Simultaneous uniform approximation by finite linear combinations of locally
matching pairs, with a fixed compact support on each side. -/
def IsTransferLimit (φ : AdelicGroupPoints F G → ℂ) (ψ : AdelicGroupPoints F H → ℂ) : Prop :=
  ∃ (K : Set (AdelicGroupPoints F G)) (L : Set (AdelicGroupPoints F H)),
    IsCompact K ∧ IsCompact L ∧ ∃ (x : orbitalStage K) (y : orbitalStage L),
      (⇑x.val) = φ ∧ (⇑y.val) = ψ ∧
      (x, y) ∈ closure (Submodule.span ℂ {p : orbitalStage K × orbitalStage L |
        IsLocalProductPair r q m n Δ p.1.val p.2.val} : Set (orbitalStage K × orbitalStage L))

end

/-- Transfer on the closed linear span, with uniqueness of the stable orbital value
for a fixed source function. -/
def TransferLimitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [(haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant]
    [(haar : Measure (AdelicGroupPoints F H)).IsMulRightInvariant]
    (r : SemisimpleDatum F G) (q : SemisimpleDatum F H)
    {dg : Measure (AdelicGroupPoints F G)} [dg.IsHaarMeasure]
    {dh : Measure (AdelicGroupPoints F H)} [dh.IsHaarMeasure]
    (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
    (n : RegularOrbitalMeasures (MonoidHom.id _) dh (adelicLocus F H q.geometricClass))
    (Δ : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ)
    (ω : AdelicClasses F G r.geometricClass → r.parameters →* ℂˣ) (κ : r.parameters)
    {hI : IsConnectedReductive r.I}
    (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
    (E : AdelicEvaluations hI), (∀ b, r.HasAdelicObstruction e E b (ω b)) →
    IsObstructionNormalization r e E κ Δ →
    ∀ (φ : AdelicGroupPoints F G → ℂ) (ψ : AdelicGroupPoints F H → ℂ),
      IsTransferLimit r q m n Δ φ ψ →
      (∀ (t : AdelicRepresentatives F G r.geometricClass)
        (u : AdelicRepresentatives F H q.geometricClass),
        stableOrbitalSum q n u ψ = r.kappaOrbitalSum ω
          (orbitalValue m φ ∘ adelicPoint F G r.geometricClass t) κ) ∧
      ∀ ψ', IsTransferLimit r q m n Δ φ ψ' →
        ∀ u u', stableOrbitalSum q n u ψ = stableOrbitalSum q n u' ψ'

end Langlands.Stabilization.Singular
