import Langlands.AlgebraicGeometry.ComponentMonodromy
import Langlands.AlgebraicGeometry.Modules.SectionLocus
import Langlands.Ngo.Hitchin.Curve
import Langlands.Topology.FrontierStratification

/-!
# Meeting the reflection walls and attaining the maximal pair

The positive-degree argument and passage from one smooth connected
cover to the maximal stratum in Ngô, Lemma 5.4.8.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.SchemeModule Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Topology (FrontierStratification)

universe u v

namespace Langlands.Ngo.Hitchin

/-- A wall section on `C` has values in the pullback of `D`. -/
abbrev WallSection {k : Type u} [Field k] {C X : Over (Spec (CommRingCat.of k))}
    (f : C ⟶ X) (D : LineBundle X.left) :=
  structureModule C.left ⟶ (Scheme.Modules.pullback f.left).obj D.obj

/-- Every wall section vanishes somewhere. On a connected smooth cover
where the generators of the proposed inertia bound fix their wall zeros,
this realizes the maximal pair. It persists on the greatest stratum. -/
def MaximalMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (C : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyConnected C.hom]
      (f : C ⟶ X) [Surjective f.left],
      (∀ s : WallSection f D, ∃ y : Spec (CommRingCat.of k) ⟶ C.left,
        y ≫ C.hom = 𝟙 _ ∧ (Scheme.Modules.pullback y).map s = 0) ∧
      ∀ (G : Type v) [Group G] (ρ : G →* Aut C.left)
        (H : Subgroup G) (R : Set G), Subgroup.closure R = H →
        (∀ r ∈ R, ∃ s : WallSection f D,
          ∀ y : Spec (CommRingCat.of k) ⟶ C.left, y ≫ C.hom = 𝟙 _ →
            (Scheme.Modules.pullback y).map s = 0 → y ≫ (ρ r).asIso.hom = y) →
        ∀ x : C.left, componentInertia ρ x ≤ H →
          let P := (componentInertia ρ x, componentStabilizer ρ x)
          P = (H, ⊤) ∧
          ∀ (A : Scheme.{u}) [IrreducibleSpace A] (S : FrontierStratification A)
            (F : S.Index → Subgroup G × Subgroup G), Monotone F →
            (∀ i, (F i).1 ≤ H) → P ∈ Set.range F →
            ∃ i, IsTop i ∧ F i = (H, ⊤)

end Langlands.Ngo.Hitchin
