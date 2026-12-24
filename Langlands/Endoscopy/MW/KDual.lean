import Langlands.Endoscopy.MW.KTriplet
import Langlands.Endoscopy.MW.DualComparison

/-! # The common L-group and twisted L-space of a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open LocalDuality SemidirectProduct

attribute [local instance] componentAffine componentFiniteType geometricAffine

/-- Real Weil semidirect product in the coordinates of one component. -/
abbrev ComponentL {C : Component ℝ} (p : ComponentPin C) :=
  LGroup p realWeilProjection.toMonoidHom

/-- Conjugation by the element with coefficient `s` of the twisted dual.
`A` is the extension of the twist to the L-group. -/
def dualAd {C : Component ℝ} (p : ComponentPin C) (A : MulAut (ComponentL p))
    (s : DualPoints p) (x : ComponentL p) : ComponentL p := inl s * A x * (inl s)⁻¹

namespace KSpace
variable (K : KSpace) (i j : K.family.Index)
  (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j))

/-- Compatible lifts of the frame comparison to the pinned complex dual and
its L-group. The Weil coordinate is unchanged. -/
structure DualLift where
  pin : DualIso (pinningDatum p) (pinningDatum q)
  compares : ComparesDual _ _ (K.pinnedComparison j i q p) pin
  equiv : ComponentL p ≃* ComponentL q
  formula : ∀ x, equiv x = ⟨x.left ≫ pin.groupIso.hom.hom.hom, x.right⟩

end KSpace

/-- Canonical coherent L-group comparisons preserve the twisting action and
transport the central shift and the endoscopic conjugation identity together. -/
def KDualStatement : Prop :=
  ∀ (K : KSpace) (i j : K.family.Index) (p : ComponentPin (K.family.component i))
    (q : ComponentPin (K.family.component j)),
    Nonempty (K.DualLift i j p q) ∧ Subsingleton (K.DualLift i j p q) ∧
    ∀ f : K.DualLift i j p q,
      (∀ l (r : ComponentPin (K.family.component l)) (g : K.DualLift j l q r)
        (h : K.DualLift i l p r), h.pin = f.pin.trans g.pin ∧ h.equiv = f.equiv.trans g.equiv) ∧
      (dualSchemeTwist p (K.θ i)).asIso ≪≫ f.pin.groupIso =
        f.pin.groupIso ≪≫ (dualSchemeTwist q (K.θ j)).asIso ∧
      ∀ (A : MulAut (ComponentL p)) (B : MulAut (ComponentL q)),
        ExtendsTwist p realWeilProjection.toMonoidHom (K.θ i) A →
        ExtendsTwist q realWeilProjection.toMonoidHom (K.θ j) B →
        (∀ x, f.equiv (A x) = B (f.equiv x)) ∧
        ∀ (a : WeilCocycles p realWeilProjection),
          ∃ b : WeilCocycles q realWeilProjection,
            (∀ w y, (b.val w).val (ofAdd y) = (a.val w).val
              (ofAdd ((K.pinnedComparison j i q p).coweightMap y))) ∧
            (∀ x, f.equiv (shift p realWeilProjection a x) =
              shift q realWeilProjection b (f.equiv x)) ∧
            ∀ s x, dualAd p A s x = shift p realWeilProjection a x ↔
              dualAd q B (s ≫ f.pin.groupIso.hom.hom.hom) (f.equiv x) =
                shift q realWeilProjection b (f.equiv x)

end Langlands.Endoscopy.MW
