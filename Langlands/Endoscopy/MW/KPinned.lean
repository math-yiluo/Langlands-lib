import Langlands.Endoscopy.MW.KSpace
import Langlands.Endoscopy.MW.PinnedTwist
import Langlands.Endoscopy.MW.BasedTransport
import Langlands.GroupScheme.LocalGroupIsoBaseChangeNaturality

/-! # Common based root datum of a real twisted K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

local instance componentAffine (C : Component ℝ) : IsAffineHom C.G.X.hom :=
  C.reductive.isAffineHom

local instance componentFiniteType (C : Component ℝ) : LocallyOfFiniteType C.G.X.hom := by
  let := C.reductive.smooth
  infer_instance

attribute [local instance] geometricAffine

/-- An arbitrary geometric pinning with rational maximal torus. -/
abbrev ComponentPin (C : Component ℝ) := GaloisPinningData ℝ (AlgebraicClosure ℝ) C.G

namespace KSpace

variable (K : KSpace) (i j : K.family.Index)

/-- The actual comparison of the geometric group schemes from `j` to `i`. -/
def comparison :
    (baseChange (toAlgebraicClosure ℝ)).obj (K.family.component j).G ≅
      (baseChange (toAlgebraicClosure ℝ)).obj (K.family.component i).G :=
  (K.frame.ψ i j).toBaseChangeIso

/-- The image of the origin in geometric group coordinates. -/
def shiftPoint : rationalPoints ((baseChange (toAlgebraicClosure ℝ)).obj
    (K.family.component i).G) :=
  (baseChangeBasePointsEquiv (barSpec ℝ).hom _).symm (K.maps.shift i j)

/-- The comparison on root data includes the full weight and coweight lattices. -/
def pinnedComparison (p : ComponentPin (K.family.component i))
    (q : ComponentPin (K.family.component j)) :=
  basedTransport q.toSplitPinning p.toSplitPinning (K.comparison i j)

end KSpace

/-- Coherence, invariance under change of frame, the common star action,
the common pinned twist and the equality of the orders of the twists. -/
def KPinnedStatement : Prop :=
  (∀ {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (E : G ≅ G),
    basedTransport p p E = (pinningProjection p (Aut.of E)).val) ∧
  ∀ (K : KSpace) (i j : K.family.Index)
    (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j)),
    let E := K.comparison i j
    let e := K.pinnedComparison i j p q
    let B := baseChange (toAlgebraicClosure ℝ)
    InnerGalois E ∧
    (B.mapIso (K.θ j) ≪≫ E =
      E ≪≫ B.mapIso (K.θ i) ≪≫ (B.obj (K.family.component i).G).innerIso (K.shiftPoint i j)) ∧
    (∀ f ∈ K.family.frames, basedTransport q.toSplitPinning p.toSplitPinning
      (f.ψ i j).toBaseChangeIso = e) ∧
    (∀ l (r : ComponentPin (K.family.component l)),
      K.pinnedComparison i l p r = e.comp (K.pinnedComparison j l q r)) ∧
    K.pinnedComparison i i p p = RootPairing.Equiv.id p.toSplitPinning.rootDatum ∧
    (∀ a, a ∈ q.toSplitPinning.base.support ↔ e.indexEquiv a ∈ p.toSplitPinning.base.support) ∧
    (∀ σ, e.comp (q.starAction σ).val = (p.starAction σ).val.comp e) ∧
    e.comp (pinnedTwist q (K.θ j)).val = (pinnedTwist p (K.θ i)).val.comp e ∧
    ∀ n : ℕ, pinnedTwist p (K.θ i) ^ n = 1 ↔ pinnedTwist q (K.θ j) ^ n = 1

end Langlands.Endoscopy.MW
