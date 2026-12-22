import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieCancellation
import Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
import Langlands.Endoscopy.Weighted.OrbitPinningTransport

/-! # The pinned Lie factor of a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoveringLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist LocalDuality
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- One matched diagram with the Galois action and splitting of the
    pinned Lie orbit to which the twists are compared. -/
structure PinnedLieTarget (M : DiagramPinned F (SeparableClosure F)) (X : Space M.group)
    (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) where
  L : Type
  [norm : NormedField L]
  [alg : Algebra F L]
  [zero : CharZero L]
  [ultra : IsUltrametricDist L]
  [complete : CompleteSpace L]
  [finite : FiniteDimensional F L]
  [gal : IsGalois F L]
  [incl : Algebra L (SeparableClosure F)]
  [tower : IsScalarTower F L (SeparableClosure F)]
  D : BasedDatum.{0,0,0}
  D' : BasedDatum.{0,0,0}
  A : BasedDatum.{0,0,0}
  B : BasedDatum.{0,0,0}
  H : BasedDatum.{0,0,0}
  G : BasedDatum.{0,0,0}
  T : DiagramTorusMaps D D' M.datum A B
  P : DiagramRootTable T
  C : DiagramAmbient P H G
  S : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom S.toGrp.X.hom]
  R : DiagramRootChart C L S
  m : DiagramTorusMatch R
  c : DiagramLeviRoots R
  q : DiagramTransferRoots R
  h : DiagramFolding C
  U : LieTorusTwist M.datum (L ≃ₐ[F] L)
  J : DiagramLieGalois R U q.s
  Z : LiePinnedSplitting M U X T₀

namespace PinnedLieTarget

attribute [instance] norm alg zero ultra complete finite gal incl tower affine

variable (D : PinnedLieTarget M X T₀)

abbrev orbit := D.m.leviPinnedOrbit D.c D.q D.h D.J D.Z

/-- The fixed dual element obtained by restricting the diagram parameter. -/
def dual : fixedDual (torusAction F (SeparableClosure F) T₀) :=
  D.U.dualEquiv T₀ D.Z.coord.split D.Z.coord.ident D.Z.coord.transport (SeparableClosure F)
    (D.J.kappa D.h D.m.ε D.m.roots)

theorem character :
    D.orbit.χ = descendedTate F (SeparableClosure F) T₀ D.Z.torus D.dual := rfl

omit [CharZero F] in
theorem dual_apply (y : M.datum.Y) :
    D.dual.val (Multiplicative.ofAdd
      (extendIdentification T₀ D.Z.coord.split D.Z.coord.ident (SeparableClosure F) y)) =
        D.T.dualPoint D.q.s (Multiplicative.ofAdd y) :=
  D.U.dualEquiv_apply T₀ D.Z.coord.split D.Z.coord.ident D.Z.coord.transport
    (D.J.kappa D.h D.m.ε D.m.roots) y

variable (R : MatchedRoots F)

def sourceRoot (j : R.q.LieIndex) : R.R.rootField (R.q.index j) :=
  ⟨diagramToralPoint R.G R.K (R.C.lieImage R.m.barred) (R.G.datum.root j.val),
    R.m.fields R.q R.h j⟩

def targetRoot (j : D.q.LieIndex) : D.R.rootField (D.q.index j) :=
  ⟨diagramToralPoint D.G D.L (D.C.lieImage D.m.barred) (D.G.datum.root j.val),
    D.m.fields D.q D.h j⟩

/-- A reindexing of the symmetric roots with maps of their root fields.
    The root value and the denominator may change by the same unit. -/
structure RootTransport where
  roots : R.q.LieIndex ≃ D.q.LieIndex
  field : ∀ j, R.R.rootField (R.q.index j) →ₐ[F] D.R.rootField (D.q.index (roots j))
  scale : ∀ j, (D.R.rootField (D.q.index (roots j)))ˣ
  value : ∀ j, D.targetRoot (roots j) = (scale j).val * field j (sourceRoot R j)
  denominator : ∀ j, (D.q.b (D.q.index (roots j))).val =
    (scale j).val * field j (R.q.b (R.q.index j)).val
  character : ∀ j z, D.q.χ (D.q.index (roots j)) (field j z) = R.q.χ (R.q.index j) z

namespace RootTransport

variable {D R} (B : D.RootTransport R)

theorem term (j : R.q.LieIndex) :
    D.q.χ (D.q.index (B.roots j))
        (D.targetRoot (B.roots j) / (D.q.b (D.q.index (B.roots j))).val) =
      R.q.χ (R.q.index j) (sourceRoot R j / (R.q.b (R.q.index j)).val) := by
  rw [B.value, B.denominator, mul_div_mul_left _ _ (B.scale j).ne_zero,
    ← map_div₀, B.character]

include B in
theorem product :
    D.q.lieDeltaII (D.C.lieImage D.m.barred) (D.m.fields D.q D.h) =
      R.q.lieDeltaII (R.C.lieImage R.m.barred) (R.m.fields R.q R.h) := by
  let : Fintype R.q.LieIndex := Fintype.ofFinite _
  let : Fintype D.q.LieIndex := Fintype.ofFinite _
  unfold DiagramTransferRoots.lieDeltaII
  symm
  exact Fintype.prod_equiv B.roots _ _ (fun j => (B.term j).symm)

variable (E : MatchedPinning R) (τ : Transport E.orbit D.orbit)

include B in
theorem base_eq (hχ : τ.PullsCharacter)
    (P : LieSplitting.PinningChange E.p D.Z.splitting τ) :
    D.orbit.base = E.orbit.base :=
  P.base_eq hχ (Units.ext B.product)

end RootTransport
end PinnedLieTarget
end Langlands.Endoscopy.Weighted.CoveringLevi
