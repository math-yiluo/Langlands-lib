import Langlands.Endoscopy.MW.PinnedWeyl
import Langlands.Endoscopy.MW.RootCentre
import Langlands.Endoscopy.TwistedTransferFactor.DualChart
import Langlands.Endoscopy.TwistedTransferFactor.TorusQuotientProof

/-! # The geometric norm chart of an invariant lattice map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer TwistedTransferFactor PinnedWeyl RootCentre
universe u

/-- The pinned twisted origin and the identification of the endoscopic
character lattice with the invariant characters of the source torus. -/
structure LatticeNorm {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (P : SplitPinning G) (Q : SplitPinning H) (α : G ≅ G) where
  e : rationalPoints G
  a : P.Iso P
  pinned : a.groupIso = adjointAt α e
  f : characterLattice Q.torus →+ characterLattice P.torus
  invariants : InvariantLatticeMap a.torusIso f

namespace LatticeNorm
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {P : SplitPinning G} {Q : SplitPinning H} {α : G ≅ G} {β : H ≅ H}

/-- The part of the norm-root formula needed to restrict the map to centres. -/
def OrbitRoots (N : NormChart α β) : Prop :=
  ∀ j : N.Q.rootIndex, ∃ i : N.P.rootIndex,
    N.ξ ≫ N.Q.rootDatum.root j = orbitRoot N i ∨
    N.ξ ≫ N.Q.rootDatum.root j = (2 : ℤ) • orbitRoot N i

variable [IsAlgClosed k] (L : LatticeNorm P Q α)

/-- Use the split quotient torus to form the chart in group coordinates on
both sides, with the identity as target origin. -/
def chart : NormChart α (Iso.refl H) :=
  let h := (torusQuotient P.torus Q.torus P.isSplitTorus Q.isSplitTorus
    L.a.torusIso L.f L.invariants).exists
  { P := P
    Q := Q
    e := L.e
    e' := 1
    a := L.a
    pinned := L.pinned
    central := by
      apply Iso.ext
      rw [adjointAt, Iso.trans_hom, Iso.refl_hom, innerIso_one_hom, Category.id_comp]
    ξ := h.choose
    onto := h.choose_spec.2.2.2.1
    kernel := h.choose_spec.2.2.2.2
    torusAffine := P.isSplitTorus.isAffineHom
    torusFinite := by
      let : Smooth P.torus.toGrp.X.hom := P.isSplitTorus.smooth
      infer_instance }

end LatticeNorm

/-- Recognition of the quotient torus map, the reflection test for the
constructed chart, and the integral centre criterion for any norm chart. -/
def LatticeNormStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G},
    (∀ {P : SplitPinning G} {Q : SplitPinning H} (L : LatticeNorm P Q α),
      (∀ ξ : P.torus ⟶ Q.torus, ξ = L.chart.ξ ↔
        characterLattice.comapHom (CommGroupScheme.groupHom ξ) = L.f) ∧
      L.a.torusIso.hom ≫ L.chart.ξ = L.chart.ξ ∧
      (LiftsReflections P Q L.a L.f → L.chart.WeylCompatibility)) ∧
    ∀ {β : H ≅ H} (N : NormChart α β), LatticeNorm.OrbitRoots N →
      PullsRoots N.P N.Q (CommGroupScheme.groupHom N.ξ)

end Langlands.Endoscopy.MW
