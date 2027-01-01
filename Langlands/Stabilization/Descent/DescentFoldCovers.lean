import Langlands.Stabilization.Descent.DescentCartanCover
import Langlands.Stabilization.Descent.DescentRootFolding

/-! # The two derived covers and the projection between their coroot spans -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy.Weighted Endoscopy.Weighted.CentralProjection
open Endoscopy.Nonstandard Nonstandard TwistedElliptic GeometricRoot TwistedElliptic.EndoscopicTorus

namespace DescentGeometry.Fold

variable {F : Type} [Field F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}
  {U : CommGroupScheme (Spec (CommRingCat.of F))} {G B H E : Pinned F}

/-- Realize the coroot lattice in a torus, with a character for each
signed root inducing its usual functional on that lattice. -/
structure Placement (H : Pinned F) (U : CommGroupScheme (Spec (CommRingCat.of F))) where
  root : H.datum.I → Ch U
  push : corootLattice H.datum →ₗ[ℤ] Adelic.X U
  injective : Function.Injective push
  eval : ∀ i y, latticePairing (geometric U) (root i) (push y) = H.datum.datum.root' i y.val

namespace Placement

variable (P : Placement H U)

def pair (i : H.datum.I) : Ch U × Adelic.X U :=
  (P.root i, P.push ⟨H.datum.datum.coroot i, Submodule.subset_span ⟨i, rfl⟩⟩)

/-- Restrict the covering map to its actual range before applying `push`. -/
def via (X : DiagramDerivedCover G H) : G.datum.Y →ₗ[ℤ] Adelic.X U :=
  P.push.comp (X.e.codRestrict (corootLattice H.datum) fun y =>
    X.image ▸ LinearMap.mem_range_self X.e y)

end Placement

/-- Independent coordinates downstairs. The chamber is read on projected
coroots. The same action on the quotient lattice reads both Galois actions. -/
structure Diagram (S : EndoscopicTorus L) (H E : Pinned F) where
  first : Placement H S.Usc
  second : Placement E S.coinv
  height : Adelic.X S.coinv →ₗ[ℤ] ℤ
  pos₁ : ∀ i, H.datum.base.IsPos i ↔ 0 < height (project S (first.pair i).2)
  pos₂ : ∀ i, E.datum.base.IsPos i ↔ 0 < height (second.pair i).2
  action : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
    ∃ g : Adelic.X S.coinv ≃ₗ[ℤ] Adelic.X S.coinv,
      (∀ i, g (project S (first.pair i).2) =
        project S (first.pair ((H.pin.galoisAction σ).indexEquiv i)).2) ∧
      ∀ i, g (second.pair i).2 = (second.pair ((E.pin.galoisAction σ).indexEquiv i)).2

namespace Diagram

variable (C : Diagram S H E)

/-- The two ordinary root computations are independent of the matching. -/
def Systems (D : Fold S) : Prop :=
  Set.range C.first.pair = OrbitRoot.prePair '' D.left ∧
  Set.range C.second.pair = OrbitRoot.endoPair '' D.right

/-- The rational cocharacter square on the actual derived covers. -/
def Square (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B E) (T : Triple G B) : Prop :=
  ∀ y, (C.second.via Y).baseChange ℚ (T.j.push y) =
    (project S).baseChange ℚ ((C.first.via X).baseChange ℚ y)

/-- Simultaneous absolute lifts of the two signed roots above each second index. -/
def Lifts (D : Fold S) (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B E)
    (T : Triple G B) (a b : B.datum.I → S.OrbitRoot) : Prop :=
  ∀ i, a i ∈ D.left ∧ b i ∈ D.right ∧ Matched (a i) (b i) ∧
    C.first.pair (X.index (T.τ i)) = (a i).prePair ∧ C.second.pair (Y.index i) = (b i).endoPair ∧
    T.b i = multiplier (a i) (b i)

end Diagram
end DescentGeometry.Fold

open DescentGeometry DescentGeometry.Fold

/-- The projection restricted to the coroot spans determines the triple
and identifies the factors of any presentation satisfying that square. -/
def DescentFoldCoversStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}
    (D : Fold S) (H E : Pinned F) (C : Diagram S H E),
    C.Systems D → IsQuasiSplit H.group → IsQuasiSplit E.group →
    H.RationalChamber → E.RationalChamber →
    ∀ (G B : Pinned F) (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B E),
      CoverIsogeny.Based X → CoverIsogeny.Based Y →
      (∃! T : Triple G B, C.Square X Y T) ∧
      ∀ T : Triple G B, C.Square X Y T ↔ ∃ a b, C.Lifts D X Y T a b

end Langlands.Stabilization.Descent
