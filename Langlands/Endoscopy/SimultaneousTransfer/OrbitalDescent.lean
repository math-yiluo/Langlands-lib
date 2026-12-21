import Langlands.Endoscopy.SimultaneousTransfer.LieChart
import Langlands.Endoscopy.SimultaneousTransfer.RegularRegion
import Langlands.Endoscopy.SimultaneousTransfer.FourierGerms

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Weighted.OrbitalGerm

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] {C : Z.ClassChart T} {R : RowLaws.{u}}
  (P : RegularRegion C R.toDescentLaws) (top : Z.TopExists)

/-- Local analytic data on orbital quotients, before imposing finite symmetry
on the approximants and lifting their extensions to source tests. -/
structure OrbitalDescent where
  Y : Type w
  I : Type w
  [sourceFinite : Fintype Y]
  [targetFinite : Fintype I]
  A : Y → Tests.{u,u}
  B : I → Tests.{u,u}
  classes : RepeatedClasses Y A
  action : ∀ i, GermAction.{u,u,w} (B i)
  down : P.source →ₗ[ℂ] (∀ y, (A y).Q)
  image : LinearMap.range down = classes.compatible
  stable : ∀ i, (Z.diagram R.toDescentLaws).Elliptic →ₗ[ℂ] (B i).Q
  transfer : ∀ i y, (A y).Q →ₗ[ℂ] (B i).Q
  coeff : I → Y → ℂˣ
  descent : ∀ (x : P.source) i, stable i (Z.transfer R.toDescentLaws top x.val) =
    ∑ y, (coeff i y : ℂ) • transfer i y (down x y)
  gamma : I → ℂˣ
  fourier : ∀ i y a, (action i).germ (transfer i y ((classes.gamma y : ℂ) • classes.hat y a)) =
    (gamma i : ℂ) • (action i).germ ((action i).hat (transfer i y a))
  invariant : ∀ t ∈ (Z.diagram R.toDescentLaws).cuspidalTarget,
    ∀ i, stable i t ∈ (action i).action.invariants
  realization : ∀ i, GermAction.Realization.{u,u,w,u,u} (action i) F
  extend : ∀ i, ∀ b ∈ (action i).regularFixed, ∃ t ∈ P.elliptic, stable i t = b ∧
    ∀ j, j ≠ i → stable j t = 0

attribute [instance] OrbitalDescent.sourceFinite OrbitalDescent.targetFinite

namespace OrbitalDescent
variable {P top} (L : OrbitalDescent (R := R) P top)

/-- Regular rows over a semisimple neighborhood, with their images in the
regular indices of the centralizers. Convergence is uniform over each fiber. -/
structure Rows (a : C.locus) where
  seen : L.I → Set ((Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws))
  cover : ∀ᶠ t in 𝓝 a.val, t ∈ C.locus → ∀ j, C.value R.toDescentLaws j = t → ∃ i, j ∈ seen i
  index : ∀ i, seen i → (L.B i).Index
  scale : ∀ i, seen i → ℂ
  descent : ∀ i (j : seen i), ∀ y ∈ (Z.diagram R.toDescentLaws).cuspidalTarget ⊔
    P.source.map (Z.transfer R.toDescentLaws top),
      (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) j.val y =
        scale i j * (L.B i).eval (index i j) (L.stable i y)
  converges : ∀ i, ∀ S ∈ (L.action i).near, ∀ᶠ t in 𝓝 a.val, t ∈ C.locus →
    ∀ j : seen i, C.value R.toDescentLaws j.val = t → index i j ∈ S

variable [T2Space T] [ZeroDimensionalSpace T] (I : RegularLaws.{u}) (compat : Z.Compatible)

/-- Assemble the finite Fourier argument from compatibility, averaging and
regular lifting on the group. -/
def toFourier : (Z.diagram R.toDescentLaws).FourierDescent.{u,u,w,u}
    (Z.transfer R.toDescentLaws top) where
  Y := L.Y
  I := L.I
  A y := (L.A y).Q
  B i := (L.B i).Q
  G i := LocalTests (L.B i) (L.action i).near
  source := P.source
  cusp := P.cusp
  down := L.down
  admissible := L.classes.compatible
  image := L.image
  stable := L.stable
  germ i := (L.action i).germ
  transfer := L.transfer
  coeff := L.coeff
  descent := L.descent
  hatA := L.classes.hat
  hatB i := (L.action i).hat
  gammaA := L.classes.gamma
  gammaB := L.gamma
  preserve := L.classes.preserve
  fourier := L.fourier
  regular i := (L.action i).regularFixed
  approximation t ht i := (L.realization i).expansion.fixed _ (L.invariant t ht i)
  elliptic := P.elliptic
  extend := L.extend
  regularTransfer := P.regularTransfer (R := R) I compat top

variable {L} {a : C.locus}

open Classical in
def Rows.toCover (U : L.Rows a) : C.DescentCover R.toDescentLaws top a (L.toFourier I compat) where
  seen := U.seen
  cover := U.cover
  read i j := if h : j ∈ U.seen i then
    U.scale i ⟨j, h⟩ • (L.B i).eval (U.index i ⟨j, h⟩) else 0
  descent := by
    intro i j h y hy
    erw [dite_eq_left h]
    exact U.descent i ⟨j, h⟩ y hy
  vanishes := by
    intro i b hb
    have hz := ((L.action i).germ_zero b).mp hb
    filter_upwards [U.converges i {k | (L.B i).eval k b = 0} hz] with t ht
    intro hl j hj eq
    erw [dite_eq_left hj]
    change U.scale i ⟨j, hj⟩ * (L.B i).eval (U.index i ⟨j, hj⟩) b = 0
    exact mul_eq_zero_of_right _ (ht hl ⟨j, hj⟩ eq)

end OrbitalDescent

/-- Obtain the elliptic transfer inputs using a chart of orbital descents at
each class in the locus. -/
def ClassChart.ofOrbitalDescent [T2Space T] [LocallyCompactSpace T] [ZeroDimensionalSpace T]
    (C : Z.ClassChart T) (R : RowLaws.{u}) (I : RegularLaws.{u}) (compat : Z.Compatible)
    (blocks : Z.Blocks) (forward : ∀ e, (C.parameters e).Germs)
    (localData : ∀ a : C.locus, ∃ P : RegularRegion C R.toDescentLaws,
      ∃ L : OrbitalDescent (R := R) P (C.topExists forward), Nonempty (L.Rows a)) : Z.EllipticData R :=
  C.ellipticData R blocks forward fun a => by
    obtain ⟨P, L, ⟨U⟩⟩ := localData a
    exact ⟨L.toFourier I compat, ⟨U.toCover I compat⟩⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
