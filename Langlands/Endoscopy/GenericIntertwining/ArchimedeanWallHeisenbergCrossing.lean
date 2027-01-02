import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergRanges
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergULine

/-! # Both orientations of a multipliable unitary crossing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open ClassicalForm ClassicalForm.MatrixFrame
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open SmoothModel.Wall.Heisenberg
open scoped Classical Pointwise _root_.Matrix
open private ArchimedeanClassical.negative_exponent from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanCentralDiagonal
attribute [local implicit_reducible] Kind.dim

universe d

local notation "U" n:max => QuasiSplitUnitary.groupOf Complex.conjAe n

variable {n : ℕ} {S P Q : ParabolicPair (unitaryReal n)} {F : ClassicalTits.Frame .linear n ℂ (U n)}
  {i j : Fin n}

namespace SmoothModel.Wall.Heisenberg.CoordinateChart

/-- Reversing the endpoint leaves the compact cocharacter unchanged. The split
cocharacter and the choice of frames stay as given in the chart. -/
noncomputable def reindex_rev {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q} {J : P.splitPart}
    (c : CoordinateChart F B a b J i.rev j) : CoordinateChart F B a b J i j where
  hom := c.hom
  compact := c.compact
  lower := c.lower
  upper := c.upper
  lower_eq := c.lower_eq
  upper_eq := c.upper_eq
  split := c.split
  diagonal z hz := by
    rw [c.diagonal z hz, compactCoordinate, Fin.rev_rev, add_comm (ClassicalTits.axis i.rev)]
    rfl

end SmoothModel.Wall.Heisenberg.CoordinateChart

namespace ArchimedeanClassical.PinnedPath

variable {L M N : Levi .linear n} {p q : Signed n}
  {a : WeylLift S P} {b : WeylLift P Q} {w : WeylLift S Q}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (ht : Twist.unitary.Fits L) (hl : Function.Injective L.level)
  (hij : i < j) (hj : j.rev = j)
  (φ : ClassicalAdjoint.Parameter L .unitary component) (hφ : φ.Bounded)
  {X Y : S.splitPart} (A : EntryFrame S (read unitaryWeight))
  (hf : ∀ g, F.read g = g.val.val) {τ : HilbertRepresentation.{0,d} S.zeroLeviSubgroup}

local notation "l" => chamber X
local notation "r" => chamber Y
local notation "Ξ" => fineSpectrum (Z.grading H 1) ht φ hφ
local notation "α" => Z.unitaryAxisRay i

include ht in
theorem unitaryAxisRay_rev (i : Fin n) : Z.unitaryAxisRay i.rev = -Z.unitaryAxisRay i := by
  have h : restrict L (ClassicalTits.axis i.rev) = -restrict L (ClassicalTits.axis i) := reversed_axis ht i
  rw [unitaryAxisRay, unitaryAxisRay, h, Z.root.readsRoots.root_neg Z.hL]
  simp [ParabolicPair.rootRay]

include ht hl in
theorem unitarySplit_matrix (X : S.splitPart) (i : Fin n) :
    (Z.unitarySplit (chamber X) i).val = ArchimedeanClassical.splitMatrix .linear ℂ
      (ClassicalTits.axis i - ClassicalTits.axis i.rev) := by
  rw [unitarySplit, (chamber X).lift.split_symm_eq_ad,
    show (chamber X).lift.rep = 1 from rfl, (unitaryReal n).ad_one]
  exact Z.root.matrices.coe_eval (test_mem ht hl i)

include ht hl in
theorem unitarySplit_rev (X : S.splitPart) (i : Fin n) :
    Z.unitarySplit (chamber X) i.rev = -Z.unitarySplit (chamber X) i := by
  apply Subtype.ext
  rw [Submodule.coe_neg, Z.unitarySplit_matrix ht hl, Z.unitarySplit_matrix ht hl,
    Fin.rev_rev, ← neg_sub]
  simp only [ArchimedeanClassical.splitMatrix, ArchimedeanClassical.negative_exponent,
    Int.cast_neg, map_neg, Matrix.diagonal_neg]

include ht hl hf in
theorem unitary_chart (T : Triple n)
    (hp : Z.unitaryAxisRay T.i ∈ (labeling S).pos (chamber X))
    (he : (labeling S).pos (chamber Y) =
      RootArrangement.cross ((labeling S).pos (chamber X)) (Z.unitaryAxisRay T.i)) :
    Nonempty (CoordinateChart F A.bases (l).lift (r).lift (Z.unitarySplit l T.i) T.i T.j) :=
  T.chart_crossing Z.root Z.shape ht hl A hf hp he (T.shortRoot_ray Z.root Z.shape ht hl Z.hL)
    (Z.unitarySplit_matrix ht hl X T.i)

include hl hij hj hf in
/-- The multipliable crossing criterion with the matrix chart constructed from the root model. -/
theorem unitary_mixed_crossing (h : CoordinateAction F τ φ)
    {δ : Module.Dual ℝ S.splitPart} (hp : δ ∈ (labeling S).pos (chamber X))
    (he : (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) δ)
    (hd : δ = α ∨ δ = -α) :
    Wall.MixedRootWithHeisenberg ((l).lift.ratio (r).lift) A.bases (l).lift (r).lift ((l).lift.act τ)
      ((Ξ).blocks δ) ((Ξ).axisAt l δ) := by
  let T : Triple n := ⟨i,j,hij.ne,hj⟩
  rcases hd with rfl | rfl
  · obtain ⟨c⟩ := Z.unitary_chart ht hl A hf T hp he
    exact Z.unitary_mixed_of_chart H ht hl hij hj φ hφ h (.inl ⟨rfl, rfl⟩) c
  · rw [← Z.unitaryAxisRay_rev ht] at hp he
    obtain ⟨c⟩ := Z.unitary_chart ht hl A hf ⟨i.rev, j, T.rev_ne, hj⟩ hp he
    exact Z.unitary_mixed_of_chart H ht hl hij hj φ hφ h
      (.inr ⟨rfl, Z.unitarySplit_rev ht hl X i⟩) (CoordinateChart.reindex_rev c)

end ArchimedeanClassical.PinnedPath

namespace ArchimedeanClassical.PinnedPath

variable {f : SplitBC.Family} {c : EvenOrthogonal.Cuts n}

local notation "dimU" => SplitBC.size f n
local notation "src" => FlagPair.pair (unitaryStandard f c)
local notation "lev" => ClassicalTits.Unitary.level f c
local notation "entries" => unitaryFrame (SplitBC.cutLabel f c) (SplitBC.cutLabel_isSelfDual c)

/-- With a standard unitary Levi parameter the compact coordinate action follows
from the Hilbert block model, so the crossing needs no separate character hypothesis. -/
theorem standard_unitary_mixed_crossing
    {P Q : ParabolicPair (unitaryReal dimU)} {M N : Levi .linear dimU} {p q : Signed dimU}
    {F : ClassicalTits.Frame .linear dimU ℂ (U dimU)} {a : WeylLift src P}
    {b : WeylLift P Q} {w : WeylLift src Q} (Z : PinnedPath lev M N p q F a b w)
    (H : Paths lev M N p q) (hl : Function.Injective (lev).level)
    (hf : ∀ g, F.read g = g.val.val) {i j : Fin dimU} (hij : i < j) (hj : j.rev = j)
    {π : HilbertRepresentation.{0,d} (src).leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter lev .unitary component}
    (hΦ : RealLevi.IsUnitaryLeviParameter f c π Φ)
    {X Y : (src).splitPart} {δ : Module.Dual ℝ (src).splitPart}
    (hp : δ ∈ (labeling src).pos (chamber X))
    (he : (labeling src).pos (chamber Y) = RootArrangement.cross ((labeling src).pos (chamber X)) δ)
    (hd : δ = Z.unitaryAxisRay i ∨ δ = -Z.unitaryAxisRay i) :
    let E := fineSpectrum (Z.grading H 1) (unitaryLevel_fits f c) Φ (hΦ.bounded f c)
    Wall.MixedRootWithHeisenberg ((chamber X).lift.ratio (chamber Y).lift) (entries).bases
      (chamber X).lift (chamber Y).lift ((chamber X).lift.act (Component.onZero π))
      (E.blocks δ) (E.axisAt (chamber X) δ) :=
  Z.unitary_mixed_crossing H (unitaryLevel_fits f c) hl hij hj Φ (hΦ.bounded f c) entries hf
    (coordinateAction_of_unitary hl hf hΦ) hp he hd

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
