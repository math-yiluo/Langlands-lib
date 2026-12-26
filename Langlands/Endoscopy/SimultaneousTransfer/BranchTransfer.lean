import Langlands.Endoscopy.SimultaneousTransfer.BranchDescent
import Langlands.Endoscopy.SimultaneousTransfer.TestFamilies
import Langlands.Endoscopy.SimultaneousTransfer.CycleTransfer
import Langlands.Endoscopy.SimultaneousTransfer.LocalNonarchimedean
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent

/-! # Simultaneous transfer on tests from local branch and descent data -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)
local notation "R" => normDensity.laws
local notation "d" => normDensity.laws.toDescentLaws

/-- The two directions of local matching are independent inputs. -/
structure EllipticBranches where
  T : Type z
  [topology : TopologicalSpace T]
  [hausdorff : T2Space T]
  [compact : LocallyCompactSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : Z.ClassChart T
  coherent : Z.X.D.Coherent
  compat : Z.Compatible
  cycles : Z.CycleTests
  cover : ∀ e, (chart.parameters e).Covered.{u,w,z}
  patches : chart.BranchPatches d

attribute [instance] EllipticBranches.topology EllipticBranches.hausdorff
  EllipticBranches.compact EllipticBranches.zeroDim

def EllipticBranches.data {Z : LocalFamily.{u,w} F} (B : Z.EllipticBranches.{u,w,z}) :
    Z.EllipticData.{u,w,z} R :=
  B.chart.ofBranchPatches R B.compat (Z.blocks_of_characterRows B.cycles.characters)
    (fun e => (B.chart.parameters e).germs_of_covered (B.cover e) (R).locallyConstant) B.patches

/-- Local inputs at the ambient group and each representative proper Levi. -/
structure BranchTransfer where
  ambient : Z.EllipticBranches.{u,w,z}
  tower : Z.LeviTowers
  source : tower.SourceCharts
  target : tower.TargetCharts
  extension : tower.PatchesAtElliptic ambient.coherent d ambient.data.parameter
  levi : ∀ p ∈ tower.reps, ∃ M : LocalFamily.{u,w} F,
    Nonempty (M.EllipticBranches.{u,w,z}) ∧ Nonempty (Z.LeviRows d
      (tower.chartGrading ambient.coherent d) p M)

/-- Equality of the measured matching sums with the top stable orbital integrals. -/
def matchesTests (f : Z.X.tests.Test) (g : Z.AuxiliaryTests) : Prop :=
  ∀ e (q : (Z.main e).rows.regular),
    (Z.Y (Z.top e)).tests.orbital q.val (g (Z.top e)) = (Z.main e).rows.row q f

/-- One function on each source Levi, with the actual parabolic formula,
solves all the matching equations for occurrences over that Levi. -/
def matchesProper (f : SchwartzBruhat (rationalPoints Z.X.G)) (g : Z.AuxiliaryTests) : Prop :=
  ∀ p : Z.Proper, ∃ k : SchwartzBruhat (rationalPoints (Z.M p).G),
    (∀ x, k x = (Z.sourceLevi p).L.chart.constant Z.X.D.ω f x) ∧
    ∀ i (h : Z.label i = some p) (q : (Z.lower p i h).rows.regular),
      (Z.Y i).tests.orbital q.val (g i) = (Z.lower p i h).rows.row q k

namespace BranchTransfer
variable {Z} (C : Z.BranchTransfer.{u,w,z})

abbrev grading := C.tower.chartGrading C.ambient.coherent d

include C in
theorem lower : Z.LowerExists := by
  intro p i h
  obtain ⟨M, ⟨B⟩, ⟨L⟩⟩ := C.levi p (C.tower.representative p i h)
  exact L.lower B.data.top ⟨i, h⟩

abbrev layers := Z.layers d C.grading C.lower
abbrev transfer := Z.transfer d C.ambient.data.top

theorem pieces : C.layers.ProperDetection ∧ C.layers.ProperLifting := by
  apply properPieces.{u,u,w,z} _ C.layers
  intro p hp
  obtain ⟨M, ⟨B⟩, ⟨L⟩⟩ := C.levi p hp
  let D : Z.ProperData.{u,w,z} R C.grading C.lower p :=
    ⟨M, B.coherent, B.data, L.action B.data.top C.lower⟩
  exact ⟨D.toLeviData⟩

theorem sourceGrading : C.layers.SourceGrading := by
  have hg := (C.tower.withDegree.withWeyl C.ambient.coherent).sourceGeometry (d)
    (C.source.incidence leviSemisimpleDescent C.ambient.coherent)
  exact C.grading.sourceGrading C.ambient.data.parameter R hg
    (C.grading.germs_of_patches C.ambient.data.parameter R C.ambient.coherent
      (C.source.patches leviSemisimpleDescent C.extension)) C.lower

theorem range : ∃ U, C.layers.Comparison C.transfer U ∧
    LinearMap.range U = (Z.diagram d).simultaneous ∧
    LinearMap.range C.transfer = (Z.diagram d).projected := by
  have hg := (C.tower.withDegree.withWeyl C.ambient.coherent).targetGeometry (d)
    (C.target.incidence leviSemisimpleDescent C.ambient.coherent _)
  exact localRange R Z C.ambient.compat C.grading C.lower C.ambient.data.top C.sourceGrading
    (C.grading.targetLeading _ _ hg) C.pieces.2 (C.ambient.chart.label d)
    (C.ambient.data.comparison C.ambient.coherent)

theorem image : (Z.diagram d).Image C.transfer :=
  ⟨localInjectivity R Z C.ambient.compat C.grading C.lower C.ambient.data.top C.sourceGrading
    C.pieces.1 (Z.inversion_of_blocks d C.ambient.coherent (R).conjugacy C.ambient.data.blocks),
   C.range.choose_spec.2.2,
   localCuspidal R Z C.ambient.compat C.grading C.lower C.ambient.data.top
    (C.ambient.chart.label d) (C.ambient.data.comparison C.ambient.coherent)⟩

include C in
theorem nonarchimedean : NonarchimedeanStatement (Z.diagram d) (Z.rows d) :=
  ⟨C.transfer, Z.transfers d C.ambient.data.top, Z.unique d C.ambient.data.top, C.image⟩

def equiv : Z.X.tests.Q ≃ₗ[ℂ] (Z.diagram d).simultaneous :=
  C.range.choose_spec.1.equiv (Z.covers d) C.image

theorem constant_term (x : Z.X.tests.Q) (p : Z.Proper) (i : Z.Plus) (h : Z.label i = some p) :
    (Z.lower p i h).transfer d (C.lower p i h) ((Z.sourceLevi p).constant d x) =
      (C.equiv x).val i :=
  (C.range.choose_spec.1.levi x p i h).symm

theorem matches_iff (f : Z.X.tests.Test) (g : Z.testFamilies d) :
    Z.matchesTests f g.val ↔ Z.toFamily d g = C.equiv (Z.X.tests.classOf f) := by
  have val (e) (q : (Z.main e).rows.regular) :
      (Z.Y (Z.top e)).tests.eval q.val ((C.equiv (Z.X.tests.classOf f)).val (Z.top e)) =
        (Z.main e).rows.row q f := by
    have proj : (Z.diagram d).projection (C.equiv (Z.X.tests.classOf f)) =
        C.transfer (Z.X.tests.classOf f) := C.range.choose_spec.1.top _
    exact (congrArg ((Z.Y (Z.top e)).tests.eval q.val) (congrFun proj e)).trans
      (Z.transfers d C.ambient.data.top e f q)
  constructor
  · intro h
    apply projectionInjective _ (Z.covers d)
    funext e
    exact (Z.determination d e).eq_of_eval_eq fun q => (h e q).trans (val e q).symm
  · intro h e q
    rw [← h] at val
    exact val e q

/-- A linear choice of matching auxiliary functions. -/
def forward : Z.X.tests.Test →ₗ[ℂ] Z.testFamilies d :=
  (Z.chooseFamily d).comp (C.equiv.toLinearMap.comp Z.X.tests.classOf)

/-- A linear source test for each compatible tuple of auxiliary functions. -/
def backward : Z.testFamilies d →ₗ[ℂ] Z.X.tests.Test :=
  Z.X.tests.chooseTest.comp (C.equiv.symm.toLinearMap.comp (Z.toFamily d))

theorem forward_matches (f : Z.X.tests.Test) : Z.matchesTests f (C.forward f).val :=
  (C.matches_iff _ _).mpr (Z.toFamily_chooseFamily d _)

theorem backward_matches (g : Z.testFamilies d) : Z.matchesTests (C.backward g) g.val := by
  rw [C.matches_iff]
  change Z.toFamily d g = C.equiv (Z.X.tests.classOf (Z.X.tests.chooseTest
    (C.equiv.symm (Z.toFamily d g))))
  rw [Tests.classOf_chooseTest, LinearEquiv.apply_symm_apply]

include C in
/-- One actual parabolic integral serves every occurrence over the same Levi. -/
theorem shared_constant (f : SchwartzBruhat (rationalPoints Z.X.G)) (g : Z.AuxiliaryTests)
    (hg : Z.compatibleTests g) (matchTop : Z.matchesTests f g) (p : Z.Proper) :
    ∃ k : SchwartzBruhat (rationalPoints (Z.M p).G),
      (∀ x, k x = (Z.sourceLevi p).L.chart.constant Z.X.D.ω f x) ∧
      ∀ i (h : Z.label i = some p) (q : (Z.lower p i h).rows.regular),
        (Z.Y i).tests.orbital q.val (g i) = (Z.lower p i h).rows.row q k := by
  let t : Z.testFamilies d := ⟨g, (Z.compatibleTests_iff d g).mp hg⟩
  have he := (C.matches_iff f t).mp matchTop
  obtain ⟨k, hk, cls⟩ := (Z.sourceLevi p).onTests d f
  refine ⟨k, hk, fun i h q => ?_⟩
  have lo := C.constant_term (Z.X.tests.classOf f) p i h
  rw [cls, ← he] at lo
  exact (congrArg ((Z.Y i).tests.eval q.val) lo.symm).trans
    ((Z.lower p i h).isTransfer d (C.lower p i h) k q)

include C in
/-- Exact range on auxiliary functions, with no compatibility assumption on `g`. -/
theorem range_on_tests (g : Z.AuxiliaryTests) :
    Z.compatibleTests g ↔ ∃ f : SchwartzBruhat (rationalPoints Z.X.G),
      Z.matchesTests f g ∧ Z.matchesProper f g := by
  constructor
  · intro hg
    let t : Z.testFamilies d := ⟨g, (Z.compatibleTests_iff d g).mp hg⟩
    exact ⟨C.backward t, C.backward_matches t, C.shared_constant _ _ hg (C.backward_matches t)⟩
  · rintro ⟨f, htop, hproper⟩
    have same : Z.tupleClass d g = (C.equiv (Z.X.tests.classOf f)).val := by
      funext i
      cases hi : Z.label i with
      | none =>
        obtain ⟨e, rfl⟩ := (Z.top_iff i).mp hi
        have he := (C.matches_iff f (C.forward f)).mp (C.forward_matches f)
        rw [← he]
        exact (Z.determination d e).eq_of_eval_eq fun q =>
          (htop e q).trans (C.forward_matches f e q).symm
      | some p =>
        obtain ⟨k, hk, eq⟩ := hproper p
        obtain ⟨k', hk', cls⟩ := (Z.sourceLevi p).onTests d f
        have ke : k' = k := Subtype.ext (funext fun x => (hk' x).trans (hk x).symm)
        have lo := C.constant_term (Z.X.tests.classOf f) p i hi
        rw [cls, ke] at lo
        rw [← lo]
        exact ((Z.lower p i hi).determines d).eq_of_eval_eq fun q =>
          (eq i hi q).trans ((Z.lower p i hi).isTransfer d (C.lower p i hi) k q).symm
    rw [Z.compatibleTests_iff d, same]
    exact (C.equiv (Z.X.tests.classOf f)).property

include C in
theorem source_eq_iff (f k : Z.X.tests.Test) :
    Z.X.tests.classOf f = Z.X.tests.classOf k ↔
      ∀ e q, (Z.main e).rows.row q f = (Z.main e).rows.row q k := by
  rw [← C.equiv.injective.eq_iff, ← (C.matches_iff _ _).mp (C.forward_matches f),
    ← (C.matches_iff _ _).mp (C.forward_matches k), Z.toFamily_eq_iff_top]
  exact forall_congr' fun e => forall_congr' fun q => by
    rw [C.forward_matches f e q, C.forward_matches k e q]

include C in
theorem cuspidal_iff (f : Z.X.tests.Test) (g : Z.AuxiliaryTests)
    (hg : Z.compatibleTests g) (matchTop : Z.matchesTests f g) :
    Z.X.tests.classOf f ∈ (Z.diagram d).cuspidal ↔
      ∀ p i, Z.label i = some p → ∀ q, (Z.Y i).tests.orbital q (g i) = 0 := by
  let t : Z.testFamilies d := ⟨g, (Z.compatibleTests_iff d g).mp hg⟩
  have he := (C.matches_iff f t).mp matchTop
  have hc := C.range.choose_spec.1.inverse_cuspidal (Z.covers d) C.image
    C.sourceGrading C.pieces.1 (Z.toFamily d t)
  change C.equiv.symm (Z.toFamily d t) ∈ _ ↔ _ at hc
  rw [he, LinearEquiv.symm_apply_apply, ← he] at hc
  rw [hc]
  constructor
  · intro h p i hi q
    have hz : (Z.Y i).tests.classOf (g i) = 0 := h p i hi (Nat.zero_le _)
    exact (congrArg ((Z.Y i).tests.eval q) hz).trans (map_zero _)
  · intro h p i hi _
    exact (orbitalQuotient (Z.Y i).tests).2 _ _ fun q => (h p i hi q).trans (map_zero _).symm

end BranchTransfer
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
