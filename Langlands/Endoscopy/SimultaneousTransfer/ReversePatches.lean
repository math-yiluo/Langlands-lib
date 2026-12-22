import Langlands.Endoscopy.SimultaneousTransfer.ChartCriterion

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart

open Langlands.GroupScheme
open scoped PointInstances

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T) (R : RowLaws.{u})
  (top : Z.TopExists)

/-- Only parameters in this closed set can occur as limits of contributing
regular rows on a cuspidal target. -/
def essentialClosure : Set T :=
  closure {t | ∃ j : Z.RowIndex, Z.stableEssential j.1 j.2.val ∧
    C.target j.1 ((Z.upper j.1).E.project j.2.val.val) = t}

/-- Supply regular sections at a regular parameter, or the centralizer
calculation and its comparison of rows at a singular parameter. -/
def ReversePatches : Prop :=
  ∀ a : C.locus, a.val ∈ C.essentialClosure →
    (∃ P : RegularRegion C R.toDescentLaws, a.val ∈ P.parameters) ∨
      ∃ P : RegularRegion C R.toDescentLaws,
        ∃ L : OrbitalDescent (R := R) P top, Nonempty (L.Rows a)

variable {C R top} {a : C.locus}

private theorem regular_match (compat : Z.Compatible) (top : Z.TopExists)
    (P : RegularRegion C R.toDescentLaws) (ha : a.val ∈ P.parameters)
    (y : (Z.diagram R.toDescentLaws).Elliptic) (hy : y ∈ (Z.diagram R.toDescentLaws).cuspidalTarget) :
    ∃ x ∈ (Z.diagram R.toDescentLaws).cuspidal, ∀ᶠ t in 𝓝 a.val,
      ∀ k : Z.RowIndex, C.value R.toDescentLaws k = t →
        (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) k
          (Z.transfer R.toDescentLaws top x) =
        (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) k y := by
  obtain ⟨S⟩ := P.sections a.val ha
  let D := Z.diagram R.toDescentLaws
  let m := Z.rows R.toDescentLaws
  have I : RegularLaws.{u} := ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩
  obtain ⟨f, hf, val⟩ := S.block.prescribe I P.regular P.isOpen S.inside
    (fun j => D.regularEval m j.val y)
  refine ⟨Z.X.tests.classOf f, P.cusp (P.of_regular f hf), S.agree _ y
    (Z.transfer_fixed R compat top _) (fun e => (hy e (Set.mem_univ _)).2) ?_⟩
  exact fun j => (Z.transfers R.toDescentLaws top j.val.1 f j.val.2).trans (val j)

theorem ReversePatches.match_near [T2Space T] [ZeroDimensionalSpace T]
    (h : C.ReversePatches R top) (compat : Z.Compatible)
    (y : (Z.diagram R.toDescentLaws).Elliptic) (hy : y ∈ (Z.diagram R.toDescentLaws).cuspidalTarget)
    (a : C.locus) :
    ∃ x ∈ (Z.diagram R.toDescentLaws).cuspidal, ∀ᶠ t in 𝓝 a.val, t ∈ C.locus →
      ∀ j, C.value R.toDescentLaws j = t →
        (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) j
          (Z.transfer R.toDescentLaws top x) =
        (Z.diagram R.toDescentLaws).regularEval (Z.rows R.toDescentLaws) j y := by
  by_cases ha : a.val ∈ C.essentialClosure
  · rcases h a ha with ⟨P, hp⟩ | ⟨P, L, ⟨U⟩⟩
    · obtain ⟨x, hx, he⟩ := regular_match (R := R) (a := a) compat top P hp y hy
      exact ⟨x, hx, he.mono fun _ ht _ => ht⟩
    · have I : RegularLaws.{u} := ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩
      obtain ⟨x, hx⟩ := (L.toFourier I compat).solve y hy
      exact ⟨x.val, (L.toFourier I compat).cusp x.property,
        (U.toCover I compat).detect y hy x hx⟩
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    have hv : C.essentialClosureᶜ ∈ 𝓝 a.val := isClosed_closure.isOpen_compl.mem_nhds ha
    filter_upwards [hv] with t ht
    intro _ j hj
    rw [map_zero]
    change (Z.upper j.1).tests.eval j.2.val 0 = (Z.upper j.1).tests.eval j.2.val (y j.1)
    rw [map_zero]
    exact (not_ne_iff.mp fun ne => ht (subset_closure
      ⟨j, Z.stableEssential_of_ne R.toDescentLaws hy _ _ ne, hj⟩)).symm

theorem ReversePatches.germs [T2Space T] [ZeroDimensionalSpace T]
    (h : C.ReversePatches R top) (compat : Z.Compatible) : C.Germs R.toDescentLaws := by
  intro y hy a
  obtain ⟨x, hx, he⟩ := h.match_near compat y hy a
  obtain ⟨V, hv, ho, ha⟩ := mem_nhds_iff.mp he
  obtain ⟨f, hf⟩ := Z.X.tests.kernel.mkQ_surjective x
  change Z.X.tests.classOf f = x at hf
  subst x
  exact ⟨V, ha, ho, f, fun p q _ => (Z.cuspidal_iff _ _).mp hx p q,
    fun j hl hj => (Z.transfers R.toDescentLaws top j.1 f j.2).symm.trans (hv hj hl j rfl)⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
