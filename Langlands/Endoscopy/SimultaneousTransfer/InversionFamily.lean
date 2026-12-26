import Langlands.Endoscopy.SimultaneousTransfer.InversionMatching
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof
import Langlands.Endoscopy.SimultaneousTransfer.LocalImage

/-! # The local family of inversion endoscopic data -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.SimultaneousTransfer
open LocalClassField Weil.Local MeasureTheory HarmonicAnalysis Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace PointTarget
universe u
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The identity change of the trivial auxiliary datum with multiplier one. -/
def change : Transition (stable F) (stable F) where
  base := Homeomorph.refl _
  weight _ _ := 1
  first _ _ _ _ := (one_mul _).symm
  second _ _ _ _ := by change (1 : ℂˣ) = 1⁻¹ * 1; simp
  locally _ _ _ := ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.mem_univ _,
    Set.mem_univ _, fun _ _ _ _ _ => rfl⟩

/-- The identity comparison preserves the point and its two Haar measures. -/
def symmetry : Symmetry (space F) where
  C := change F
  I := {
    group := Iso.refl _
    offset := 1
    transports := by rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id,
      Iso.refl_hom, Category.comp_id, Category.id_comp] }
  aligned := by
    refine ⟨fun _ => Subsingleton.elim (α := rationalPoints (group F)) _ _, ?_, ?_, ?_,
      fun _ _ _ _ => ⟨Subsingleton.elim (α := rationalPoints (group F)) _ _, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
    · have h (e : rationalPoints (group F) ≃ₜ* rationalPoints (group F)) :
          MeasurePreserving e (stable F).dg (stable F).dg := by
        rw [show e = ContinuousMulEquiv.refl _ from ContinuousMulEquiv.ext
          (fun _ => Subsingleton.elim (α := rationalPoints (group F)) _ _)]
        exact MeasurePreserving.id _
      exact h _
    · intro p q _
      obtain rfl : p = q := Subtype.ext (Subsingleton.elim (α := rationalPoints (group F)) _ _)
      exact ⟨ContinuousMulEquiv.refl _, fun _ => Subsingleton.elim (α := rationalPoints (group F)) _ _, MeasurePreserving.id _⟩
    · intro x
      exact congrArg (sqrtDiscriminant (twist F)) (Subsingleton.elim (α := rationalPoints (group F)) _ _)

theorem change_tests (f : (extension F).testSpace (stable F).χ) :
    (symmetry F).C.tests f = f := by
  apply Subtype.ext
  funext p
  rw [Transition.tests_apply _ _ (p := p) (Subsingleton.elim (α := rationalPoints (group F)) _ _)]
  exact one_mul _

/-- The point carries the identity symmetry as its entire action image. -/
def symmetries : Symmetries (space F) where
  members := {symmetry F}
  one := ⟨_, rfl, fun f => congrArg _ (change_tests F f)⟩
  mul := by
    rintro _ rfl _ rfl
    exact ⟨_, rfl, fun f => by rw [change_tests F f, change_tests F f]⟩
  inv := by
    rintro _ rfl
    exact ⟨_, rfl, fun f => by rw [change_tests F, change_tests F]⟩

theorem symmetries_group [CharZero F] (d : DescentLaws.{u}) : (symmetries F).group d = ⊥ := by
  apply bot_unique
  rintro e ⟨c, hc, rfl⟩
  obtain rfl : c = symmetry F := hc
  apply Subgroup.mem_bot.mpr
  ext x
  obtain ⟨f, rfl⟩ := (space F).tests.kernel.mkQ_surjective x
  exact ((symmetry F).onTests d f).trans (congrArg _ (change_tests F f))

end PointTarget

namespace Inversion
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
variable [MeasurableSpace F.Carrierˣ] [BorelSpace F.Carrierˣ] (dg : Measure F.Carrierˣ)
  [dg.IsHaarMeasure]

/-- The quadratic graph family for the inversion twist, with its auxiliary point tests. -/
def family : LocalFamily.{0,0} F.Carrier where
  X := sourceSpace dg
  Proper := Empty
  M i := nomatch i
  sourceLevi i := nomatch i
  Ell := Graph (localWeilGroup F)
  Plus := Graph (localWeilGroup F)
  finiteEll := finiteGraphs F
  finitePlus := finiteGraphs F
  top := Function.Embedding.refl _
  Y _ := PointTarget.space F.Carrier
  sym _ := PointTarget.symmetries F.Carrier
  Relevant _ := Empty
  pair _ i := nomatch i
  targetLevi _ i := nomatch i
  Irrelevant _ := Empty
  auxiliary _ i := nomatch i
  other _ i := nomatch i
  covered i := Or.inl ⟨i, rfl⟩
  label _ := none
  top_iff i := ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
  proper _ i := nomatch i
  main H := graphMatching F H dg
  lower i := nomatch i

theorem compatible : (family F dg).Compatible := by
  refine ⟨?_, fun _ i => Empty.elim i, fun _ i => Empty.elim i, fun _ i => Empty.elim i⟩
  intro H c hc
  obtain rfl : c = PointTarget.symmetry F.Carrier := hc
  have same : ∀ x y, Transition.Linked (PointTarget.symmetry F.Carrier).I
      (N := (graphMatching F H dg).N) (n := (graphMatching F H dg).N)
      (E := PointTarget.extension F.Carrier) (B := PointTarget.extension F.Carrier) x y → x = y := by
    intro x y h
    exact Subtype.ext (Prod.ext (Subtype.ext (Subsingleton.elim (α := rationalPoints (PointTarget.group F.Carrier)) _ _)) h.2)
  refine ⟨rfl, fun _ _ _ _ => norm_strong _ _, ?_, ?_, ?_⟩
  · intro a b _ _
    rw [show a = b from Subtype.ext (Subsingleton.elim (α := rationalPoints (PointTarget.group F.Carrier)) _ _)]
  · intro x y h r z k
    obtain rfl := same x y h
    obtain rfl := same r z k
    exact (show (1 : ℂˣ) * 1⁻¹ * _ = _ by simp).symm
  · rintro ⟨x, y, h⟩
    obtain rfl := same x y h
    exact ⟨x, x, h, (one_mul _).symm⟩

local notation "d" => normDensity.laws.toDescentLaws

abbrev familyDiagram := (family F dg).diagram d
abbrev familyRows := (family F dg).rows d

/-- Transport the graph transform to genuine stable classes of auxiliary tests. -/
def familyTransform : (familyDiagram F dg).source.Q ≃ₗ[ℂ] (familyDiagram F dg).Elliptic :=
  (graphTransform F dg).trans (LinearEquiv.piCongrRight (fun _ : Graph (localWeilGroup F) =>
    pointEquiv.symm.trans (PointTarget.evaluate F.Carrier).symm))

theorem family_transfers :
    (familyDiagram F dg).Transfers (familyRows F dg) (familyTransform F dg).toLinearMap := by
  intro H f δ
  have he : (δ.val : Regular (PointTarget.twist F.Carrier)) = PointTarget.regular F.Carrier :=
    Subtype.ext (Subsingleton.elim (α := rationalPoints (PointTarget.group F.Carrier)) _ _)
  change (PointTarget.space F.Carrier).tests.eval δ.val
    ((PointTarget.evaluate F.Carrier).symm (pointEquiv.symm
      (graphTransform F dg ((rationalTests dg).classOf f) H))) =
    (graphMatching F H dg).rows.row δ f
  rw [he, graphMatching_row]
  have hp (z : point.Q) : pointEquiv.symm z = point.eval () z := by
    obtain ⟨c, rfl⟩ := pointEquiv.surjective z
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact ((PointTarget.evaluate F.Carrier).apply_symm_apply _).trans
    ((hp _).trans (graph_transfers F dg H f ⟨(), Set.mem_univ _⟩))

/-- Representatives in the actual auxiliary test space realize each matching row. -/
theorem family_top : (family F dg).TopExists := by
  intro H f
  obtain ⟨g, hg⟩ := (PointTarget.space F.Carrier).tests.kernel.mkQ_surjective
    (familyTransform F dg ((rationalTests dg).classOf f) H)
  refine ⟨g, fun δ => ?_⟩
  exact (congrArg ((PointTarget.space F.Carrier).tests.eval δ.val) hg).trans
    (family_transfers F dg H f δ)

theorem family_transfer_eq :
    (family F dg).transfer d (family_top F dg) = (familyTransform F dg).toLinearMap :=
  ((family F dg).unique d (family_top F dg) _ (family_transfers F dg)).symm

/-- A single Schwartz–Bruhat test realizes arbitrary auxiliary tests in all rows at once. -/
theorem family_prescribe
    (g : Graph (localWeilGroup F) → (PointTarget.space F.Carrier).tests.Test) :
    ∃ f : SchwartzBruhat (rationalPoints (torus F.Carrier)),
      ∀ H (δ : (graphMatching F H dg).rows.regular),
        (PointTarget.space F.Carrier).tests.orbital δ.val (g H) =
          (graphMatching F H dg).rows.row δ f := by
  obtain ⟨x, hx⟩ := (familyTransform F dg).surjective
    (fun H => (PointTarget.space F.Carrier).tests.classOf (g H))
  obtain ⟨f, rfl⟩ := (rationalTests dg).kernel.mkQ_surjective x
  exact ⟨f, fun H δ => (congrArg ((PointTarget.space F.Carrier).tests.eval δ.val)
    (congrFun hx H).symm).trans (family_transfers F dg H f δ)⟩

/-- Every collection of auxiliary stable classes is fixed and satisfies the
simultaneous equations. -/
theorem family_simultaneous : (familyDiagram F dg).simultaneous = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨?_, fun _ i => Empty.elim i, fun _ i => Empty.elim i⟩
  intro i a ha
  change a ∈ (PointTarget.symmetries F.Carrier).group d at ha
  rw [PointTarget.symmetries_group, Subgroup.mem_bot] at ha
  subst a
  rfl

theorem family_projected : (familyDiagram F dg).projected = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⟨x, by rw [family_simultaneous]; trivial⟩, rfl⟩

theorem family_cuspidal :
    (familyDiagram F dg).cuspidal = ⊤ ∧ (familyDiagram F dg).cuspidalTarget = ⊤ := by
  constructor
  · apply top_unique
    intro x _
    rw [Diagram.cuspidal, Submodule.mem_iInf]
    exact fun i => Empty.elim i
  · apply top_unique
    intro x _ H _
    constructor
    · constructor <;> exact (Submodule.mem_iInf _).mpr (fun i => Empty.elim i)
    · intro a ha
      change a ∈ (PointTarget.symmetries F.Carrier).group d at ha
      rw [PointTarget.symmetries_group, Subgroup.mem_bot] at ha
      subst a
      rfl

/-- Simultaneous transfer on the local family of all quadratic graph data. -/
theorem family_transfer : NonarchimedeanStatement (familyDiagram F dg) (familyRows F dg) := by
  refine ⟨(family F dg).transfer d (family_top F dg),
    (family F dg).transfers d (family_top F dg), (family F dg).unique d (family_top F dg), ?_⟩
  rw [family_transfer_eq]
  refine ⟨(familyTransform F dg).injective, ?_, ?_⟩
  · rw [family_projected, LinearMap.range_eq_top.mpr (familyTransform F dg).surjective]
  · rw [(family_cuspidal F dg).1, (family_cuspidal F dg).2, Submodule.map_top,
      LinearMap.range_eq_top.mpr (familyTransform F dg).surjective]

end Inversion
end Langlands.Endoscopy.SimultaneousTransfer
