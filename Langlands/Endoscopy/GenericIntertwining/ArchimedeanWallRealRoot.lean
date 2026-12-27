import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallUnitCoordinate
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIrreducibleContinuation
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # The split real one-dimensional wall for the standard additive character -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open Langlands.LocalFactor.Archimedean ArchimedeanFactors Wall Wall.RealKernel
open WeylLift
open _root_.MeasureTheory _root_.MeasureTheory.Measure WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

namespace Wall

/-- Algebraic and parameter data for a real split root, with the two chosen basis vectors
specified at parameter one. The character is evaluated at the central element of SL₂. -/
structure RealRootData (w : WeylLift P Q) (B : RootBases S) (a : WeylLift S P)
    (b : WeylLift S Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (D : WallSpectrum) (H : P.splitPart) where
  grade : ℕ+
  χ : RealCharacterData
  radial : χ.exponent = 0
  spectrum : D = signSpectrum grade χ radial
  ι : SL2.G ℝ →ₜ* G
  root : RootMap w ((grade.val : ℝ) • H) ι
  lower : UnitCoordinate w (B.inversionBasis b w) (ι (sl2Lower 1))
  upper : UnitCoordinate w.inverseLift (B.inversionBasis a w.inverseLift) (ι (sl2Upper (-1)))
  central : ∃ m : P.zeroLeviSubgroup, ι (sl2Diag (-1 : ℝˣ)) = m ∧
    ∀ v, σ.action m v = (χ.character (-1) : ℂ) • v

namespace RealRootData

variable (c : RealRootData w B a b σ D H)

theorem halfTurn : c.root.rotation.HalfTurn σ c.χ.parity := by
  obtain ⟨m, hm, hσ⟩ := c.central
  apply c.root.halfTurn m hm
  intro x
  rw [hσ, c.χ.character_eq]
  simp [c.radial]

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem laws (B : RootBases S) (b : WeylLift S Q) (w : WeylLift P Q)
    [MeasurableSpace w.domain] [BorelSpace w.domain] :
    w.MeasureLaw (B.rootVolume 1 b w) ∧ IsFiniteMeasureOnCompacts (B.rootVolume 1 b w) := by
  rw [RootBases.rootVolume, one_pow, one_smul]
  exact ⟨w.measureLaw_expDomain _, w.finite_map_expDomain _⟩

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  {α : Module.Dual ℝ P.splitPart}

include c in
set_option maxHeartbeats 1400000 in
theorem tests (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    HasLineTests w σ (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) D H := by
  obtain ⟨L,T,j,j',hT⟩ := exists_refinements c.root.rep hd hn hl
  have hs : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (((c.grade.val : ℝ) • H : P.splitPart) : 𝔸) := by
    intro X
    rw [Submodule.coe_smul_of_tower, Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr c.grade.pos.ne'))]
    exact hT X
  obtain ⟨hμ, fμ⟩ := laws B b w
  obtain ⟨hη, fη⟩ := laws B a w.inverseLift
  have hm := c.root.measured_rootVolume B a b c.lower c.upper
  obtain ⟨hp, hq⟩ := c.root.rho j j' hs hm.target_eq hη
  simp only [Module.finrank_self, Nat.cast_one] at hp hq
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  let A := w.continuationOfIrreducible hi hu hμ w.hasOppositeRepresentatives
  let C := w.inverseLift.continuationOfIrreducible (w.act_isIrreducible hi)
    (fun g => hu (w.levi g)) hη w.inverseLift.hasOppositeRepresentatives
  have source := c.root.source hp
  have target := c.root.target hq
  rw [hm.source_eq] at source
  rw [hm.target_eq] at target
  rw [c.spectrum]
  exact CotangentChart.signTests c.grade c.χ c.radial source target A C c.root.rep c.halfTurn hu ha

include c in
set_option maxHeartbeats 1000000 in
theorem normalize (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (ha : a.rep = 1) (hb : b.rep = 1) (hc : B.CartanPaired) :
    HasNormalization w σ (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) D H hu := by
  obtain ⟨L,T,j,j',hT⟩ := exists_refinements c.root.rep hd hn hl
  have hH : H ≠ 0 := by
    intro h
    obtain ⟨β, hβ⟩ := hn
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (hl β hβ)
    have he : α = 0 := by
      ext Y
      rw [← hd Y, h, Submodule.coe_zero]
      simp [traceForm]
    exact hβ.1.1.1 (by rw [← hx, he, smul_zero])
  exact B.normalize_of_tests 1 a b j j' c.root.rep one_ne_zero ha hb hc hu
    (P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu) hH hT hd hl (c.tests hi hu hd hn hl)

end RealRootData
end Wall

namespace RootSpectrum

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {E : RootSpectrum S}

/-- The rank-one input for every oriented adjacent chamber pair of the indicated spectrum. -/
def RealRoots (E : RootSpectrum S) (B : RootBases S)
    (τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) : Prop :=
  ∀ X Y : S.splitPart, ∀ α ∈ (labeling S).pos (chamber X),
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    let i := chamber X
    let j := chamber Y
    Nonempty (RealRootData (i.lift.ratio j.lift) B i.lift j.lift (i.lift.act τ)
      (E.blocks α) (E.axisAt i α))

theorem RealRoots.wallTests (h : E.RealRoots B τ) (ht : E.TraceAxes)
    (hi : τ.IsIrreducible) (hu : τ.IsUnitary) : E.WallTests B 1 τ := by
  intro X Y α ha hw he
  obtain ⟨c⟩ := h X Y α ha hw he
  let i := chamber X
  let j := chamber Y
  obtain ⟨δ, hd, hl⟩ := E.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hn : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  exact c.tests (i.lift.act_isIrreducible hi) (i.lift.act_unitary hu) hd
    (inversions_nonempty (i := i) (j := j) ha hn) hl

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
