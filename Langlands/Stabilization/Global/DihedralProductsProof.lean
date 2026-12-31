import Langlands.Stabilization.Global.DihedralProducts
import Langlands.Stabilization.Global.HeckeMultiplicityTrace
import Langlands.Stabilization.Global.HeckeTensorProof
import Langlands.Stabilization.Global.HeckeRamifiedProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Global.JointTensorProof
import Langlands.Analysis.OperatorTraceProof

/-! # Recovering the local tuples from the action on a discrete copy -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe k z

namespace Dihedral.PacketTest
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

private def value (b : Option R.Labels) (h : R.Tests) : ℂ :=
  match b with
  | none => 0
  | some a => R.productTrace a h

private theorem value_injective (sep : R.Separates) (ord : X.D.θ = .refl _)
    {b b' : Option R.Labels} (h : ∀ (g : R.Tests) (u : X.Level S), u.val = R.product.tensor g →
      R.value b g = R.value b' g) : b = b' := by
  have hit (a : R.Labels) : b = some a ↔ b' = some a := by
    choose g hg using fun v => sep v (a v)
    have ht : R.product.TwistPreserves := by
      intro x hx
      rw [ord]
      exact hx
    have hl := ((jointTensor heckeFamilyProduct placeTests R.infinity).2 R.product g).2 ht
    rw [R.level, R.finite] at hl
    have det (o : Option R.Labels) : R.value o g = 1 ↔ o = some a := by
      cases o with
      | none => simp [value]
      | some d =>
        change R.productTrace d g = 1 ↔ some d = some a
        rw [Option.some.injEq]
        by_cases he : d = a
        · subst d
          exact iff_of_true (Finset.prod_eq_one fun v _ => (hg v (a v)).trans (ite_eq_left rfl)) rfl
        · obtain ⟨v, hv⟩ := Function.ne_iff.mp he
          have zero : R.productTrace d g = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ v) ((hg v (d v)).trans (ite_eq_right hv))
          simp [zero, he]
    rw [← det b, ← det b', h g ⟨_, hl⟩ rfl]
  cases b with
  | some a => exact ((hit a).mp rfl).symm
  | none =>
    cases b' with
    | none => rfl
    | some a => exact (hit a).mpr rfl

variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) (t : ℝ) (c : Dihedral.Class X)

private def reads (a : D.parts id t c) (b : Option R.Labels) : Prop :=
  ∀ (h : R.Tests) (u : X.Level S), u.val = R.product.tensor h →
    D.character a.val (includeLevel u) = R.value b h

private theorem reads_unique (sep : R.Separates) {a : D.parts id t c} {b b' : Option R.Labels}
    (h : R.reads D t c a b) (h' : R.reads D t c a b') : b = b' :=
  R.value_injective sep D.ordinary fun g u hu => (h g u hu).symm.trans (h' g u hu)

private theorem reads_iff {l : D.parts id t c → Option R.Labels} :
    R.CopyProducts D t c l ↔ ∀ a, R.reads D t c a (l a) := by
  unfold CopyProducts reads
  refine forall_congr' fun a => ?_
  cases l a <;> exact Iff.rfl

omit [IsAffineHom X.G.X.hom] in
private theorem fixedTrace (hi : HeckeIndividualFactorsStatement.{0,z})
    (hh : HeckeOutsideHaarStatement) (hs : HeckeSphericalTensorStatement.{0,z})
    (hp : HeckePureTensorsStatement.{0,z}) (hX : X.D.X = ⊥) (cal : R.Calibrated)
    (unit : ∀ v j, (R.rep v j).PreservesInner)
    (π : TestAction.{0} (HeckeDiscrete.volume X) (X.D.symmetric R.σ))
    (irr : IsTopologicallyIrreducible π.π) (un : π.PreservesInner)
    (fixed : ∃ x : π.V, x ≠ 0 ∧ π.Fixed R.product.outsideUnits x)
    (spherical : ∃ χ, Langlands.TraceFormula.TwistedDiscrete.HasSphericalCharacter π.algebraic
      R.product.unitSubgroup (awayKernel F X.G R.places) χ ⊤)
    (b : R.Labels) (loc : π.OccursSeparately (fun v => R.rep v (b v))
      (finiteSetInsertion F X.G R.places)) (h : R.Tests) (g : X.D.symmetric R.σ)
    (hg : R.product.Represents h g) : operatorTrace (π.act g) = R.productTrace b h := by
  let P := fun v => R.rep v (b v)
  have occ := hi R.product π P (MulEquiv.refl _) irr un
    (fun v => R.irreducible v (b v)) (fun v => unit v (b v)) fixed loc
  obtain ⟨pure⟩ := hs hh R.product hX π P (ContinuousMulEquiv.refl _) irr un
    (fun v => R.irreducible v (b v)) (fun v => unit v (b v)) spherical occ
  obtain ⟨C, norm⟩ := hp hh R.product hX π P (ContinuousMulEquiv.refl _) 1 pure cal
  have hinv := R.product.represents_invariant hg
  have key := ((heckeTensor operatorTraceBasis operatorTraceBasis operatorTraceLinearity π _ g
    hinv).2.2 P _ _ C 1 h (fun x => by rw [one_mul]; exact congrFun hg.value x)).2.2
  rw [norm, one_mul] at key
  exact key

private theorem traceProducts (hc : HeckeSphericalCopyStatement.{0})
    (hi : HeckeIndividualFactorsStatement.{0,z}) (hh : HeckeOutsideHaarStatement)
    (hs : HeckeSphericalTensorStatement.{0,z}) (hp : HeckePureTensorsStatement.{0,z})
    (cov : D.Covers id t c) (ht : ∀ g, IsTraceClass (D.operator id t c g))
    (hS : X.V ⊆ S) (cal : R.Calibrated) (unit : ∀ v j, (R.rep v j).PreservesInner)
    (a : D.parts id t c) :
    (¬D.Visible S a.val → R.reads D t c a none) ∧
    (D.Visible S a.val → ∀ b : R.Labels, (∀ v, R.Occurs D a.val v (b v)) →
      R.reads D t c a (some b)) := by
  have tr (g : X.D.space) := ((D.fibreTrace id t c g (ht g)).1 a).2.1
  let π := D.copyTestAction a.val R.σ tr
  have irr : D.Realizes a.val R.σ π := D.realizes_copyTestAction a.val R.σ tr
  obtain ⟨un, copyS⟩ := hc D id t c cov a π irr
  have hlevel : X.V ⊆ finitePlacesIn R.places := R.finite.symm ▸ hS
  obtain ⟨fixed, spherical⟩ := copyS R.product R.infinity (fun v _ => congrFun R.level v) hlevel
  have vis : D.Visible S a.val ↔ ∃ x : π.V, x ≠ 0 ∧ π.Fixed R.product.outsideUnits x := by
    rw [R.finite] at fixed
    exact fixed
  have rep (h : R.Tests) (u : X.Level S) (hu : u.val = R.product.tensor h) :
      ∃ g : X.D.symmetric R.σ, R.product.Represents h g ∧
        D.character a.val (includeLevel u) = operatorTrace (π.act g) := by
    obtain ⟨g, hg, -⟩ := (heckeFamilyProduct.{0,0,0} placeTests).1 R.product h
    refine ⟨g, hg, ?_⟩
    rw [irr.2.2 g]
    exact congrArg (D.character a.val) (Subtype.ext (hu.trans hg.value.symm))
  constructor
  · intro inv h u hu
    obtain ⟨g, hg, he⟩ := rep h u hu
    have hinv := R.product.represents_invariant hg
    refine he.trans (((heckeTensor.{0,z} operatorTraceBasis operatorTraceBasis operatorTraceLinearity
      π _ g hinv).2.1 ?_).2)
    exact fun x hx => Classical.byContradiction fun hn => inv (vis.mpr ⟨x, hn, hx⟩)
  · intro hv b loc
    obtain ⟨j, -, hj⟩ := spherical (fixed.mpr (vis.mp hv))
    intro h u hu
    obtain ⟨g, hg, he⟩ := rep h u hu
    exact he.trans (R.fixedTrace hi hh hs hp D.central cal unit π irr.1 un (vis.mp hv) ⟨_, hj⟩
      b loc h g hg)

end Dihedral.PacketTest

/-- Local occurrences and the outside level recover the entire labelling of
single-copy characters. -/
theorem dihedralProducts : DihedralProductsStatement.{k,z} := by
  intro hc hi hh hs hp F _ _ X _ _ D t c cov ht S hS f R cal sep unit localize
  have tr := R.traceProducts D t c hc hi hh hs hp cov ht hS cal unit
  have existsLabel (a : D.parts id t c) : ∃ o, R.reads D t c a o ∧
      (o = none ↔ ¬D.Visible S a.val) ∧
      ∀ b : R.Labels, o = some b ↔ D.Visible S a.val ∧ ∀ v, R.Occurs D a.val v (b v) := by
    by_cases hv : D.Visible S a.val
    · choose b hb using localize a hv
      have tb := (tr a).2 hv b hb
      refine ⟨some b, tb, by simp [hv], fun b' => ⟨?_, ?_⟩⟩
      · intro h
        obtain rfl := Option.some.inj h
        exact ⟨hv, hb⟩
      · exact fun h => R.reads_unique D t c sep tb ((tr a).2 hv b' h.2)
    · exact ⟨none, (tr a).1 hv, by simp [hv], fun b => by simp [hv]⟩
  choose l hl using existsLabel
  have fac : R.CopyProducts D t c l := (R.reads_iff D t c).mpr fun a => (hl a).1
  refine ⟨l, fac, fun l' => ⟨?_, ?_⟩, fun a => (hl a).2⟩
  · intro fac'
    exact funext fun a => R.reads_unique D t c sep ((R.reads_iff D t c).mp fac' a) (hl a).1
  · rintro rfl
    exact fac

end Langlands.Stabilization.Global
