import Langlands.Endoscopy.SimultaneousTransfer.TransitionAlignment
import Langlands.Endoscopy.SimultaneousTransfer.TransitionNormalization

/-! # Composition of auxiliary transitions normalized by matching pairs -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme TransitionCharacter
open scoped PointInstances
open private LeviMatching.PairAction.cancelRatio
  from Langlands.Endoscopy.SimultaneousTransfer.PairAction

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
  {R : Type w} [Group R] {A : LocalMatching X Y}

/-- A group of changes of the source and target charts with compatible
characters of the ordinary fiber products. The comparison of cycles is
required separately for each element. -/
structure TransitionAction (R : Type w) [Group R] (A : LocalMatching X Y) where
  source : R → ChartIso X.α X.α
  chart : R → ChartIso Y.θ Y.θ
  scalar : R →* ℂˣ
  source_mul : ∀ g h x, (source (g * h)).map x = (source g).map ((source h).map x)
  chart_mul : ∀ g h x, (chart (g * h)).map x = (chart g).map ((chart h).map x)
  align : ∀ g, (source g).Aligns (chart g) A.N A.N
  volumes : ∀ g, (chart g).Volumes Y.S Y.S
  character : ∀ g, TransitionCharacter Y.S Y.S (chart g)
  kernel : ∀ g, (character g).JointKernel
  compare : ∀ g, (character g).Compares A.A A.A (source g).mapEquiv
  compose : ∀ g h (p q r : rationalPoints Y.J)
    (hpq : (p, q) ∈ (chart h).fiberGroup Y.E Y.E)
    (hqr : (q, r) ∈ (chart g).fiberGroup Y.E Y.E)
    (hpr : (p, r) ∈ (chart (g * h)).fiberGroup Y.E Y.E),
    (character (g * h)).χ ⟨_, hpr⟩ = (character g).χ ⟨_, hqr⟩ * (character h).χ ⟨_, hpq⟩

namespace TransitionAction
variable (D : TransitionAction R A)

local notation "Pair" => A.N.Pairs Y.E
local notation "P" => rationalPoints Y.J

abbrev Moves (g : R) (x y : Pair) := Carries (D.chart g) (D.source g).mapEquiv x y

/-- Every matching pair admits an image under each chart change. -/
theorem exists_image (g : R) (x : Pair) : ∃ y, D.Moves g x y := by
  have hx : A.N.Strong (Y.E.project x.val.1.val) := x.property.1
  obtain ⟨q, hq⟩ := Y.E.project_surjective ((D.chart g).map (Y.E.project x.val.1.val))
  have hq' : A.N.Strong (Y.E.project q) := hq.symm ▸ ((D.align g).strong _).mp hx
  let y : Regular Y.φ := ⟨q, Y.E.regular_of_strong A.N hq'⟩
  have hp : (D.chart g).paired Y.E Y.E x.val.1 y :=
    ⟨hq.symm, A.N.target_regular Y.E.downstairs.isConnectedReductive hx⟩
  exact ⟨⟨(y, (D.source g).map x.val.2), ((D.align g).locus hp _).mp x.property⟩, hp, rfl⟩

private theorem trans {g h : R} {x y z : Pair} (xy : D.Moves h x y) (yz : D.Moves g y z) :
    D.Moves (g * h) x z := by
  refine ⟨⟨?_, xy.1.2⟩, ?_⟩
  · rw [D.chart_mul, xy.1.1, yz.1.1]
  · exact (D.source_mul g h _).trans ((congrArg (D.source g).map xy.2).trans yz.2)

private theorem exists_value (g : R) :
    ∃ (o : (D.chart g).fiber Y.E Y.E) (c : ℂˣ), ∀ x y, D.Moves g x y →
      A.A.Δ y = ((D.character g).transition o c).weight x.val.1.val y.val.1.val *
        D.scalar g * A.A.Δ x := by
  obtain ⟨o, c, anchor⟩ := (D.character g).exists_anchor A.A A.A (D.source g).mapEquiv (D.scalar g)
  refine ⟨o, c, ?_⟩
  intro x y xy
  obtain ⟨r, z, rz, hz⟩ := anchor ⟨x, y, xy⟩
  have h := (D.compare g).ratio o c x y xy r z rz
  rw [← A.A.ratio, ← A.A.ratio, hz] at h
  exact mul_right_cancel (h.trans (LeviMatching.PairAction.cancelRatio _ _ _ _ _))

/-- The aligned transition obtained by choosing its value on one matching pair. -/
def symmetry (g : R) : Symmetry Y where
  C := (D.character g).transition (D.exists_value g).choose (D.exists_value g).choose_spec.choose
  I := D.chart g
  aligned := (D.kernel g).aligned (D.volumes g) _ _

theorem factor {g : R} {x y : Pair} (xy : D.Moves g x y) :
    A.A.Δ y = (D.symmetry g).C.weight x.val.1.val y.val.1.val * D.scalar g * A.A.Δ x :=
  (D.exists_value g).choose_spec.choose_spec x y xy

private theorem weight {g : R} {p q r z : P}
    (hp : (p, q) ∈ (D.chart g).fiber Y.E Y.E) (hr : (r, z) ∈ (D.chart g).fiber Y.E Y.E) :
    (D.symmetry g).C.weight p q = (D.character g).χ (ChartIso.displacement hp hr) *
      (D.symmetry g).C.weight r z :=
  (D.character g).weight_mul (D.exists_value g).choose (D.exists_value g).choose_spec.choose hp hr

private theorem weight_chain {g h : R} {x y z : Pair} (xy : D.Moves h x y) (yz : D.Moves g y z) :
    (D.symmetry (g * h)).C.weight x.val.1.val z.val.1.val =
      (D.symmetry g).C.weight y.val.1.val z.val.1.val *
      (D.symmetry h).C.weight x.val.1.val y.val.1.val := by
  have e := (D.factor (D.trans xy yz)).symm.trans (D.factor yz)
  rw [D.factor xy, map_mul] at e
  apply mul_right_cancel (b := D.scalar g * D.scalar h)
  apply mul_right_cancel (b := A.A.Δ x)
  exact e.trans (by ac_rfl)

/-- The multiplier identity holds on all simultaneous lifts, even away
from the matching locus. -/
theorem weight_mul (matched : Nonempty (A.N.Pairs Y.E)) (g h : R) {p q r : P}
    (hpq : (p, q) ∈ (D.chart h).fiber Y.E Y.E) (hqr : (q, r) ∈ (D.chart g).fiber Y.E Y.E) :
    (D.symmetry (g * h)).C.weight p r =
      (D.symmetry g).C.weight q r * (D.symmetry h).C.weight p q := by
  obtain ⟨x⟩ := matched
  obtain ⟨y, xy⟩ := D.exists_image h x
  obtain ⟨z, yz⟩ := D.exists_image g y
  have xz := D.trans xy yz
  have hpr : (p, r) ∈ (D.chart (g * h)).fiber Y.E Y.E := by
    change (D.chart h).map (Y.E.project p) = Y.E.project q at hpq
    change (D.chart (g * h)).map (Y.E.project p) = Y.E.project r
    rw [D.chart_mul, hpq]
    exact hqr
  have hc := D.compose g h (p * x.val.1.val⁻¹) (q * y.val.1.val⁻¹) (r * z.val.1.val⁻¹)
    (ChartIso.displacement hpq xy.lift).property (ChartIso.displacement hqr yz.lift).property
    (ChartIso.displacement hpr xz.lift).property
  rw [D.weight hpr xz.lift, D.weight hqr yz.lift, D.weight hpq xy.lift, D.weight_chain xy yz]
  change (D.character (g * h)).χ (ChartIso.displacement hpr xz.lift) =
    (D.character g).χ (ChartIso.displacement hqr yz.lift) *
    (D.character h).χ (ChartIso.displacement hpq xy.lift) at hc
  rw [hc]
  ac_rfl

theorem tests_mul (matched : Nonempty (A.N.Pairs Y.E)) (g h : R) (f : Y.E.testSpace Y.S.χ) :
    (D.symmetry (g * h)).C.tests f =
      (D.symmetry g).C.tests ((D.symmetry h).C.tests f) := by
  apply Subtype.ext
  funext r
  obtain ⟨q, hqr⟩ := (D.symmetry g).C.exists_lift r
  obtain ⟨p, hpq⟩ := (D.symmetry h).C.exists_lift q
  have hpr : (D.symmetry (g * h)).C.base (Y.E.project p) = Y.E.project r := by
    change (D.chart h).map (Y.E.project p) = Y.E.project q at hpq
    change (D.chart (g * h)).map (Y.E.project p) = Y.E.project r
    rw [D.chart_mul, hpq]
    exact hqr
  rw [Transition.tests_apply _ _ hpr, Transition.tests_apply _ _ hqr,
    Transition.tests_apply _ _ hpq, D.weight_mul matched g h hpq hqr, Units.val_mul, mul_assoc]

theorem tests_one (matched : Nonempty (A.N.Pairs Y.E)) (f : Y.E.testSpace Y.S.χ) :
    (D.symmetry 1).C.tests f = f := by
  apply (D.symmetry 1).C.testEquiv.injective
  change (D.symmetry 1).C.tests ((D.symmetry 1).C.tests f) = (D.symmetry 1).C.tests f
  rw [← D.tests_mul matched, one_mul]

/-- The linear action before descent to stable classes. -/
def testAction (matched : Nonempty Pair) : R →* (Y.E.testSpace Y.S.χ ≃ₗ[ℂ] Y.E.testSpace Y.S.χ) where
  toFun g := (D.symmetry g).C.testEquiv
  map_one' := LinearEquiv.ext (D.tests_one matched)
  map_mul' g h := LinearEquiv.ext (D.tests_mul matched g h)

/-- The resulting symmetry group already satisfies the action laws on tests. -/
def symmetries (matched : Nonempty Pair) : Symmetries Y where
  members := Set.range D.symmetry
  one := ⟨_, ⟨1, rfl⟩, fun f => congrArg Y.tests.classOf (D.tests_one matched f)⟩
  mul := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨_, ⟨g * h, rfl⟩, fun f => congrArg Y.tests.classOf (D.tests_mul matched g h f)⟩
  inv := by
    rintro _ ⟨g, rfl⟩
    refine ⟨_, ⟨g⁻¹, rfl⟩, fun f => congrArg Y.tests.classOf ?_⟩
    rw [← D.tests_mul matched, mul_inv_cancel, D.tests_one matched]

private theorem ratio {g : R} {x y r z : Pair} (xy : D.Moves g x y) (rz : D.Moves g r z) :
    A.A.relative.relative y z = (D.symmetry g).C.weight x.val.1.val y.val.1.val *
      ((D.symmetry g).C.weight r.val.1.val z.val.1.val)⁻¹ * A.A.relative.relative x r :=
  (D.compare g).ratio (D.exists_value g).choose (D.exists_value g).choose_spec.choose x y xy r z rz

/-- At fixed source the constructed symmetry satisfies the top row comparison. -/
theorem normalization {g : R} (hs : D.source g = ChartIso.refl X.α) (ht : D.scalar g = 1) :
    Transition.Normalization A.A A.A (D.symmetry g).C (D.symmetry g).I := by
  have ha := D.align g
  rw [hs] at ha
  have carries {x y : Pair} (h : Transition.Linked (D.chart g) x y) : D.Moves g x y := by
    refine ⟨h.1, ?_⟩
    rw [hs, ChartIso.mapEquiv_apply, ChartIso.refl_map, h.2]
  refine Transition.normalization_of_aligned ha
    (fun _ _ xy _ _ rz => D.ratio (carries xy) (carries rz)) ?_
  rintro ⟨x, y, xy⟩
  exact ⟨x, y, xy, by simpa only [ht, mul_one] using D.factor (carries xy)⟩

/-- For the action of a source normalizer, use the same symmetry and the
inverse source character in the comparison of Levi factors. -/
theorem pairAction {X₀ : SourceSpace F} {Y₀ : StableSpace F} {L : SourceLevi X₀ X}
    {W : TargetLevi Y₀ Y} {A₀ : LocalMatching X₀ Y₀} {g : R} {n : L.rationalNormalizer}
    (f : LeviMatching.Forward L.L W.W.down A₀.N A.N)
    (hs : D.source g = L.normalizerIso n) (ht : D.scalar g = (X₀.D.ω n.val)⁻¹) :
    LeviMatching.PairAction L.L W.W (N := A₀.N) (D := X₀.D) A.A
      (D.symmetry g).C (D.symmetry g).I n.val (L.normalizerIso n).mapEquiv := by
  have ha := D.align g
  rw [hs] at ha
  have carries {x y : Pair}
      (h : LeviMatching.Moves (D.chart g) (L.normalizerIso n).mapEquiv x y) : D.Moves g x y :=
    ⟨h.1, by rw [hs]; exact h.2⟩
  refine LeviMatching.pairAction_of_aligned_normalizer f ha
    (fun _ _ xy _ _ rz => D.ratio (carries xy) (carries rz)) ?_
  rintro ⟨x, y, xy⟩
  exact ⟨x, y, xy, by rw [← ht]; exact D.factor (carries xy)⟩

end TransitionAction
end Langlands.Endoscopy.SimultaneousTransfer
