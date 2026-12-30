import Langlands.Endoscopy.GenericIntertwining.ChamberCell
import Langlands.Endoscopy.GenericIntertwining.MeasuredAdjacency

/-! # Paired measures and the two Jacquet calculations on a wall -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Whittaker
universe g u v
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K U : Subgroup G} {χ : U →* ℂˣ}

namespace LeviParabolic
variable {M : Subgroup G} [LocallyCompactSpace M] {Q R : LeviParabolic M}
    {π : ℂ → Representation ℂ M V}

/-- Fix the two quotient measures for all three calculations on an edge.
The two Jacquet computations and reflected adjunction can use separate loci. -/
inductive CellCalculations (a : Q.ChamberCell K π U χ) (b : R.ChamberCell K π U χ)
    (J : ∀ z, SameLeviFamily M (π z)) (s t : ℂ) (c d : ℂ → ℂ) (e : ℂ) : Prop where
  | of_exchange [MeasurableSpace M] [BorelSpace M]
      [MeasurableSpace Q.N] [BorelSpace Q.N] [MeasurableSpace R.N] [BorelSpace R.N]
      [MeasurableSpace (WeylQuotient Q.N R.N 1)] [MeasurableSpace (WeylQuotient R.N Q.N 1)]
      {Z X Y : Type g} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
      {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
      {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant]
      {μR : Measure R.N} [SFinite μR] [μR.IsMulLeftInvariant] [μR.IsMulRightInvariant]
      {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
      {ξ : Measure (WeylQuotient Q.N R.N 1)} {ξ' : Measure (WeylQuotient R.N Q.N 1)}
      (r : RadicalExchange K Q R μM μQ μR ν₀ ν ν' ξ ξ')
      (hf : ∃ᶠ z in 𝓝[≠] s, Q.Realizes R (π z) ξ (J z Q R) ∧
        ∃ hs : IsSmooth (π z), a.Calculates b ξ hs (c z) e)
      (hb : ∃ᶠ z in 𝓝[≠] t, R.Realizes Q (π z) ξ' (J z R Q) ∧
        ∃ hs : IsSmooth (π z), b.Calculates a ξ' hs (d z) 1)
      (ha : ∃ y : ℂ, ∃ᶠ z in 𝓝[≠] y, Q.Realizes R (π z) ξ (J z Q R) ∧
        R.Realizes Q (π (-conj z)) ξ' (J (-conj z) R Q))

namespace CellCalculations
variable {a : Q.ChamberCell K π U χ} {b : R.ChamberCell K π U χ}
    {J : ∀ z, SameLeviFamily M (π z)} {s t : ℂ} {c d : ℂ → ℂ} {e : ℂ}
    (h : CellCalculations a b J s t c d e)

include h

theorem paired : ∃ y : ℂ, ∃ᶠ z in 𝓝[≠] y,
    PairedIntegrals K Q R (π z) (π (-conj z)) (J z Q R) (J (-conj z) R Q) := by
  cases h with
  | of_exchange r _ _ ha =>
    obtain ⟨y, hy⟩ := ha
    exact ⟨y, hy.mono fun _ hz => .of_exchange r hz.1 hz.2⟩

theorem forward (Y : R.FlatPicture K π) (hs : s ∈ b.S) :
    ∃ᶠ z in 𝓝[≠] s, c z * b.form z (J z Q R (a.test z)) = e := by
  cases h with
  | of_exchange _ hf _ _ =>
    refine (hf.and_eventually (eventually_nhdsWithin_of_eventually_nhds
      (b.continues.openSet.eventually_mem hs))).mono ?_
    rintro z ⟨⟨hj, hπ, hcalc⟩, hz⟩
    exact a.compare b hπ hj Y hz hcalc

theorem backward (X : Q.FlatPicture K π) (ht : t ∈ a.S) :
    ∃ᶠ z in 𝓝[≠] t, d z * a.form z (J z R Q (b.test z)) = 1 := by
  cases h with
  | of_exchange _ _ hb _ =>
    refine (hb.and_eventually (eventually_nhdsWithin_of_eventually_nhds
      (a.continues.openSet.eventually_mem ht))).mono ?_
    rintro z ⟨⟨hj, hπ, hcalc⟩, hz⟩
    exact b.compare a hπ hj X hz hcalc

end CellCalculations
end LeviParabolic

namespace PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {D P : Parabolic G} {w : Lift D P}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {η : Type*} {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M}
    [LocallyCompactSpace D.M] {π : ℂ → Representation ℂ D.M V}
    {J : ∀ z, SameLeviFamily D.M (π z)}

/-- A pair of compact-cell calculations with the actual forward and dual
words, in a common domain of analytic continuation. -/
structure CellWall (W : x.WeylWeights w d l k ι η) (J : ∀ z, SameLeviFamily D.M (π z))
    (a : Q.ChamberCell K π U χ) (b : R.ChamberCell K π U χ) where
  region : Set ℂ
  inside : region ⊆ a.S ∩ b.S
  connected : IsPreconnected region
  nhds : region ∈ 𝓝 (0 : ℂ)
  s : ℂ
  t : ℂ
  left : s ∈ region
  right : t ∈ region
  word : W.WallWord Q R s
  dual : word.DualWord t
  calculation : LeviParabolic.CellCalculations a b J s t
    (fun z => (word.steps.map fun i => i.coefficient x.oppositeLambda (word.slope * z)).prod)
    (fun z => (dual.steps.map fun i => i.coefficient x.oppositeLambda (-word.slope * z)).prod)
    (W.wallPinning Q R : ℂ)
  generic : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (π z)) ∧
    (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible

namespace CellWall
variable {a : Q.ChamberCell K π U χ} {b : R.ChamberCell K π U χ} (C : W.CellWall J a b)
    {X : Q.FlatPicture K π} {Y : R.FlatPicture K π}

include C in
theorem forward (X : Q.FlatPicture K π) (Y : R.FlatPicture K π) : ∃ᶠ z in 𝓝[≠] C.s,
    ((W.wallScale Q R : ℂ) * W.wallGamma W.constants.conventions Q R z) *
      b.form z (J z Q R (X.fiber z a.unit.vector)) = a.form z (X.fiber z a.unit.vector) := by
  have h := C.inside C.left
  refine (((C.calculation.forward Y h.2).and_eventually C.word.product).and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (a.continues.openSet.eventually_mem h.1))).mono ?_
  rintro z ⟨⟨hz, he⟩, ha⟩
  rw [a.fiber, a.one ha]
  rw [he, W.conjugateGamma_eq, mul_assoc, W.scaledGamma_wallScale] at hz
  apply mul_left_cancel₀ (W.wallPinning Q R).ne_zero
  rwa [mul_one]

include C in
theorem backward (X : Q.FlatPicture K π) (Y : R.FlatPicture K π)
    (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β)))) :
    ∃ᶠ z in 𝓝[≠] C.t, ((↑(W.wallScale Q R)⁻¹ : ℂ) *
      W.wallGamma W.constants.conventions.opposite R Q z) *
      a.form z (J z R Q (Y.fiber z b.unit.vector)) = b.form z (Y.fiber z b.unit.vector) := by
  have hm := C.inside C.right
  refine (((C.calculation.backward X hm.1).and_eventually (C.dual.product h hd)).and_eventually
    (eventually_nhdsWithin_of_eventually_nhds (b.continues.openSet.eventually_mem hm.2))).mono ?_
  rintro z ⟨⟨hz, he⟩, hb⟩
  rw [b.fiber, b.one hb]
  rwa [he] at hz

def tests (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))
    (hx : X.RegularAction) (hy : Y.RegularAction)
    (hm : Q.MeromorphicEntry R K π (fun z => J z Q R))
    (hn : R.MeromorphicEntry Q K π (fun z => J z R Q)) : W.GammaTests K π J Q R where
  u := a.form
  v := b.form
  scale := W.wallScale Q R
  S := C.region
  T := C.region
  left := C.nhds
  right := C.nhds
  connected := C.connected
  reverseConnected := C.connected
  source _ hz := a.analytic (C.inside (hz.elim id id)).1
  target _ hz := b.analytic (C.inside (hz.elim id id)).2
  forward := (a.unit.relation hx hm (mem_of_mem_nhds C.nhds) C.connected
    (fun _ h => a.analytic (C.inside h).1) (fun _ h => b.analytic (C.inside h).2)
    (fun z _ => analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ z))
    (Eventually.frequently (Eventually.of_forall fun z => ⟨(a.Ω z).property, (b.Ω z).property⟩))
    ⟨C.s, C.left, C.forward X Y⟩).test
  backward := (b.unit.relation hy hn (mem_of_mem_nhds C.nhds) C.connected
    (fun _ h => b.analytic (C.inside h).2) (fun _ h => a.analytic (C.inside h).1)
    (fun z _ => analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ z))
    (Eventually.frequently (Eventually.of_forall fun z => ⟨(b.Ω z).property, (a.Ω z).property⟩))
    ⟨C.t, C.right, C.backward X Y h hd⟩).test
  nonzero := ⟨a.unit.vector, a.unit.unit.trans_ne one_ne_zero⟩
  generic := C.generic

end CellWall
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
