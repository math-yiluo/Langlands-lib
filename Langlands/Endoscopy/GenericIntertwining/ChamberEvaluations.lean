import Langlands.Endoscopy.GenericIntertwining.WallEvaluations

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily RationalWeyl Whittaker

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,v} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

/-- One choice of a functional family and a unit vector per chamber. A pair
of scalar tests on each outward edge uses the actual ordered step products.
The two domains and the two calculation points can depend on the edge. -/
structure ChamberEvaluations (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (ρ : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (ρ z))
    (X : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.FlatPicture K ρ)
    (u : ∀ z, Module.Dual ℂ (D.sections (ρ z)))
    (v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (ρ z))) where
  U : Subgroup G
  χ : U →* ℂˣ
  test : ∀ Q : LeviParabolic D.M, ∀ z, Module.Dual ℂ (Q.toParabolic.sections (ρ z))
  source : test D.toLevi = u
  target : test w.pullback = v
  unit : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.UnitEvaluation K ρ (test Q) U χ
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  overlaps : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) ρ J
  edge : ∀ Q, ∀ hQ : Q ∈ parabolicsWithLevi W.std D.M,
    ∀ R, ∀ hR : R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    ∃ (S T : Set ℂ) (s t : ℂ) (b : W.WallWord Q R s) (r : b.DualWord t),
      s ∈ S ∧ t ∈ T ∧ S ∈ 𝓝 (0 : ℂ) ∧ T ∈ 𝓝 (0 : ℂ) ∧ IsPreconnected S ∧ IsPreconnected T ∧
      (∀ z ∈ S ∪ T, Q.AnalyticTestAt K ρ (test Q) z) ∧
      (∀ z ∈ S ∪ T, R.AnalyticTestAt K ρ (test R) z) ∧
      (∃ᶠ z in 𝓝[≠] (0 : ℂ), test Q z ∈ functionals U χ (Q.toParabolic.ind (ρ z)) ∧
        test R z ∈ functionals U χ (R.toParabolic.ind (ρ z))) ∧
      (∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (ρ z)) ∧
        (Q.toParabolic.ind (ρ z)).IsIrreducible ∧ (R.toParabolic.ind (ρ z)).IsIrreducible) ∧
      WallEvaluations J r (X Q hQ) (X R hR) (unit Q hQ) (unit R hR)

namespace AdjacentData

variable (b : W.AdjacentData K π A q T B)

/-- Chamber models attached to the chosen height functions. -/
theorem pictures (b : W.AdjacentData K π A q T B) (Q : LeviParabolic D.M) (hQ : Q ∈ parabolicsWithLevi W.std D.M) :
    Q.FlatPicture K (W.twists π A q) := (b.height Q hQ).picture π q W.twist

local notation "ρ" => W.twists π A q

def aligned {u : ∀ z, Module.Dual ℂ (D.sections (ρ z))}
    {v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (ρ z))}
    (a : W.ChamberEvaluations K ρ T b.pictures u v) : W.AlignedWalls K ρ T u v where
  test := a.test
  source := a.source
  target := a.target
  chambers := a.chambers
  overlaps := a.overlaps
  edge Q hQ R hR h₁ h₂ := by
    obtain ⟨S, S', s, t, f, r, hs, ht, hS, hT, cs, ct, hu, hv, he, hg, e⟩ :=
      a.edge Q hQ R hR h₁ h₂
    have ho := W.opposite_of_signed (Q := Q) (R := R) (a.chambers Q hQ) (a.chambers R hR)
    have hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
        Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) := by
      intro β hb
      by_cases hp : β ∈ positiveWeights W.L
      · exact (b.centered β hp).2.1
      have hD := (framed_membership w W.source W.target).1
      have hh := W.opposite_of_signed (Q := Q) (R := D.toLevi) (a.chambers Q hQ) (a.chambers _ hD)
      have hn : β ∉ nilradicalWeights W.frame W.L D.P := W.source_weights.symm ▸ hp
      have hβ := (Finset.mem_sdiff.mp ((hh β).mp (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hb).1, hn⟩))).1
      change -β ∈ nilradicalWeights W.frame W.L D.P at hβ
      rw [W.source_weights] at hβ
      obtain ⟨i⟩ := (b.centered (-β) hβ).2.1
      rw [neg_neg] at i
      exact ⟨Conventions.oppositeDual i⟩
    have hr (L) (hl : L ∈ parabolicsWithLevi W.std D.M) : (b.pictures L hl).RegularAction :=
      (b.height L hl).regular π q W.twist (fun _ => analyticAt_const.mul analyticAt_id)
    exact ⟨e.tests ho hd (hr Q hQ) (hr R hR) (b.meromorphic Q hQ R hR)
      (b.meromorphic R hR Q hQ) hs ht hS hT cs ct hu hv he hg,
      fun _ => ⟨rfl, .same, .same⟩⟩

variable [MeasurableSpace G]

theorem ordinary_of_evaluations (y : w.JacquetLine K ρ) (hw : w.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (a : W.ChamberEvaluations K ρ T b.pictures (fun z => (y.Ω z).val) y.pulledTarget) :
    w.WhittakerEquation (ρ 0) (W.ambientOperator K ρ T) (y.Ω 0) (y.Ωw 0) :=
  b.ordinary y hw h hl he hL (b.aligned a)

theorem exceptional_of_evaluations {D' : Parabolic G} {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (b : W.AdjacentData K π A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (a : let hp := (framed_membership w₀ W.source W.target).1
         let Y := ε.jacquetBack w₀ y hε (b.pictures _ hp).iwasawa
         W.ChamberEvaluations K (W.twists π A q) T b.pictures (fun z => (Y.Ω z).val) Y.pulledTarget) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) :=
  b.exceptional y hε hw h hl he hL (b.aligned a)

end AdjacentData
end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
