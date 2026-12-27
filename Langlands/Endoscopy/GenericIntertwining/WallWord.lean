import Langlands.Endoscopy.GenericIntertwining.PinnedWall
import Langlands.Endoscopy.GenericIntertwining.PairApplication

/-! # The graded rank-one factors of a shifted wall integral -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m}

/-- Keep the representation data and change the character, including
the self-duality witnesses for its traces. -/
def oppositeAssembly (x : PairAssembly.{u,v} F E m) : PairAssembly.{u,v} F E m :=
  { x with
    ψ := oppositeCharacter F E x.ψ
    μ := oppositeMeasure F E x.ψ x.μ
    ν := fun i => oppositeTraceMeasure F E i.val i.property x.ψ (x.ν i) }

namespace WeylWeights
variable {G : Type*} [Group G] [TopologicalSpace G] {D P : Parabolic G} {w : Lift D P}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M} {s c : ℂ}

/-- A constituent after regrading at the slope `c` of the wall. -/
structure WallPiece (W : x.WeylWeights w d l k ι η) (c : ℂ) where
  weights : List (Weight W.n)
  A : GradedPair.{u,v} F E
  Φ : GeometricFrobenius F E
  split : Grade W.pair (fun β z => blockExponent W.wt β (W.twist z)) weights A.pair
    ((A.weight : ℂ) * c)

def WallPiece.grade (a : W.WallPiece c) : ShahidiGrade :=
  GradedPair.grade F E x.e x.ε x.system x.oppositeAssembly.ψ x.oppositeAssembly.μ a.Φ a.A

theorem WallPiece.gamma (a : W.WallPiece c) (z : ℂ) :
    (a.weights.map fun β => W.constants.conventions.opposite.gamma (W.pair β) (W.cont β)
      (blockExponent W.wt β (W.twist z))).prod = a.grade.eval (c * z) := by
  have h := a.split.gamma x.oppositeAssembly W.cont W.Φ z a.A.cont a.Φ
  rw [mul_assoc] at h
  exact h

/-- Grade comparison at the accumulation point `s` of a rank-one
calculation. The two permutations refer to different sets of labels. -/
structure WallWord (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M) (s : ℂ) where
  slope : ℂ
  regular : slope ≠ 0
  steps : List (ShahidiStep (InversionField F E))
  fields : (W.edgeFields Q R).Perm (steps.flatMap fun r => r.line.roots)
  pieces : List (W.WallPiece slope)
  weights : (nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P).toList.Perm
    (pieces.flatMap WallPiece.weights)
  factors : List.Forall₂ (ShahidiGrade.Agrees (slope * s))
    (steps.flatMap ShahidiStep.pieces) (pieces.map WallPiece.grade)

namespace WallWord
variable (b : W.WallWord Q R s)

theorem grades (z : ℂ) : W.wallGamma W.constants.conventions.opposite Q R z =
    ((b.pieces.map WallPiece.grade).map fun g => g.eval (b.slope * z)).prod := by
  rw [wallGamma, ← Finset.prod_map_toList, (b.weights.map _).prod_eq]
  generalize b.pieces = a
  induction a with
  | nil => simp
  | cons r a ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, r.gamma, ih]
    rfl

/-- Only local comparisons of gamma germs are required. The operator
order is unchanged when regrouping the scalars. -/
theorem product : ∀ᶠ z in 𝓝[≠] s,
    (b.steps.map fun r => r.coefficient x.oppositeLambda (b.slope * z)).prod =
      W.conjugateGamma Q R z := by
  let g := b.steps.flatMap ShahidiStep.pieces
  let i := (g.map ShahidiGrade.index).toFinset
  have hi : ∀ a ∈ g, a.index ∈ i.toList := by
    intro a ha
    exact Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  filter_upwards [ShahidiGrade.agrees_list b.factors b.regular] with z hz
  rw [← ShahidiStep.product x.oppositeLambda b.steps { W.line with roots := W.edgeFields Q R }
    b.fields i.toList i.nodup_toList hi b.slope z, ArthurLine.shahidi, ShahidiStep.grouped,
    ShahidiGrade.prod_collect _ _ i.nodup_toList hi, hz, ← b.grades]
  rfl

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}
    {u : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}

/-- Use the shifted integral reduction on an accumulating set to obtain
the comparison on the common-Levi entry in the original pinning. -/
theorem relation {S : Set ℂ} (hs : s ∈ S) (hc : IsPreconnected S)
    (hu : ∀ t ∈ S, Q.AnalyticTestAt K π u t) (hv : ∀ t ∈ S, R.AnalyticTestAt K π v t)
    (h : ∃ᶠ z in 𝓝[≠] s, ∃ a : W.WallChart Q R (π z) (u z) (v z),
      (a.shifted (J z)).Reduces
        (b.steps.map fun r => r.coefficient x.oppositeLambda (b.slope * z))) :
    Q.CoefficientRelation R K π (fun z => J z Q R) u v
      (W.scaledGamma Q R (W.edgeFields Q R)) S := by
  refine ⟨hc, hu, hv, fun t _ =>
    analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ t), ?_⟩
  intro f _
  refine ⟨s, hs, (h.and_eventually b.product).mono ?_⟩
  rintro z ⟨⟨a, ha⟩, hz⟩
  apply (a.coefficient_iff (J z) z).mp _ (f z)
  rw [← hz]
  exact ha.coefficient

/-- In the universe of the restriction calculations one can supply the
split or unitary coordinates on the inner integrals directly. -/
theorem relation_of_charts {x : PairAssembly.{u,u} F E m}
    {W : x.WeylWeights w d l k ι η} (b : W.WallWord Q R s)
    {S : Set ℂ} (hs : s ∈ S) (hc : IsPreconnected S)
    (hu : ∀ t ∈ S, Q.AnalyticTestAt K π u t) (hv : ∀ t ∈ S, R.AnalyticTestAt K π v t)
    (h : ∃ᶠ z in 𝓝[≠] s, ∃ a : W.WallChart Q R (π z) (u z) (v z),
      InversionField.ChartReduction F E x.e x.ε x.ψ x.μ x.ν a.χ (b.slope * z)
        (a.c.shifted a.e) (a.shifted (J z)) b.steps) :
    Q.CoefficientRelation R K π (fun z => J z Q R) u v
      (W.scaledGamma Q R (W.edgeFields Q R)) S := by
  apply b.relation hs hc hu hv
  refine h.mono ?_
  rintro z ⟨a, ha⟩
  exact ⟨a, ha.reduces x.system⟩

end WallWord
end WeylWeights
end Langlands.Endoscopy.GenericIntertwining.PairAssembly
