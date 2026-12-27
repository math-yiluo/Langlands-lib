import Langlands.Endoscopy.GenericIntertwining.ReturnWall

/-! # Two rank-one calculations for the same pair of chamber tests -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {G : Type*} [Group G] [TopologicalSpace G]
    {D P : Parabolic G} {w : Lift D P} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M} {s t c : ℂ}

private theorem gamma_iso (C : Conventions.{u,v} F E) {A B : Pair.{u,v} F E}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (i : WeilDeligneRepresentation.Equiv A B) (z : ℂ) :
    C.gamma A hA z = C.gamma B hB z := by
  rw [C.gamma_eq, C.gamma_eq,
    conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε E C.ψ C.μ.val hA hB i,
    Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E i,
    Langlands.Endoscopy.Parameter.pairL_eq_of_equiv F E (WeilDeligneRepresentation.dualEquiv i)]

private theorem continuousDual {A : Pair.{u,v} F E} (hA : A.toFiniteRepresentation.IsContinuous) :
    A.dual.toFiniteRepresentation.IsContinuous :=
  (FiniteRepresentation.isContinuous_dual_iff _).mpr hA

/-- Keep the weight and negate the wall parameter. -/
def WallPiece.dualGrade (a : W.WallPiece c) : ShahidiGrade :=
  GradedPair.grade F E x.e x.ε x.system x.oppositeAssembly.ψ x.oppositeAssembly.μ a.Φ
    ⟨a.A.weight, a.A.positive, a.A.pair.dual, continuousDual a.A.cont⟩

theorem WallPiece.dual_gamma (a : W.WallPiece c) (z : ℂ) :
    (a.weights.map fun β => W.constants.conventions.opposite.gamma (W.pair β).dual
      (continuousDual (W.cont β)) (-blockExponent W.wt β (W.twist z))).prod =
        a.dualGrade.eval (-c * z) := by
  have h := a.split.dual.gamma x.oppositeAssembly (fun β => continuousDual (W.cont β))
    W.Φ z (continuousDual a.A.cont) a.Φ
  rw [← mul_neg, mul_assoc] at h
  exact h

namespace WallWord

variable {b : W.WallWord Q R s}

/-- A second ordered calculation, at a possibly different point. Its
graded pieces may occur in any order relative to the forward calculation. -/
structure DualWord (b : W.WallWord Q R s) (t : ℂ) where
  steps : List (ShahidiStep (InversionField F E))
  fields : (W.edgeFields Q R).Perm (steps.flatMap fun r => r.line.roots)
  pieces : List (W.WallPiece b.slope)
  order : b.pieces.Perm pieces
  factors : List.Forall₂ (ShahidiGrade.Agrees (-b.slope * t))
    (steps.flatMap ShahidiStep.pieces) (pieces.map WallPiece.dualGrade)

namespace DualWord

variable (r : b.DualWord t) (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))

include h hd in
theorem grades (z : ℂ) : W.wallGamma W.constants.conventions.opposite R Q z =
    ((r.pieces.map WallPiece.dualGrade).map fun g => g.eval (-b.slope * z)).prod := by
  rw [W.wallGamma_reverse _ h]
  let f := fun β => W.constants.conventions.opposite.gamma (W.pair β).dual
    (continuousDual (W.cont β)) (-blockExponent W.wt β (W.twist z))
  trans ∏ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P, f β
  · refine Finset.prod_congr rfl fun β hβ => ?_
    obtain ⟨i⟩ := hd β hβ
    exact (gamma_iso _ _ _ i _).symm
  · rw [← Finset.prod_map_toList, (b.weights.map f).prod_eq,
      ← ((r.order.map WallPiece.dualGrade).map _).prod_eq]
    generalize b.pieces = a
    induction a with
    | nil => simp
    | cons y a ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih]
      exact congrArg (· * _) (y.dual_gamma z)

include h hd in
theorem product : ∀ᶠ z in 𝓝[≠] t,
    (r.steps.map fun a => a.coefficient x.oppositeLambda (-b.slope * z)).prod =
      (↑(W.wallScale Q R)⁻¹ : ℂ) * W.wallGamma W.constants.conventions.opposite R Q z := by
  let g := r.steps.flatMap ShahidiStep.pieces
  let i := (g.map ShahidiGrade.index).toFinset
  have hi : ∀ a ∈ g, a.index ∈ i.toList := by
    intro a ha
    exact Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  filter_upwards [ShahidiGrade.agrees_list r.factors (neg_ne_zero.mpr b.regular)] with z hz
  rw [← ShahidiStep.product x.oppositeLambda r.steps { W.line with roots := W.edgeFields Q R }
    r.fields i.toList i.nodup_toList hi (-b.slope) z, ArthurLine.shahidi, ShahidiStep.grouped,
    ShahidiGrade.prod_collect _ _ i.nodup_toList hi, hz, ← r.grades h hd, ArthurLine.weyl]
  change (((W.edgeFields Q R).map (RankOneFields.factor x.oppositeLambda)).prod : ℂˣ).val⁻¹ *
    _ = _
  rw [W.wallScale_opposite, Units.val_inv_eq_inv_val]

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}
    {u : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}

/-- The two calculations can use disjoint convergence regions. They
share the tests and the graded Weil–Deligne decomposition. -/
def tests (r : b.DualWord t) (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))
    {S T : Set ℂ} (hs : s ∈ S) (ht : t ∈ T) (hS : S ∈ 𝓝 (0 : ℂ)) (hT : T ∈ 𝓝 (0 : ℂ))
    (cs : IsPreconnected S) (ct : IsPreconnected T)
    (hu : ∀ z ∈ S ∪ T, Q.AnalyticTestAt K π u z) (hv : ∀ z ∈ S ∪ T, R.AnalyticTestAt K π v z)
    (hf : ∃ᶠ z in 𝓝[≠] s, ∃ a : W.WallChart Q R (π z) (u z) (v z),
      (a.shifted (J z)).Reduces
        (b.steps.map fun i => i.coefficient x.oppositeLambda (b.slope * z)))
    (hr : ∃ᶠ z in 𝓝[≠] t, ∃ a : W.WallChart Q R (π z) (u z) (v z),
      (a.returning (J z)).Reduces
        (r.steps.map fun i => i.coefficient x.oppositeLambda (-b.slope * z)))
    (hn : ∃ f, u 0 f ≠ 0)
    (hg : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (π z)) ∧
      (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible) :
    W.GammaTests K π J Q R where
  u := u
  v := v
  scale := W.wallScale Q R
  S := S
  T := T
  left := hS
  right := hT
  connected := cs
  reverseConnected := ct
  source := hu
  target := hv
  forward := by
    intro f hflat
    have hc := b.relation hs cs (fun z hz => hu z (.inl hz)) (fun z hz => hv z (.inl hz)) hf
    obtain ⟨y, hy, he⟩ := hc.test f hflat
    refine ⟨y, hy, he.mono fun z hz => ?_⟩
    rwa [← W.scaledGamma_wallScale]
  backward := by
    intro f _
    refine ⟨t, ht, (hr.and_eventually (r.product h hd)).mono ?_⟩
    rintro z ⟨⟨a, ha⟩, hz⟩
    rw [← hz]
    exact (a.return_iff (J z) _).mp ha.coefficient (f z)
  nonzero := hn
  generic := hg

end DualWord
end WallWord
end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
