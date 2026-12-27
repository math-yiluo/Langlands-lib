import Langlands.Stabilization.Ordinary.Spectral.ColumnRestriction

/-! Outside factors in the transfer column of one proper Levi at one twist. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1900000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

attribute [local instance] OrbitRows.rep

universe d r p v w k u m l
variable {F : Type} [Field F] [NumberField F] {A : OrbitRows.{d,r,p,v,w} F}
    (H : A.Induction) (a : A.representations.Sources)

/-- An outside expansion of each stable weight over a fixed proper Levi
and twist, before applying its local transfer factor. -/
structure Branches where
  Label : A.Datum → Type k
  disc : ∀ j, (A.stable j).disc a.1.1.val → Label j → ℂ
  stable : ∀ j, Label j → ℂ
  branch : ∀ j i, HasSum (fun c => disc j i c * stable j c) (H.weight j ⟨a.1,i⟩)

namespace Branches

variable {H a} (B : H.Branches a)

abbrev Index := Σ j, (A.stable j).disc a.1.1.val × B.Label j

def factor (x : B.Index) : ℂ := (A.matrix x.1).discrete a.1.1.val x.2.1 a.2

def term (x : B.Index) : ℂ :=
  A.weight x.1 * (B.disc x.1 x.2.1 x.2.2 * B.stable x.1 x.2.2 * B.factor x)

theorem transferred (ha : Summable B.term) : HasSum B.term (H.onLevi a) := by
  have hs : HasSum (fun j => A.weight j * (A.matrix j).onLevi (H.weight j) a)
      (∑' x, B.term x) := by
    refine ha.hasSum.sigma fun j => ?_
    have hj := ha.sigma_factor j
    rw [OrbitMeasure.Transfer.onLevi, ← tsum_mul_left]
    have hv := hj.hasSum.prod_fiberwise fun i =>
      ((B.branch j i).mul_right ((A.matrix j).discrete a.1.1.val i a.2)).mul_left (A.weight j)
    rw [hv.tsum_eq]
    exact hj.hasSum
  let := A.finiteDatum
  let := Fintype.ofFinite A.Datum
  apply ha.hasSum_iff.mpr
  rw [onLevi, finsum_eq_sum_of_fintype, ← hs.tsum_eq, tsum_fintype]

variable (Z : OrbitMeasure.Outside.{w,u} A.representations)

/-- Group the terms by the inducing datum and its pair of local and
outside labels. The index over each pair runs through all its extensions. -/
structure Extensions where
  Pair : Type m
  label : Pair → Z.Label a.1.1
  weight : Pair → ℂ
  disc : Pair → ℂ
  factor : Pair → ℂ
  group : Pair → Type l
  finite : ∀ x, Finite (group x)
  relative : ∀ x, group x → ℂ
  index : (Σ x, group x) ↪ B.Index
  extra : ∀ y, y ∉ range index → B.term y = 0
  scale : ∀ x e, A.weight (index ⟨x,e⟩).1 = weight x * relative x e
  common : ∀ x e, let y := index ⟨x,e⟩
    B.disc y.1 y.2.1 y.2.2 = disc x ∧ B.factor y = factor x

namespace Extensions

variable {B Z} (E : B.Extensions Z)

def entry (x : E.Pair) : ℂ := E.weight x * (E.disc x * E.factor x)

def value (x : E.Pair) (e : E.group x) : ℂ :=
  let y := E.index ⟨x,e⟩
  B.stable y.1 y.2.2

/-- The numerical extension identity at the given twist and the
discrete column identity above each target outside label. -/
structure Identities : Prop where
  ratio : ∀ x, Z.ratio a.1 (E.label x) = ∑ᶠ e, E.relative x e * E.value x e
  column : ∀ c, HasSum (fun x : ↥(E.label ⁻¹' {c}) => E.entry x.val) (Z.disc a.1.1 a.2 c)

theorem at_pair (h : E.Identities) (x : E.Pair) :
    HasSum (fun e => B.term (E.index ⟨x,e⟩)) (E.entry x * Z.ratio a.1 (E.label x)) := by
  let := E.finite x
  let := Fintype.ofFinite (E.group x)
  rw [h.ratio, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine (hasSum_fintype _).congr_fun fun e => ?_
  dsimp only [term, entry, value]
  rw [E.scale, (E.common x e).1, (E.common x e).2]
  ring

theorem pairs (h : E.Identities) (ha : Summable B.term) :
    HasSum (fun x => E.entry x * Z.ratio a.1 (E.label x)) (H.onLevi a) := by
  have hi := (E.index.injective.hasSum_iff (f := B.term) E.extra).mpr (B.transferred ha)
  exact hi.sigma (E.at_pair h)

theorem outside (h : E.Identities) (ha : Summable B.term) :
    HasSum (fun c => Z.disc a.1.1 a.2 c * Z.ratio a.1 c) (H.onLevi a) := by
  have hs := (E.pairs h ha).tsum_fiberwise E.label
  convert hs using 1
  funext c
  rw [← (h.column c).tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun x => ?_
  have hx : E.label x.val = c := x.property
  rw [hx]

theorem weight_eq (h : E.Identities) (ha : Summable B.term) :
    H.onLevi a = Z.weight a := (E.outside h ha).tsum_eq.symm

end Extensions
end Branches

theorem onLevi_eq (Z : OrbitMeasure.Outside.{w,u} A.representations)
    (B : ∀ a, H.Branches.{d,r,p,v,w,k} a) (E : ∀ a, (B a).Extensions Z)
    (h : ∀ a, (E a).Identities) (ha : ∀ a, Summable (B a).term) :
    H.onLevi = Z.weight :=
  funext fun a => (E a).weight_eq (h a) (ha a)

end Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction
