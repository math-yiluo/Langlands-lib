import Langlands.Stabilization.Local.WeightedCharacters.DescentFibre

/-! # Ordinary, stable and endoscopic unramified characters by descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Stabilization.Local.Weighted Filter
open Classical

universe u v w x

/-- A binary decomposition of a nonempty collection of weights. For a set of
weights each label occurs just once. -/
inductive WeightTree (I : Type w) where
  | single (i : I)
  | join (left right : WeightTree I)

/-- All Levi spaces contain a fixed base Levi with split component `aM`.
The full fixed centre of its endoscopic datum is `Z`, with connected part `T`.
`pairs l` lists the contributing ordered pairs below the ambient Levi `l`. -/
structure UnramifiedSystem {Z : Type} [CommGroup Z] (T : Subgroup Z)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Λ : Type v) where
  aM : Submodule ℝ E
  a : Λ → Submodule ℝ E
  A : Λ → Subgroup T
  D : ∀ l, (T ⧸ A l) → Subgroup Z
  support : ∀ l, Finset (T ⧸ A l)
  pairs : Λ → Finset (Λ × Λ)
  projects : ∀ l (b : ↥(pairs l)), A l ≤ (descentProjection (A b.val.1) (A b.val.2)).ker

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Λ : Type v}
    (S : UnramifiedSystem T E Λ)

/-- The two classes of the translate in the intermediate Levi spaces. -/
def project (l : Λ) (b : ↥(S.pairs l)) (t : T ⧸ S.A l) :=
  weightClass (descentProjection (S.A b.val.1) (S.A b.val.2)) (S.projects l b) t

/-- Both intermediate data occur. -/
def occurs (l : Λ) (b : ↥(S.pairs l)) (t : T ⧸ S.A l) : Prop :=
  (S.project l b t).1 ∈ S.support b.val.1 ∧ (S.project l b t).2 ∈ S.support b.val.2

/-- Translate-indexed arrays of stable values. -/
abbrev StableValues := ∀ l, (T ⧸ S.A l) → ℂ

/-- The endoscopic sum with the connected-centre expression for the coefficients. -/
def transfer (f : S.StableValues) (l : Λ) : ℂ :=
  sumTranslates (S.A l) (S.support l) (S.D l) (f l)

variable [FiniteDimensional ℝ E]

/-- Centre and support hypotheses for descent. Every listed pair is complementary
and every simultaneous lift of the intermediate supports belongs to the ambient support. -/
def Compatible : Prop :=
  (∀ l, ∀ t ∈ S.support l, S.A l ≤ (S.D l t).subgroupOf T ∧ S.D l t ⊔ T = ⊤) ∧
  ∀ l (b : ↥(S.pairs l)),
    let i := b.val.1
    let j := b.val.2
    DescentComplementary (S.a l) S.aM (S.a i) (S.a j) ∧ S.A i ⊔ S.A j = ⊤ ∧
    (S.A l).relIndex (S.A i ⊓ S.A j) ≠ 0 ∧
    ∀ t, S.occurs l b t → t ∈ S.support l ∧
      S.D l t ≤ S.D i (S.project l b t).1 ⊓ S.D j (S.project l b t).2

/-- Ordinary descent with the measure factors `d`. -/
def ordinaryStep (f g : Λ → ℂ) (l : Λ) : ℂ :=
  ∑ b : ↥(S.pairs l),
    (descentD (S.a l) S.aM (S.a b.val.1) (S.a b.val.2) : ℂ) * f b.val.1 * g b.val.2

/-- Stable descent with the factors `e` and the intermediate supports. -/
def stableStep (f g : S.StableValues) : S.StableValues := fun l t =>
  ∑ b : ↥(S.pairs l), if S.occurs l b t then
    let i := b.val.1
    let j := b.val.2
    let q := S.project l b t
    (descentE (S.a l) S.aM (S.a i) (S.a j) (S.D l t) (S.D i q.1) (S.D j q.2) : ℂ) *
      f i q.1 * g j q.2
  else 0

variable {I : Type w}

/-- Ordinary character for a chosen decomposition, from the single-weight values. -/
def ordinary (r : I → Λ → ℂ) : WeightTree I → Λ → ℂ
  | .single i => r i
  | .join a b => S.ordinaryStep (ordinary r a) (ordinary r b)

/-- Stable character for the same decomposition. -/
def stable (s : I → S.StableValues) : WeightTree I → S.StableValues
  | .single i => s i
  | .join a b => S.stableStep (stable s a) (stable s b)

/-- The endoscopic unramified character. -/
def endoscopic (s : I → S.StableValues) (a : WeightTree I) : Λ → ℂ :=
  S.transfer (S.stable s a)

end UnramifiedSystem

/-- Mœglin–Waldspurger X.4.1, pp. 1181–1182. Transfer respects the two descent
laws and hence the single-weight identities imply the endoscopic identity for
every decomposition. The filter represents the common domain of regular parameters. -/
def UnramifiedDescentStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} [Finite Λ] (S : UnramifiedSystem T E Λ), S.Compatible →
    (∀ f g : S.StableValues,
      S.transfer (S.stableStep f g) = S.ordinaryStep (S.transfer f) (S.transfer g)) ∧
    ∀ {I : Type w} {Ω : Type x} (F : Filter Ω)
      (r : Ω → I → Λ → ℂ) (s : Ω → I → S.StableValues),
      (∀ i l, (fun z => r z i l) =ᶠ[F] (fun z => S.transfer (s z i) l)) →
      (∀ a : WeightTree I, (fun z => S.ordinary (r z) a) =ᶠ[F] (fun z => S.endoscopic (s z) a)) ∧
      ∀ a b : WeightTree I, (fun z => S.ordinary (r z) a) =ᶠ[F] (fun z => S.ordinary (r z) b) ↔
        (fun z => S.endoscopic (s z) a) =ᶠ[F] (fun z => S.endoscopic (s z) b)

end Langlands.Stabilization.Local.WeightedCharacters
