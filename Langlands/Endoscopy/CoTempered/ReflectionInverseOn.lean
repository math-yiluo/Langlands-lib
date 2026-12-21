import Langlands.Endoscopy.CoTempered.MaximalReflection
import Langlands.Endoscopy.GenericIntertwining.NormalizedInverseStatement

/-! # The inverse law for the maximal reflection from the same-Levi relations on `P(M)`

The hypothesis (a) of `MaximalReflectionStatement`, that Arthur's normalization
`e(s) R(s)` of the reflection and the reverse operator `R'(s)` are inverse to each
other near `s = 0`, in terms of the normalized operators `κ L(x̃) ∘ R_{x̃⁻¹Px̃|P}` of
the Tits lift and of an inverse lift. The same-Levi families are only required to
satisfy the instances of Arthur's relations among the parabolic decompositions
`D`, `ã⁻¹Dã`, `b̃⁻¹Db̃` and the pullbacks of the product lifts that the argument
uses. See the paired Markdown.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionInverseOn
open Filter _root_.Topology
open Langlands.Endoscopy.GenericIntertwining
open Langlands.Endoscopy.CoTempered.MaximalReflection

universe u v

/-- Let `ã = titsLift D ls ε hw` and let `b̃` be a lift with `b̃ ã z = 1` and
`ã b̃ z' = 1`, `z, z'` central in `M` (product lifts `w`, `w'` with trivial
representative). Let `F_s`, `F'_s`, `F''_s` be same-Levi families for `π_s`, `ãπ_s`,
`b̃ãπ_s` and `κ₁, κ₂, κ₃` scalar functions such that, for `s` in a punctured
neighbourhood of `0`:
`F_s(ã⁻¹Dã, w⁻¹Dw) ∘ F_s(D, ã⁻¹Dã) = F_s(D, w⁻¹Dw)` and `F_s(D, D) = 1`;
`F'_s(b̃⁻¹Db̃, w'⁻¹Dw') ∘ F'_s(D, b̃⁻¹Db̃) = F'_s(D, w'⁻¹Dw')` and `F'_s(D, D) = 1`;
`F'_s` is the conjugate of `F_s` by `ã` and `F''_s` that of `F'_s` by `b̃`; the two
left-translation cocycle relations hold with `(κ₁, κ₂)` and `(κ₂, κ₃)`; `e(s) R(s)` is
the normalized operator `κ₁ L(ã) ∘ F_s` of `ã`; and `R'(s)` is, as a function on `G`,
the normalized operator `κ₂ L(b̃) ∘ F'_s` of `b̃`. Then `R'(s)` and `e(s) R(s)` are
inverse to each other on a punctured neighbourhood of `0`. -/
def ReflectionInverseOnStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (ls ε : G) (hw : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M)
    (π : ℂ → Representation ℂ D.M V) (e : ℂ → ℂ)
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind ((titsLift D ls ε hw).act (π s))))
    (R' : ∀ s, (D.ind ((titsLift D ls ε hw).act (π s))).IntertwiningMap (D.ind (π s)))
    {b w w' : Lift D D} (p : LiftProduct (titsLift D ls ε hw) b w)
    (p' : LiftProduct b (titsLift D ls ε hw) w')
    (F : ∀ s, SameLeviFamily D.M (π s))
    (F' : ∀ s, SameLeviFamily D.M ((titsLift D ls ε hw).act (π s)))
    (F'' : ∀ s, SameLeviFamily D.M (b.act ((titsLift D ls ε hw).act (π s))))
    (κ₁ κ₂ κ₃ : ℂ → ℂ),
    w.rep = 1 → w'.rep = 1 →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (F s (titsLift D ls ε hw).pullback w.pullback).comp
          (F s D.toLevi (titsLift D ls ε hw).pullback) = F s D.toLevi w.pullback ∧
      (∀ f : D.sections (π s), F s D.toLevi D.toLevi f = f) ∧
      (F' s b.pullback w'.pullback).comp (F' s D.toLevi b.pullback) =
          F' s D.toLevi w'.pullback ∧
      (∀ f : D.sections ((titsLift D ls ε hw).act (π s)), F' s D.toLevi D.toLevi f = f) ∧
      SameLeviFamily.Conjugates (titsLift D ls ε hw) (F s) (F' s) ∧
      SameLeviFamily.Conjugates b (F' s) (F'' s) ∧
      p.LeftCocycle p.transports_pullback b.transports_pullback w.transports_pullback
        (π s) (κ₁ s) (κ₂ s) 1 ∧
      p'.LeftCocycle p'.transports_pullback (titsLift D ls ε hw).transports_pullback
        w'.transports_pullback ((titsLift D ls ε hw).act (π s)) (κ₂ s) (κ₃ s) 1 ∧
      (∀ f : D.sections (π s),
        e s • R s f = (titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ₁ s) f) ∧
      ∀ (g : D.sections ((titsLift D ls ε hw).act (π s))) (x : G),
        D.eval (π s) (R' s g) x =
          D.eval (b.act ((titsLift D ls ε hw).act (π s)))
            (b.normalizedOperator ((titsLift D ls ε hw).act (π s)) (F' s) (κ₂ s) g) x) →
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, R' s (e s • R s f) = f) ∧ ∀ g, e s • R s (R' s g) = g

end Langlands.Endoscopy.CoTempered.ReflectionInverseOn
