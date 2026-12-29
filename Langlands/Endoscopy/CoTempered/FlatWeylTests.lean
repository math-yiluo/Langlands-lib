import Langlands.Endoscopy.CoTempered.FlatProductLine
import Langlands.Endoscopy.GenericIntertwining.BlockHolomorphicEntry
import Langlands.Endoscopy.GenericIntertwining.LeviExpansion

/-! # Flat tests from the same-Levi operator on one ordered pair -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
universe u v

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

/-- Meromorphic and holomorphic flat expansions for the entry attached to the
Weyl lift give the separate coefficient tests and the moving factor tests. -/
def FlatWeylTestsStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {P Q : Parabolic G} (w : Lift P Q) (K : Subgroup G)
    (π : ℂ → Representation ℂ P.M V) (a : P.M → ℝ)
    (R : ∀ z, SameLeviFamily P.M (π z)) (κ : ℂ → ℂ) (Ω : Set ℂ),
    (∀ (z : ℂ) (m : P.M), π z m = Complex.exp (z * a m) • π 0 m) →
    (∀ x : G, ∃ (p : w.pullback.P) (k : K), x = p.val * k.val) →
    P.toLevi.MeromorphicEntry w.pullback K π (fun z => R z P.toLevi w.pullback) →
    P.toLevi.HolomorphicEntryAt w.pullback K π (fun z => R z P.toLevi w.pullback) 0 →
    MeromorphicOn κ Ω → AnalyticAt ℂ κ 0 →
    let N := fun z => w.normalizedOperator (π z) (R z) (κ z)
    (∀ f : ∀ z, P.sections (π z), Flat P K π f → ∀ (x : G) (ℓ : Module.Dual ℂ V),
      let b := fun z => ℓ (Q.eval (w.act (π z)) (N z (f z)) x)
      MeromorphicOn b Ω ∧ ContinuousAt b 0) ∧
    (IsClosed (P.P : Set G) → Continuous P.split.projection →
      IsCompact (K : Set G) → IsOpen (K : Set G) →
      (∀ x : G, ∃ (p : P.P) (k : K), x = p.val * k.val) →
      Continuous a → (∀ m n : P.M, a (m * n) = a m + a n) →
      FactorFlatTests (P := P.P) (P' := Q.P)
        (fun z => twist P.half.toMonoidHom ((π z).comp P.split.projection))
        (fun z => twist Q.half.toMonoidHom ((w.act (π z)).comp Q.split.projection))
        (fun z => (N z).toLinearMap) K Ω)

end Langlands.Endoscopy.CoTempered
