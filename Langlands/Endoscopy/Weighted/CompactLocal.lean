import Langlands.Endoscopy.Weighted.BarredLocal
import Langlands.Endoscopy.Weighted.UniformCompactDescentProof

/-! # Local Lie inputs for compact descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CompactLieData
open Nonstandard CentralProjection GeometricLie RootInduction ValuativeRel Langlands.Ngo.Nonstandard

universe u v w a b i j k r
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}
  {P : CompactLieData.{0,u,v,w,a,b,i,j,k} U p} {x : P.X.Common}

local notation "𝕜" => LocalField.ResidueField U.F

/-- Geometric part of the Laurent comparison at one common index. -/
structure PairModel (P : CompactLieData.{0,u,v,w,a,b,i,j,k} U p) (x : P.X.Common) where
  V : Type r
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  e : V ≃ₗ[ℝ] RealCocharacters (P.pair x).first
  X : StableLieFamily (P.pair x).M.levi₁ P.π e
  Y : StableLieFamily (P.pair x).M.levi₂ P.π (e.trans (realPush (P.pair x).ψ))
  directions : LeviDirections (P.pair x).ρ.first (P.pair x).M.first
  frame : InvariantFrame (P.pair x).ρ.first e
  first : X.Unramified
  second : Y.Unramified
  ordinary₁ : ∀ q : ℕ, ∀ [Fact q.Prime] [CharP (LaurentSeries 𝕜) q],
    StableLieFamily.ModelInputs X.A (ComparisonFields.laurent P.π).other e q
  ordinary₂ : ∀ q : ℕ, ∀ [Fact q.Prime] [CharP (LaurentSeries 𝕜) q],
    StableLieFamily.ModelInputs Y.A (ComparisonFields.laurent P.π).other
      (e.trans (realPush (P.pair x).ψ)) q
  measures : ∀ q : IntegralRegularParameter P.π (P.pair x).ρ.first (P.pair x).M.first,
    PairedAt (P.pair x).M X Y q.val ((P.pair x).j q.val)
  left : ∀ q, (P.first x q).PresentsLocal X q
  right : ∀ q, (P.second x q).PresentsLocal Y q

namespace PairModel
attribute [instance] normed inner dim
variable (T : PairModel.{u,v,w,a,b,i,j,k,r} P x)

/-- The paired input uses precisely the two prescribed induction diagrams. -/
def Source : Prop :=
  let I := P.pair x
  let R := ComparisonFields.laurent P.π
  ∀ (L : StableLieFamily I.M.levi₁ R.other T.e)
    (M : StableLieFamily I.M.levi₂ R.other (T.e.trans (realPush I.ψ))),
    L.A = T.X.A → M.A = T.Y.A → ∀ q : ℕ, ∀ [Fact q.Prime] [CharP (LaurentSeries 𝕜) q],
    PairedLocalIdentity I.M L M q

theorem laurent (h : T.Source) : LaurentAt.{0,u,v,w,a,b,i,j,k,r} P x := by
  let : Fact (ringChar 𝕜).Prime := ⟨(ComparisonFields.laurent_char 𝕜).2⟩
  let : CharP (LaurentSeries 𝕜) (ringChar 𝕜) := by
    rw [← (ComparisonFields.laurent_char 𝕜).1]
    infer_instance
  exact ⟨T.V, T.normed, T.inner, T.dim, T.e, T.X, T.Y, T.directions, T.frame, T.first, T.second,
    T.ordinary₁ _, T.ordinary₂ _, fun L M hl hm => h L M hl hm _, T.measures, T.left, T.right⟩

end PairModel

/-- Geometric models and local arithmetic tests for both kinds of Lie input. -/
structure LocalModels (P : CompactLieData.{0,u,v,w,a,b,i,j,k} U p) (N : ℕ) where
  twisted : Module.finrank ℤ P.D.X ≤ N
  barred : Module.finrank ℤ P.B.X ≤ N
  splitting : ¬ ringChar 𝕜 ∣ Nat.card P.Γ
  lattice : ∀ x, (P.pair x).ψ.LatticeCompatible (ringChar 𝕜)
  row : ∀ L, P.X.dI L ≠ 0 → BarredLieRow.LocalModel.{a,b,i,j,k,r} (P.row L)
  pair : ∀ x, PairModel.{u,v,w,a,b,i,j,k,r} P x

namespace LocalModels
variable {N : ℕ} (T : LocalModels.{u,v,w,a,b,i,j,k,r} P N)

def StandardSource : Prop := ∀ L h, (T.row L h).Source

def PairedSource : Prop := ∀ x, (T.pair x).Source

/-- One residue-prime condition suffices for every nonzero face and
every induced pair. The group orders and lattice tests are in the models. -/
theorem specialize (h2 : 2 < ringChar 𝕜) (hg : WaldspurgerGood N (ringChar 𝕜))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : T.StandardSource) (hn : T.PairedSource) : P.standard ∧ P.nonstandard := by
  constructor
  · exact fun L h => (T.row L h).allRegular T.barred hg T.splitting H (hs L h)
  · exact fun x => ((T.pair x).laurent (hn x)).regular_of_rank T.twisted h2 hg T.splitting
      (T.lattice x) H

end LocalModels
end Langlands.Endoscopy.Weighted.CompactLieData
