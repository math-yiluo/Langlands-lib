import Langlands.Endoscopy.Weighted.InducedPairs
import Langlands.Endoscopy.Weighted.LieEvaluation
import Langlands.Endoscopy.Weighted.StableLiftDescent

/-! # The two Lie identities in compact twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection ValuativeRel

universe t u v w a b i j k

variable {E : Type t} [Field E] [ValuativeRel E]

/-- Input data at one compact argument. The two covers have separate
stable towers, related to the original towers through ordinary class sums. -/
structure CompactLieData (U : ModelField E) (p : ℕ) where
  D : BasedDatum.{0,0,0}
  K : BasedDatum.{0,0,0}
  B : BasedDatum.{0,0,0}
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  π : UnramifiedQuotient U.F Γ
  f : SeparableClosure U.F →+* E
  V : Type u
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  Λ : Type v
  [levis : Fintype Λ]
  X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) V Λ
  [elliptic : Fintype X.twisted.inducedElliptic]
  [barred : ∀ L, Fintype (X.barred L).inducedElliptic]
  [epsilon : ∀ q, Fintype (X.Epsilon q)]
  [common : Fintype X.Common]
  C : EllipticCenterGeometry D K B Γ X
  spaces : LeviCentralizerSpaces X C.a
  row : ∀ L, BarredLieRow.{t,a,b,i,j,k} π (C.barred L)
  stable : ∀ q : X.twisted.inducedElliptic, X.Epsilon q.val → LieEvaluation.{t,a,b,i,j,k} U.F
  pair : ∀ x : X.Common, InducedPair C π x
  first : ∀ x, RegularParameter π (pair x).ρ.first (pair x).M.first →
    LieEvaluation.{t,a,b,i,j,k} U.F
  second : ∀ x, RegularParameter π (pair x).ρ.second (pair x).M.second →
    LieEvaluation.{t,a,b,i,j,k} U.F
  argument : ∀ x, ProjectionArgument (C.epsilonAt x).datum K (C.barredAt x).datum
    (f.toAddMonoidHom.comp (pair x).Y.value) (f.toAddMonoidHom.comp (pair x).Ybar.value)
    (f.toAddMonoidHom.comp (pair x).z) p
  left : ∀ x, LieProjection U f (pair x).Y (stable (X.eJ x).1 (X.eJ x).2.val)
    (first x (pair x).b₁)
  right : ∀ x, LieProjection U f (pair x).Ybar ((row (X.eI x).1).evaluation (X.eI x).2.val)
    (second x (pair x).b₂)

attribute [instance] CompactLieData.group CompactLieData.finite CompactLieData.normed
  CompactLieData.inner CompactLieData.dim CompactLieData.levis CompactLieData.elliptic
  CompactLieData.barred CompactLieData.epsilon CompactLieData.common

namespace CompactLieData

variable {U : ModelField E} {p : ℕ} (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U p)

def standard : Prop := ∀ L, P.X.dI L ≠ 0 → (P.row L).AllRegular

def values (x : P.X.Common) : (P.pair x).Values where
  first b := (P.first x b).value
  second b := (P.second x b).value

def nonstandard : Prop :=
  ∀ x, PairedRegularIdentity (P.pair x).M P.π (P.pair x).j (P.values x).first (P.values x).second

/-- The ordinary Lie expression on the right of the group descent formula. -/
def ordinary : ℂ := ∑ L, (P.X.dI L : ℂ) * (P.row L).X.weighted (P.row L).b

def sI (L : P.Λ) := (P.row L).stable

def sJ (q : P.X.twisted.inducedElliptic) (l : P.X.Epsilon q.val) : ℂ :=
  (P.stable q l).value

def innerValues : EpsilonValues P.X.twisted where
  levi := P.X.Epsilon
  d := P.X.dJ
  center := P.C.Z
  stable := P.sJ

theorem ordinary_eq (h : P.standard) :
    P.ordinary = barredDescentSum P.X.barred P.X.dI P.sI := by
  unfold ordinary barredDescentSum
  apply Finset.sum_congr rfl
  intro L _
  by_cases he : P.X.dI L = 0
  · simp [he]
  · exact congrArg ((P.X.dI L : ℂ) * ·) ((P.row L).weighted_eq (h L he))

/-- Specialize both projections at exactly the two arguments in the
nonstandard comparison. -/
theorem projected [CharP (IsLocalRing.ResidueField (valuation E).integer) p] (hp : p.Prime)
    (proj : DescentProjectionStatement.{0,0,t,0,0,0}) (x : P.X.Common) :
    P.sI (P.X.eI x).1 (P.X.eI x).2.val = (P.values x).second (P.pair x).b₂ ∧
    P.sJ (P.X.eJ x).1 (P.X.eJ x).2.val = (P.values x).first (P.pair x).b₁ := by
  obtain ⟨h₁, h₂⟩ := (P.argument x).comparisons hp proj (P.left x).W (P.right x).W
  exact ⟨(P.right x).value_eq h₂, (P.left x).value_eq h₁⟩

end CompactLieData

/-- Comparison of the ordinary Lie expression with J. The hypotheses
on the two Lie identities remain separate from the geometric data. -/
def CompactLieDescentStatement : Prop :=
  ∀ {E : Type t} [Field E] [ValuativeRel E] (U : ModelField E) [CharZero U.F]
    (p : ℕ) [CharP (IsLocalRing.ResidueField (valuation E).integer) p], p.Prime →
    ∀ P : CompactLieData.{t,u,v,w,a,b,i,j,k} U p, P.standard → P.nonstandard →
      P.ordinary = endoscopicRegularSum P.X.twisted P.innerValues.value

end Langlands.Endoscopy.Weighted
