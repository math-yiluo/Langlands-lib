import Langlands.Endoscopy.Weighted.DiagonalBranchEvaluation
import Langlands.Endoscopy.Weighted.DecomposedMoment
import Langlands.Endoscopy.Weighted.DiagonalEquation

/-! # Products of auxiliary integrals at a common tuple of diagonal sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo PrimeDescent LocalField InvariantCoordinates MvPolynomial
open scoped ValuativeRel

universe u t v' v w a b c
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r]

namespace DiagonalModel
variable (B : E.DiagonalModel π r) (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)

/-- A local integral at one of the auxiliary charts. The represented parameter
is determined by the sections. Only its unweighted scalar test is required. -/
structure MeasuredBranch (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair)
    (R : TameResultant B.k D.datum E.endoscopicDatum) where
  K : Type t
  [fieldK : Field K]
  [valuationK : ValuativeRel K]
  [topologyK : TopologicalSpace K]
  [localK : IsNonarchimedeanLocalField K]
  [charK : CharP K p]
  [baseK : Algebra B.k K]
  [closureK : Algebra B.k (SeparableClosure K)]
  [towerK : IsScalarTower B.k K (SeparableClosure K)]
  Δ : Type v'
  [groupΔ : Group Δ]
  [finiteΔ : Finite Δ]
  δ : UnramifiedQuotient K Δ
  tame : ¬ p ∣ Nat.card Δ
  P : B.Branch δ
  X : L.DecomposedPlace hw hg hc δ (B.twist.d.comp P.deck)
  simple : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1
  mass : ∀ b : RegularParameter δ (ρ.comp (B.twist.d.comp P.deck)) S,
    E.endoscopicChart.Represents (point B.data.T (P.values x)) b → b.Integral →
    ∃ m, X.CommonMass b (X.character b) m

namespace MeasuredBranch
attribute [instance] fieldK valuationK topologyK localK charK baseK closureK towerK groupΔ finiteΔ
variable {B L hw hg hc} {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}
  {R : TameResultant B.k D.datum E.endoscopicDatum}
  (W : B.MeasuredBranch.{u,t,v'} L hw hg hc x R)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  (hx : J.Sections m x)

private theorem unit : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure W.K) := by
  have : CharP (SeparableClosure W.K) p :=
    charP_of_injective_algebraMap (algebraMap W.K (SeparableClosure W.K)).injective p
  rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure W.K) p]

/-- The integral regular parameter of this particular branch. -/
def parameter : RegularParameter W.δ (ρ.comp (B.twist.d.comp W.P.deck)) S :=
  (W.P.evaluation hx R W.simple).parameter W.unit

theorem represents :
    E.endoscopicChart.Represents (point B.data.T (W.P.values x)) (W.parameter hx) :=
  (W.P.evaluation hx R W.simple).represents W.unit

theorem integral : (W.parameter hx).Integral :=
  (W.P.evaluation hx R W.simple).parameter_integral W.unit

theorem common : ∃ m, W.X.CommonMass (W.parameter hx) (W.X.character (W.parameter hx)) m :=
  W.mass _ (W.represents hx) (W.integral hx)

/-- A measured local factor with the degree and restriction map of the chart. -/
def factor (he : InvariantFrame σ e) (hv : TransverseMomentStatement.{t,v',a,b,c,w} W.δ p) :
    L.LocalFactor.{u,t,v'} hw hg hc :=
  W.X.factorOfSimple W.P.degree W.P.positive (W.common hx).choose_spec he W.tame hv
    (toralOrbit_surjective S (W.parameter hx).val).choose_spec (W.integral hx)
    B.data.T R (W.represents hx) W.simple

end MeasuredBranch

/-- The retained place and the positions in a nonempty list of auxiliary places. -/
def branchPartition (n : ℕ) : PlacePartition (Option (Fin (n + 1))) where
  keep := {none}
  remove := Set.range some
  disjoint := Set.disjoint_left.mpr (by
    rintro _ h ⟨i, rfl⟩
    exact Option.some_ne_none i h)
  keep_nonempty := ⟨none, rfl⟩
  remove_nonempty := ⟨some 0, 0, rfl⟩

end DiagonalModel

variable (hv : ∀ {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharP K p] {Δ : Type v'} [Group Δ] [Finite Δ]
    (δ : UnramifiedQuotient K Δ), TransverseMomentStatement.{t,v',a,b,c,w} δ p)

namespace DiagonalModel
variable (B : E.DiagonalModel π r) (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
  {Z : ToralPoint D (SeparableClosure F)} {N : ℕ} (J : B.Jet Z N)

/-- The comparison on the full set, with all auxiliary parameters calculated
from the same sections as the retained expansion. -/
def BranchProduct (R : TameResultant B.k D.datum E.endoscopicDatum) : Prop :=
  ∃ m x, ∃ hx : J.Sections m x,
    ∃ (W : B.MeasuredBranch.{u,t,v'} L hw hg hc x R)
      (Ws : List (B.MeasuredBranch.{u,t,v'} L hw hg hc x R)),
    ∀ b, B.Represents x b → b.Integral →
      LocalData.LocalFactor.Whole he
        ((W :: Ws).map fun Y => Y.factor hx he (hv Y.δ)) h hi b (branchPartition Ws.length)

theorem sectionEquation_of_branchProduct (hl : B.Liftable J)
    (hf : LocalFaceModelStatement.{u,v,a,b,c} π p)
    (hp : ∀ R, B.BranchProduct hv L hw hg hc he h hi J R) :
    B.SectionEquation J L := by
  have : CharP B.k p := (algebraMap B.k F).charP (algebraMap B.k F).injective p
  have hW : IsUnit (Nat.card D.datum.weylGroup : B.k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff B.k p]
  obtain ⟨R⟩ := E.exists_resultant hW
  obtain ⟨m, x, hx, W, Ws, whole⟩ := hp R
  obtain ⟨b, hb, hi'⟩ := hl.lift m x hx
  exact ⟨m, x, hx, b, hb, hi', LocalData.LocalFactor.equation he _ h hi b _ hf (whole b hb hi')⟩

end DiagonalModel

/-- Descent of the full product comparison on the diagonal pencils, assuming
the local face models and transverse moment formula. -/
theorem LocalData.standard_of_branchProducts (L : E.LocalData A π e)
    (hf : ∀ (Q : UnramifiedStage F) [CharP Q.K p] (π' : UnramifiedQuotient Q.K Γ),
      LocalFaceModelStatement.{u,v,a,b,c} π' p)
    (large : ∀ (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ)
      (hc : E.HasChamber) (he : InvariantFrame σ e),
      ∀ r : ℕ, ∀ [NeZero r], 1 < r → (¬ p ∣ r) → Nat.card Γ ∣ r →
      ∀ N : ℕ, ∃ q : ℕ, ∀ (Q : UnramifiedStage F) [CharP Q.K p],
        q < residueCardinality Q.K → InfinityCartan D (ResidueField Q.K) →
        ∀ {π' : UnramifiedQuotient Q.K Γ} (T : E.LocalData A π' e)
          (h : T.U.Normalized) (hi : ∀ i, (T.Ui i).Normalized)
          (B : E.DiagonalModel π' r) (Z : ToralPoint D (SeparableClosure Q.K)) (J : B.Jet Z N),
        B.Liftable J → ∀ R, B.BranchProduct hv T hw hg hc he h hi J R) :
    StandardLocalIdentity L p := by
  apply L.standard_of_sections p
  intro hw hg hc he r _ hr hp hd N
  obtain ⟨q, hq⟩ := large hw hg hc he r hr hp hd N
  refine ⟨q, ?_⟩
  intro Q _ hQ hC π' T h hi B Z J hl
  exact B.sectionEquation_of_branchProduct hv T hw hg hc he h hi J hl (hf Q π')
    (hq Q hQ hC T h hi B Z J hl)

end Langlands.Endoscopy.Weighted.RootInduction
