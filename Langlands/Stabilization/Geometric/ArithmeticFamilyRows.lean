import Langlands.Stabilization.Geometric.ArithmeticOrbitRows
import Langlands.Stabilization.Geometric.UnipotentFamilyColumns
import Langlands.Stabilization.Geometric.ArithmeticRankInduction

/-! # Geometric comparison from arithmetic rows on the same blocks -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe s z

namespace Langlands.Stabilization.Geometric.CoefficientSystem.Resolved

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}} {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}

namespace RawFamilies.IdentityFamily

variable {S : Finset (Place F)} {P : X.RawFamilies}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})

/-- A common choice of positions for measuring the extension rows and
comparing the original factors. The exceptional set is per identity case. -/
def OrbitTests (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches) : Prop :=
  ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v),
    ∃ (O : (D.aux hi c).OrbitPositions (D.level hi c v h)
        (fun e => D.level hi (D.down hi c e) v (k e)))
      (W : O.Blocks (D.sources hi c v h k) X),
      Submodule.span ℂ (W.familyTests v (D.testLaws hi c v h k transferRows (hm c.member))
        (D.stability hi c v h transferRows)) = ⊤ ∧
      Nonempty O.GlobalOrders ∧ ∀ b, Nonempty (W.ArithmeticOrbit v b)

theorem globalRows_of_orbits (hc : ConjugacyMeasureStatement.{0})
    (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches) (hu : D.OrbitTests hi hm) :
    D.GlobalRows hi := by
  intro B a c
  filter_upwards [hu c] with v hv
  intro h k
  obtain ⟨O,W,ht,ho,hw⟩ := hv h k
  refine ⟨O,W,OrbitPositions.Blocks.columns_of_families c.identity ht,ho,fun b => ?_⟩
  obtain ⟨Z⟩ := hw b
  exact ⟨Z.globalRow P (D.members hi c v h) (fun e => D.members hi (D.down hi c e) v (k e)) hc⟩

end RawFamilies.IdentityFamily

namespace InductiveData

variable (T : X.InductiveData.{s,z} hl hr)

/-- The matching in the column tests uses the very transfers used in
constructing the trace comparisons at the bounded levels. -/
theorem simultaneous_of_orbits (hs : M.Inputs) (hc : ConjugacyMeasureStatement.{0})
    (hm : UnipotentInducedMeasureStatement.{0,0,0,0,0})
    (hint : UnipotentInterpolationStatement.{0,0,0})
    (ht : ∀ n ih, (T.family n ih).OrbitTests unipotentInduction
      (fun hb => (T.shifts n ih hb).transfer)) :
    (∃! b, M.IsSolution b) ∧ ∀ b, M.IsSolution b → ∀ i : ↥M.settings,
      (M.families i (b i)).UnipotentComparison ∧ (M.families i (b i)).EllipticComparison :=
  T.simultaneous hs hc hm hint fun n ih =>
    (T.family n ih).globalRows_of_orbits unipotentInduction hc
      (fun hb => (T.shifts n ih hb).transfer) (ht n ih)

end InductiveData
end Langlands.Stabilization.Geometric.CoefficientSystem.Resolved
