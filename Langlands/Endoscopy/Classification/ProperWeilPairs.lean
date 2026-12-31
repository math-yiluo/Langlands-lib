import Langlands.Endoscopy.Classification.ProperWeilWeights

/-! # Ordered product formulas in Weil characters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection SimultaneousTransfer Langlands.Weil.Local
open Parameter Parameter.LocalKind CoTempered Langlands.Correspondence
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe t v k i r o a
variable {p : ℕ} [Fact p.Prime] {F E : PadicField.{t} p}
    {K : Option (Quadratic (localWeilGroup F))} {x : Key K}
local instance weilPairTopology (E : PadicField.{t} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology

theorem UnitChart.Realizes.characters {C : ECR.Catalog.{t,v,k}} {e : ReciprocityCandidate E}
    {q : localWeilGroup E →* C.U} {U : UnitChart E C} (hu : U.Realizes e q) :
    ∀ η, C.character η → Continuous (η.comp q) := by
  intro η hη
  have he : η.comp q = (LocalFactor.RankOne.weilCharacter E e (U.quasi η hη)).toMonoidHom := by
    apply MonoidHom.ext
    intro z
    change η (q z) = η (U.units (reciprocityHom E e z))
    rw [hu]
  rw [he]
  exact (LocalFactor.RankOne.weilCharacter E e (U.quasi η hη)).continuous

namespace PacketTable.Transfers.Operators
open OrderedCuts
variable {B : PacketTable.{t,v,k,i,t,max t r,o} K} {D : B.Transfers.{t,v,k,i,t,max t r,o,a}}
    {R : D.Operators} {s : A (B.P x).I} {b : B.C.Block}
    {U : UnitChart E B.C} {ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    {e : ReciprocityCandidate E} {q q' : localWeilGroup E →* B.C.U}

/-- Ordered orbital identities using prescribed continuous Weil characters. -/
structure WeilIntegrals (R : D.Operators) (e : ReciprocityCandidate E)
    (weights : WeilWeights E B.C)
    (ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier)
    (q : B.Presentation x) {s : Packet.A (B.P x).I} {b : B.C.Block}
    (A : D.FactorPair s (project q.keep s) b) where
  ambient : SliceChart.{t,v,k,i,t,r,o,a} R q
  factor : SliceChart.{t,v,k,i,t,r,o,a} R A.presentation
  single : ambient.Single b
  measure : single.Normalized
  factorMeasure : (A.single factor).Normalized
  upper : D.OrderedCuts x s
  lower : D.OrderedCuts q.residual (project q.keep s)
  orbits : PairOrbits ambient A factor upper lower (A.weilWeight factor single (ι _) e weights)
  descent : upper.Descent
  upperMatches : upper.Realizes
  lowerMatches : lower.Realizes

/-- One aligned placement per non-simple representative. -/
def WeilPairs (R : D.Operators) (x : Key K) (e : ReciprocityCandidate E)
    (weights : WeilWeights E B.C)
    (ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier) : Prop :=
  ∀ s, ¬ B.SimpleSides x s → ∃ (q : B.Presentation x) (j : Fin q.t) (δ : ZMod 2),
    q.t = 1 ∧ q.Together s δ ∧ D.PairAlignment s (project q.keep s) (q.gl j) δ ∧
    ∀ A : D.FactorPair s (project q.keep s) (q.gl j), A.side = δ →
      Nonempty (WeilIntegrals.{t,v,k,i,r,o,a} R e weights ι q A) ∧ A.TopTests R

theorem WeilIntegrals.nonempty_iff (hu : U.Realizes e q)
    (hc : ∀ η, B.C.character η → Continuous (η.comp q))
    {P : B.Presentation x} (A : D.FactorPair s (project P.keep s) b) :
    Nonempty (WeilIntegrals.{t,v,k,i,r,o,a} R e (WeilWeights.pull q hc) ι P A) ↔
      Nonempty (PairIntegrals.{t,v,k,i,r,o,a} R U ι P A) := by
  constructor
  · rintro ⟨J⟩
    refine ⟨J.ambient,J.factor,J.single,J.measure,J.factorMeasure,J.upper,J.lower,?_,
      J.descent,J.upperMatches,J.lowerMatches⟩
    rw [← A.weilWeight_eq J.factor J.single (ι _) hc hu]
    exact J.orbits
  · rintro ⟨J⟩
    refine ⟨J.ambient,J.factor,J.single,J.measure,J.factorMeasure,J.upper,J.lower,?_,
      J.descent,J.upperMatches,J.lowerMatches⟩
    rw [A.weilWeight_eq J.factor J.single (ι _) hc hu]
    exact J.orbits

theorem WeilPairs.iff_matrix (hu : U.Realizes e q)
    (hc : ∀ η, B.C.character η → Continuous (η.comp q)) :
    WeilPairs.{t,v,k,i,r,o,a} R x e (WeilWeights.pull q hc) ι ↔
      MatrixPairs.{t,v,k,i,r,o,a} R x U ι := by
  unfold WeilPairs MatrixPairs
  simp only [WeilIntegrals.nonempty_iff hu hc]

/-- The criterion only needs the line determinants, not uniqueness of the unit map. -/
theorem WeilPairs.iff_of_lines
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    (h : B.LineDeterminants ρ q) (h' : B.LineDeterminants ρ q') (hl : B.BoundedLines ρ)
    (hs : Function.Surjective q) (hc : ∀ η, B.C.character η → Continuous (η.comp q))
    (hc' : ∀ η, B.C.character η → Continuous (η.comp q')) :
    WeilPairs.{t,v,k,i,r,o,a} R x e (WeilWeights.pull q hc) ι ↔
      WeilPairs.{t,v,k,i,r,o,a} R x e (WeilWeights.pull q' hc') ι := by
  rw [h.pull_eq h' hl e hs hc hc']

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
