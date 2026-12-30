import Langlands.Endoscopy.TwistedAubert.RowInduction
import Langlands.Endoscopy.TwistedAubert.SupportCells
import Langlands.Representation.Geometric.ParabolicSupportOrbitEvaluation
import Langlands.Representation.Geometric.ParabolicOrbitIntegralComparison

/-! # Orbit restriction and integration for a whole support piece -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
namespace Langlands.Endoscopy.TwistedAubert.RowAssignment
open GeneralLinear Geometric Induction HarmonicAnalysis
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n} (x : RowAssignment B C)
    (O : SupportOrder T B C) (i : Fin O.length) (hx : x.cell.val = O.index i)

/-- The orbit integral is taken with a single choice of measures, independent
of the smooth coefficient and of the section. -/
structure OrbitData (T : F.TopologicalData) where
  S : BlockRefinement B
  R : BlockRefinement C
  source : IsIntersectionRefinement (F := F.Carrier) B C x.cell.val.val S
  target : IsIntersectionRefinement (F := F.Carrier) C B x.cell.val.val⁻¹ R
  measures : letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ParabolicOrbitIntegralMeasures F.Carrier B C x.cell.val.val

def orbitData (T : F.TopologicalData) (hn : 0 < n) : x.OrbitData T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let h := padicStandardIntersectionsTheorem p F n hn B C x.cell.val
  exact ⟨h.1.choose,h.2.choose,h.1.choose_spec,h.2.choose_spec,
    (T.parabolicOrbitIntegralMeasures_nonempty B C x.cell.val.val).some⟩

include hx in
theorem representative : letI := T.topology
    O.cells.representative i = permutation n F.Carrier x.cell.val.val := by
  let := T.topology
  rw [hx,O.minimal]

variable (D : x.OrbitData T)

/-- In the support quotient first restrict to the orbit, then use its
normalized integral and finally transport into the target refinement. -/
def supportEquiv :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier),
    ((O.jacquet A).gradedRepresentation i).ρ.Equiv
      (T.normalizedRefinedInduced C D.R
        (x.coefficient T D.S D.R D.source.2.1 D.target.2.1 A).representation) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro A
  let e₁ := Representation.equivOfIso ((parabolicJacquetSupportOrbitIso T B C O.cells i
    (permutation n F.Carrier x.cell.val.val) (x.representative O i hx)).app A)
  let e₂ := twistEquiv (Jacquet.inverseHalfCharacter (T.leviModulus C))
    (T.parabolicOrbitCompactIntegralEquiv B C x.cell.val.val D.measures A)
  let e₃ := T.parabolicOrbitInductionTransportEquiv B C x.cell.val D.S D.R D.source D.target
    A.representation
  exact e₁.trans (e₂.trans e₃)

/-- The orbit integral, evaluated in the original coefficient space. The
inverse half-modulus is included before removing the full Jacquet quotient. -/
def orbitValue :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier),
    CompactFunctions (parabolicOrbitStabilizer F.Carrier B C x.cell.val.val)
      (parabolicOrbitCoefficient F.Carrier B C x.cell.val.val (T.leviHalfModulus B)
        A.representation) → C.Levi F.Carrier → A := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let : MeasurableSpace (QuotientIntegration.LeftQuotient
    (parabolicOrbitNestedIntersection F.Carrier B C x.cell.val.val)) := borel _
  intro A f l
  let e := T.parabolicOrbitNormalizedNestedCoefficientEquiv B C x.cell.val D.S D.R
    D.source D.target A.representation
  let j := CuspidalSupport.fullRefinedJacquetEquiv T B D.S (x.source_full D.S D.source.2.1)
    A.representation
  exact j (e ((Jacquet.inverseHalfCharacter (T.leviModulus C) l : ℂ) •
    AlgebraicIntegral.integral D.measures.quotient
      (T.parabolicOrbitIntegralIntegrand B C x.cell.val.val A f l)))

set_option synthInstance.maxHeartbeats 120000 in
/-- On an upper support representative the comparison computes the orbit
integral of its restriction, simultaneously at all points of the row Levi. -/
theorem supportEquiv_eval :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup C
    let t := parabolicInductionSupportFiltration.{u,v} T B C O.cells
    ∀ (A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier)) (f : (t.step i.succ).representation A),
    ∃ g : CompactFunctions (parabolicOrbitStabilizer F.Carrier B C x.cell.val.val)
      (parabolicOrbitCoefficient F.Carrier B C x.cell.val.val (T.leviHalfModulus B)
        A.representation),
      (∀ q : C.parabolic F.Carrier, eval _ _ g.val q =
        eval (B.parabolic F.Carrier) (B.inducingRepresentation (T.leviHalfCharacter B)
          A.representation) f.val ((permutation n F.Carrier x.cell.val.val)⁻¹ * q.val)) ∧
      ∀ l : C.Levi F.Carrier,
        (CuspidalSupport.fullRefinedJacquetEquiv T B D.S (x.source_full D.S D.source.2.1)
          A.representation).toLinearEquiv (((x.supportEquiv O i hx D A).toLinearEquiv
            (parabolicJacquetSupportClass T B C O.cells i A f)).val.val l) =
          x.orbitValue D A g l := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.leviTopologicalGroup C
  intro t A f
  obtain ⟨g,hg,he⟩ := parabolicJacquetSupportOrbitIso_on_support T B C O.cells i
    (permutation n F.Carrier x.cell.val.val) (x.representative O i hx) A f
  refine ⟨g,he,fun l => ?_⟩
  let U := T.parabolicOrbitCompactIntegralEquiv B C x.cell.val.val D.measures A
  let V := T.parabolicOrbitInductionTransportEquiv B C x.cell.val D.S D.R D.source D.target
    A.representation
  let j := CuspidalSupport.fullRefinedJacquetEquiv T B D.S (x.source_full D.S D.source.2.1)
    A.representation
  let Z := T.parabolicOrbitNormalizedNestedCoefficientEquiv B C x.cell.val D.S D.R
    D.source D.target A.representation
  refine (congrArg (fun y => j ((V (U y)).val.val l)) hg).trans ?_
  apply congrArg j.toLinearEquiv
  refine (T.parabolicOrbitInductionTransportEquiv_eval B C x.cell.val D.S D.R D.source D.target
    A.representation _ l).trans ?_
  exact congrArg (fun z => Z ((Jacquet.inverseHalfCharacter (T.leviModulus C) l : ℂ) • z))
    (T.parabolicOrbitCompactIntegralEquiv_eval_mk B C x.cell.val.val D.measures A g l)

end Langlands.Endoscopy.TwistedAubert.RowAssignment
