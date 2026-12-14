import Langlands.Shimura.Unitary.HarrisClozelChartVolume
import Langlands.Shimura.Unitary.HarrisClozelChartRepresentatives
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.RegularTransferMeasures

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open NumberField MeasureTheory MeasureTheory.Measure TopologicalSpace Topology
open scoped TensorProduct ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open Langlands.BaseChange KottwitzLocal KottwitzUnramified TraceFormula UnitaryFundamentalLemma
open Langlands.QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section OrbitalMeasures
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {τ : G →* G} {X : Set G}

/-- Extend right invariant Haar measures on the centralizers to a system of orbital measures. -/
def orbitalMeasuresOfHaar (hτ : Continuous τ) (mu : Measure G) [mu.IsHaarMeasure]
    [mu.IsMulRightInvariant] (m : ∀ x : X, Measure (twistedCentralizer τ x.val))
    (hm : ∀ x, (m x).IsHaarMeasure) (hr : ∀ x, (m x).IsMulRightInvariant) :
    RegularOrbitalMeasures τ mu X := by
  have hq (x : X) : let _ := hr x;
      CompatibleMeasureExists (twistedCentralizer τ x.val) mu (m x) := by
    have hc := isClosed_twistedCentralizer τ hτ x.val
    let _ : LocallyCompactSpace (twistedCentralizer τ x.val) := hc.locallyCompactSpace
    let _ : SecondCountableTopology (twistedCentralizer τ x.val) :=
      IsEmbedding.subtypeVal.secondCountableTopology
    have := hm x
    have := hr x
    exact compatibleMeasureExists _ hc mu (m x)
  exact ⟨m, fun x => (hq x).choose, hm, hr, fun x => (hq x).choose_spec⟩

omit [SecondCountableTopology G] in
/-- The quotient measure of an orbital system agrees with any compatible measure at the
same point with the same centralizer normalization. -/
theorem orbitalMeasures_quotient_eq (hτ : Continuous τ) {mu : Measure G}
    (o : RegularOrbitalMeasures τ mu X) (x : X) {m : Measure (twistedCentralizer τ x.val)}
    [m.IsMulRightInvariant] (he : m = o.centralizer x)
    {ν : Measure (LeftQuotient (twistedCentralizer τ x.val))}
    (hν : IsCompatible _ mu m ν) : o.quotient x = ν := by
  subst m
  have := o.haar x
  exact IsCompatible.unique (isClosed_twistedCentralizer τ hτ x.val) (o.compatible x) hν

end OrbitalMeasures

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  {gamma : UnitaryPoints p D}

/-- Orbital measures for all points of the stable class and all its twisted preimages,
normalized by a single prescribed tangent volume. -/
theorem exists_chartOrbitalMeasures [LocallyCompactSpace (UnitaryPoints p D)]
    [SecondCountableTopology (UnitaryPoints p D)] [LocallyCompactSpace (LinearPoints K n p)]
    [SecondCountableTopology (LinearPoints K n p)] (ht : Continuous (chartTwist c))
    (hreg : IsUnitaryRegularSemisimple c gamma) (V : UnitaryTangentVolume gamma)
    (mF : Measure (UnitaryPoints p D)) (mU : Measure (LinearPoints K n p))
    [mF.IsHaarMeasure] [mF.IsMulRightInvariant] [mU.IsHaarMeasure] [mU.IsMulRightInvariant] :
    ∃ (oF : RegularOrbitalMeasures (MonoidHom.id (UnitaryPoints p D)) mF {x | IsUnitaryStablyConjugate gamma x})
      (oU : RegularOrbitalMeasures (chartTwist c) mU {δ | IsUnitaryNormOf c gamma δ}),
      (∀ x : {x | IsUnitaryStablyConjugate gamma x}, V.AssociatedUnitaryHaar x.val (oF.centralizer x)) ∧
      (∀ δ : {δ | IsUnitaryNormOf c gamma δ}, V.AssociatedLinearHaar c δ.val (oU.centralizer δ)) := by
  obtain ⟨mu, -, hF, hU⟩ := exists_transportedHaar_of_regular c gamma hreg V
  have h₁ (x : {x | IsUnitaryStablyConjugate gamma x}) :
      ∃ m, V.AssociatedUnitaryHaar x.val m := by
    obtain ⟨⟨h, hh⟩, he⟩ := hF x.val x.property
    obtain ⟨e, -, -, hm, -⟩ := he h hh
    exact ⟨_, hm⟩
  have h₂ (δ : {δ | IsUnitaryNormOf c gamma δ}) :
      ∃ m, V.AssociatedLinearHaar c δ.val m := by
    obtain ⟨⟨h, hh⟩, he⟩ := hU δ.val δ.property
    obtain ⟨e, -, hm, -⟩ := he h hh
    exact ⟨_, hm⟩
  choose a ha using h₁
  choose b hb using h₂
  exact ⟨orbitalMeasuresOfHaar (τ := MonoidHom.id (UnitaryPoints p D)) (X := {x | IsUnitaryStablyConjugate gamma x}) continuous_id mF a
    (fun x => (ha x).1) (fun x => (ha x).2.1),
    orbitalMeasuresOfHaar (X := {δ | IsUnitaryNormOf c gamma δ}) ht mU b (fun δ => (hb δ).1) (fun δ => (hb δ).2.1), ha, hb⟩

end Langlands.Shimura.HarrisClozel
