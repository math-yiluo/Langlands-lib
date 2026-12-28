import Langlands.Stabilization.Geometric.Descent.DerivedIdentity
import Langlands.Stabilization.Geometric.Descent.ProjectedRows

/-! # Extraction with the derived labels, at one and away from the centre -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {P : DerivedSystem M}
    {I : Set (EllipticCase.{0,0,0,0} F)} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {h : G.toMultipleGroup.IsQuasiSplit}

namespace CharacterReduction

variable {e : A.ΔE} {B : StableBase A e} {K : Levels (G.component B.i).G}
    {hK : HyperspecialOutside S K} {hu : χ.TrivialOnBoundedOutside S}
    {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}

/-- Require grouping only at tests separating the target on the residual
 expansion and on the same discrete set that bounds other projected masses. -/
structure SeparatedExpansion (X : CharacterReduction M V D A)
    {Y : StableSum W (X.fixed W.b) B} (O : Y.PlainOrbits) (R : QuotientChoices Q)
    (Ω : Set T.space) where
  indices : Set A.ΔE
  rows : X.ProjectedExpansion O R (Ω ∩ projectedTests (X.fixed W.b) e indices)
  same : rows.support = indices

end CharacterReduction

namespace DerivedPair

set_option maxHeartbeats 1000000 in
/-- The identity-fibre data at one pair of derived labels. The expansion
 uses the plain coefficients throughout. -/
structure IdentityData (W : M.Resolved) (I : Set (EllipticCase.{0,0,0,0} F))
    (J : DerivedPair P A h) (a : ↥J.plain.labels) where
  base : StableBase A (J.bijection a).val.val
  level : Levels (G.component base.i).G
  good : HyperspecialOutside S level
  trivial : χ.TrivialOnBoundedOutside S
  m : (base.period good trivial).Volume
  volume : LiftVolume m
  reduction : CharacterReduction M volume J.basis A
  covered : reduction.aux.Covered W.b I
  periods : reduction.aux.InvariantPeriods m W.b
  data : StableSum W (reduction.fixed W.b) base
  pairs : data.DerivedPairs P
  choices : QuotientChoices Q
  expansion : reduction.SeparatedExpansion (data.derivedOrbits pairs) choices T.adm
  transport : StableBase.Term.IdentityTransport
    (pairs (base.unipotentOrigin (J.bijection a).val.property).fibre
      (by rw [(base.unipotentOrigin (J.bijection a).val.property).indicator data]; exact one_ne_zero)) J
  invariant : ∀ u ∈ ((data.derivedOrbits pairs).atOne (J.bijection a).val.property).tests.adm,
    (transport.E.left W.b).invariantForm elliptic u =
      (transport.E.right W.b).invariantForm elliptic (transport.E.basis.test u)

variable {J : DerivedPair P A h} {a : ↥J.plain.labels}

set_option maxHeartbeats 800000 in
theorem IdentityData.compare (U : IdentityData W I J a)
    (hM : M.Inputs) (ih : InductionHypothesis G I)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived) (hv : A.LocalVariation elliptic) :
    (J.plainC W).bEll h a.val.val = (J.fixedC W).bEll h (J.bijection a).val.val := by
  have he := (J.bijection a).val.property
  have ha := A.admissibleΔE_of_identity _ ((A.mem_ΔEunipSupport_iff_part _).mp he.1)
  obtain ⟨g, hg, hs⟩ := U.reduction.isolate_projected W hv ha _ U.expansion.rows.discrete
  obtain ⟨hne, f, hp, hf, ht, L, N, hn⟩ :=
    U.expansion.rows.extract hsc ⟨hg, by rwa [← U.expansion.same]⟩ hs
  exact N.derived_compare hM ih U.covered U.periods hp hg hf ht hn hsc hne a rfl he
    U.transport U.invariant

/-- Formula (2.14) on the complete derived subset for one central datum. -/
theorem compares_of_identity (hM : M.Inputs) (ih : InductionHypothesis G I)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived) (hv : A.LocalVariation elliptic)
    (H : ∀ a, Nonempty (IdentityData W I J a)) : J.Compares W := by
  intro a
  obtain ⟨U⟩ := H a
  exact U.compare hM ih hsc hv

end DerivedPair

namespace CharacterReduction.SeparatedExpansion

variable {e : A.ΔE} {B : StableBase A e} {K : Levels (G.component B.i).G}
    {hK : HyperspecialOutside S K} {hu : χ.TrivialOnBoundedOutside S}
    {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {X : CharacterReduction M V D A} {Y : StableSum W (X.fixed W.b) B}
    {J : Y.DerivedPairs P} {R : QuotientChoices Q}
    (H : X.SeparatedExpansion (Y.derivedOrbits J) R (liftable V D A))

include H in
/-- Formula (2.9) in quotient normalization at a noncentral index, assuming
 comparison only for the strictly smaller contributing descendants. -/
theorem noncentral (hM : M.Inputs) (ih : InductionHypothesis G I)
    (hc : X.aux.Covered W.b I) (hI : X.aux.InvariantPeriods m W.b)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hv : VariesAway q A (liftable V D A)) (ha : A.admissibleΔE e)
    (hn : ¬ CentralΔE q A e) (hdim : DescendantDimensionStatement.{0})
    (lower : ∀ d hd, StrictlySmaller (Y.term d hd).H G → (J d hd).Compares W) :
    Y.QuotientFormula R := by
  obtain ⟨g, hg, hs⟩ := X.isolate_projected_away W hv ha hn _ H.rows.discrete
  obtain ⟨hne, f, hp, hf, ht, L, N, hz⟩ := H.rows.extract hsc ⟨hg, by rwa [← H.same]⟩ hs
  exact N.quotientFormula hM ih hc hI hp hg.1 hf ht hz hsc hne
    (Y.compares_of_smaller J hdim hn lower)

end CharacterReduction.SeparatedExpansion
end Langlands.Stabilization.Geometric.Descent
