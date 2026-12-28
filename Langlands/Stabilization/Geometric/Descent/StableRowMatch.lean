import Langlands.Stabilization.Geometric.Descent.PlainStableProjection
import Langlands.Stabilization.Geometric.Descent.StableRowEntries
import Langlands.Stabilization.Geometric.Descent.TamagawaIso

/-! # Comparison of a plain stable summand with a translated entry -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient CentralPeriod GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} {Y : StableSum W C B} {O : Y.PlainOrbits}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {g : T.space} {L : O.Test V g} {R : QuotientChoices Q}
    {d : B.Fibre} {hd : (Y.rep d).indicator ≠ 0}

/-- Arithmetic comparison before multiplication by any descendant coefficient. -/
theorem StableSum.QuotientComparison.weight (H : Y.QuotientComparison R)
    (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) :
    (Y.term d hd).weight Y.choice = (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt := by
  let U := Y.term d hd
  let j := U.E.center.embed U.l ≫ U.E.iso.hom
  let p := descendantι (Q.component (q.index B.i)).reductive (Y.rep d).image (q.map B.i)
  have hj : j ≫ p = q.globalKernel.embed B.i := by
    unfold j
    rw [Category.assoc]
    exact U.E.center_embed_comp
  have hr := H.ambient.ratio (H.neutral d hd) p hj (H.restrict d hd)
  have he : R.ratio (Y.rep d).sectionAt =
      (tamagawaFactor Y.choice : ℂ) * (tamagawaFactor U.choice : ℂ)⁻¹ := by
    unfold QuotientChoices.ratio
    split
    · exact hr
    · next hn => exact (hn (Y.rep d).matchesAt.1).elim
  rw [he]
  exact mul_assoc _ _ _

private theorem indicator_one {d : B.Fibre} (p : B.Representative d) (h : p.indicator ≠ 0) :
    p.indicator = 1 := ite_eq_left ((stableIndicator_ne_zero_iff _ _ _).mp h)

namespace TrivialQuotient.PlainStableRows

variable {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {N : CoefficientFamilies.{0,0,0,0} D} (P : PlainStableRows W N)
    (L : O.Test V g) (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) (b : D.ΔE)

/-- Geometric data for one label of a translated plain expansion. The
 bounded class is determined by the plain lift and the projected row. -/
structure Placement (P : PlainStableRows W N) (L : O.Test V g)
    (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0) (b : D.ΔE) where
  stable : b ∈ N.Δell ∧ D.admissibleΔE b
  t : P.Lifts ⟨b, stable⟩
  component : (P.base ⟨b, stable⟩).i = B.i
  projects : let Z := P.base ⟨b, stable⟩
    (⟨q.indicesAt S (G.indices S Z.i), q.pointsAt S (G.indices S Z.i) Z.x⟩ : Q.Points S) =
      ⟨Q.indices S (q.index B.i), B.x⟩
  outer : (P.project ⟨b, stable⟩ t B component projects).val.outer = d
  label : ↥(O.orbit d hd).labels

namespace Placement

variable {P L d hd b} (J : P.Placement L d hd b)

abbrev a : {a // a ∈ N.Δell ∧ D.admissibleΔE a} := ⟨b, J.stable⟩

abbrev term := P.term J.a J.t

def entry : L.Entry d hd :=
  ⟨(P.project J.a J.t B J.component J.projects).val.inner (Y.rep d) (L.lift d hd) J.outer, J.label⟩

/-- Only plain data on the two descendant models are compared. The germ
 condition specifies the value at the translating unit of the bounded class. -/
structure Match (σ : L.Section d hd) (z : normOne q.globalKernel S) (f : U.space) where
  models : (J.term.H.component J.term.l).G ≅ ((Y.term d hd).H.component (Y.term d hd).l).G
  transport : EllipticTransport M J.term.slice.D (O.orbit d hd).basis
  left : J.term.slice.C = transport.left W.b
  right : (O.orbit d hd).C = transport.right W.b
  invariant : ∀ v ∈ J.term.slice.U.adm, (transport.left W.b).invariantForm elliptic v =
    (transport.right W.b).invariantForm elliptic (transport.basis.test v)
  coordinate : transport.basis.endoscopic J.term.a.val = J.label.val.val
  germ : ∃ v, J.term.slice.J.ambientGerm D .stable f =
    J.term.slice.J.descendantGerm J.term.slice.D .stable v ∧
    σ.testValue z J.entry = (O.orbit d hd).basis.stableUnip J.label.val
      (transport.basis.test v) * weight (ζ := χ) z

namespace Match

variable {J} {σ : L.Section d hd} {z : normOne q.globalKernel S} {f : U.space}
    (H : J.Match σ z f)

include H in
theorem coefficient : J.term.slice.C.bEll ⟨J.term.l, J.term.slice.descendant⟩ J.term.a.val =
    (O.orbit d hd).coefficient J.label := by
  have ha := J.term.slice.D.admissibleΔE_of_identity _
    ((J.term.slice.D.mem_ΔEunipSupport_iff_part _).mp J.term.a.property.1)
  have hc := H.transport.stable W.solves H.invariant ⟨J.term.l, J.term.slice.descendant⟩
    J.term.a.val ha
  rw [H.coordinate] at hc
  unfold StableBase.Term.PlainOrbit.coefficient
  rw [H.left, H.right]
  exact hc

include H in
theorem evaluation : D.endoscopic b f * weight (ζ := χ) z = σ.testValue z J.entry := by
  obtain ⟨v, hv, ht⟩ := H.germ
  have he : (O.orbit d hd).basis.endoscopic (H.transport.basis.endoscopic J.term.a.val)
      (H.transport.basis.test v) = J.term.slice.D.endoscopic J.term.a.val v :=
    H.transport.basis.extended J.term.a.val.1 J.term.a.val.2 v
  rw [H.coordinate] at he
  rw [ht]
  apply congrArg (· * weight (ζ := χ) z)
  refine Eq.trans ?_ he.symm
  have hg := J.term.slice.R.transport_eval (E := J.term.slice.D.endoscopic J.term.a.val)
    (show J.term.slice.D.endoscopic J.term.a.val ∈ Set.range J.term.slice.D.stableUnip
      from ⟨J.term.a, rfl⟩) hv
  exact (congrArg (fun r => r f) J.term.decomposition).trans hg

include H in
theorem arithmetic (hr : Y.QuotientComparison R) :
    J.term.weight (P.data J.a).choice = (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt := by
  rw [← hr.weight d hd]
  have ha := tamagawaFactor_iso (G.component (P.base J.a).i).reductive (G.component B.i).reductive
    (P.data J.a).choice Y.choice (eqToIso (congrArg (fun i => (G.component i).G) J.component))
  have ht := tamagawaFactor_iso
    (IsConnectedReductive.of_iso J.term.E.iso.symm (J.term.H.component J.term.l).reductive)
    (IsConnectedReductive.of_iso (Y.term d hd).E.iso.symm
      ((Y.term d hd).H.component (Y.term d hd).l).reductive)
    J.term.choice (Y.term d hd).choice (J.term.E.iso.symm ≪≫ H.models ≪≫ (Y.term d hd).E.iso)
  change ((P.data J.a).rep J.t.val).indicator * (tamagawaFactor (P.data J.a).choice : ℂ) *
    (tamagawaFactor J.term.choice : ℂ)⁻¹ = (Y.rep d).indicator * (tamagawaFactor Y.choice : ℂ) *
      (tamagawaFactor (Y.term d hd).choice : ℂ)⁻¹
  rw [ha, ht, indicator_one _ J.t.property, indicator_one _ hd]

include H in
theorem weighted (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hr : Y.QuotientComparison R) :
    N.residualTerm elliptic f b * weight (ζ := χ) z = σ.value R z J.entry := by
  change N.residualTerm elliptic f J.a.val * _ = _
  rw [residual_eq hp hsc J.t f]
  change J.term.weight (P.data J.a).choice *
    J.term.slice.C.bEll ⟨J.term.l, J.term.slice.descendant⟩ J.term.a.val * D.endoscopic b f * _ = _
  rw [H.arithmetic hr, H.coefficient, mul_assoc, H.evaluation, mul_assoc]
  rfl

end Match
end Placement

variable {L d hd}

/-- Pointwise comparison data for a finite part of the translated expansion.
 The coverage condition only concerns nonzero terms of the plain orbit. -/
structure MatchedRow (σ : L.Section d hd) (R : QuotientChoices Q)
    (z : normOne q.globalKernel S) (f : U.space) (s : Finset D.ΔE) where
  place : ∀ b : ↥s, P.Placement L d hd b.val
  injective : Function.Injective fun b => (place b).entry
  covers : Function.support (σ.value R z) ⊆ Set.range fun b => (place b).entry
  compare : ∀ b, (place b).Match σ z f

namespace MatchedRow

variable {P} {σ : L.Section d hd} {z : normOne q.globalKernel S}
    {f : U.space} {s : Finset D.ΔE} (H : P.MatchedRow σ R z f s)

include H in
theorem group (hp : P.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hr : Y.QuotientComparison R) :
    (∑ b ∈ s, N.residualTerm elliptic f b) * weight (ζ := χ) z = L.row R d z :=
  σ.row_of_embedding R z s _ ⟨fun b => (H.place b).entry, H.injective⟩ H.covers
    (fun b => (H.compare b).weighted hp hsc hr)

end MatchedRow
end TrivialQuotient.PlainStableRows
end Langlands.Stabilization.Geometric.Descent
