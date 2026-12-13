import Langlands.BaseChange.Unitary.SimilitudeLeviProjectedSum
import Langlands.BaseChange.Unitary.SimilitudeLeviTransportedMeasure
import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity

/-! # Realizations and projections of Levi orbital sums -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open MeasureTheory Topology Langlands.GeneralLinear Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped NNReal
open private ordinaryFibre twistedFibre leviOrdinaryFibre leviTwistedFibre from
  Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace SimilitudeModel.borelMeasurableSpace
attribute [local instance] leftQuotient_borelSpace SimilitudeModel.borelSpace

section Realization
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (θ : G →* G) (μ : Measure G) (X : Set G)
  (M : G → Measure G → Prop) (f : G → ℂ)

/-- A value obtained from a family of representatives with integrable orbits
and normalized ambient centralizer images at the representatives. -/
def RealizesOrbitalSum (z : ℂ) : Prop :=
  ∃ (r : ConjugacyRepresentatives θ X) (o : RegularOrbitalMeasures θ μ X),
    (∀ i, M (r.rep i).val ((o.centralizer (r.rep i)).map Subtype.val)) ∧
    (∀ i, Integrable (twistedOrbitFunction θ (r.rep i).val f) (o.quotient (r.rep i))) ∧
    r.signedOrbitalIntegral o (fun _ => 1) f = z

variable {θ μ X M f} {z : ℂ} (h : RealizesOrbitalSum θ μ X M f z)
  {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [MeasurableSpace J] [BorelSpace J] (τ : J →* J) (μJ : Measure J) (Y : Set J)
  (N : J → Measure J → Prop) (g : J → ℂ) (q : ℝ≥0)

include h in
theorem RealizesOrbitalSum.empty (hr : Nonempty (ConjugacyRepresentatives τ Y))
    (hx : ¬ X.Nonempty) (hg : ∀ t, g t = 0) :
    HasOrbitalSum τ μJ Y N g ((q : ℝ) • z) := by
  obtain ⟨r, o, _, _, rfl⟩ := h
  exact hasOrbitalSum_of_empty τ μJ Y N g q r o f hr hx hg

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  [LocallyCompactSpace H] [LocallyCompactSpace J] [LocallyCompactSpace G]
  [SecondCountableTopology H] [SecondCountableTopology J]
  [T2Space H] [T2Space J] [T2Space G] (D : G ≃ₜ* H × J) (σ : H →* H) (μH : Measure H)
  [μH.IsHaarMeasure] [μJ.IsHaarMeasure]

include h in
theorem RealizesOrbitalSum.project (p : OrbitalProductFibre D.symm σ τ θ X Y)
    (hc : Continuous θ) (hμ : μ = (μH.prod μJ).map D.symm)
    (hs : ∀ y ∈ X, ∀ κ, M y κ → ∀ ν, N (D y).2 ν → OrbitalSliceEvaluation D σ μH y q κ ν f g) :
    HasOrbitalSum τ μJ Y N g ((q : ℝ) • z) := by
  obtain ⟨r, o, hm, hf, rfl⟩ := h
  exact hasOrbitalSum_of_product τ μJ Y N g q r o f D σ μH p hc hμ hf
    (fun i => hs _ (r.rep i).property _ (hm i))

end Realization

namespace UnramifiedSimilitudeDatum

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
    (P : StandardLeviShape E.base.unitary) (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (j : E.extension.I) : T2Space (E.extension.B j) := (E.extension.localData j).fieldT2

local notation "PL" => E.upperLeviShape P
local notation "MF" => E.base.standardLevi P
local notation "ML" => E.upper.standardLevi PL
local notation "XF" => leviOrdinaryFibre E P m
local notation "XL" => leviTwistedFibre E P m

/-- The value of the ordinary Levi sum in the ambient reference normalization. -/
abbrev OrdinaryLeviSum (ρ : Measure (E.base.centralizer m.val)) (f : (MF) → ℂ) (z : ℂ) : Prop :=
  RealizesOrbitalSum (MonoidHom.id (MF)) (E.base.leviHaar P) (XF)
    (fun y κ => E.OrdinaryTransported hm ρ y.val (κ.map Subtype.val)) f z

/-- The value of the twisted Levi sum in the ambient reference normalization. -/
abbrev TwistedLeviSum (ρ : Measure (E.base.centralizer m.val)) (f : (ML) → ℂ) (z : ℂ) : Prop :=
  RealizesOrbitalSum (E.leviAction P) (E.upper.leviHaar PL) (XL)
    (fun y κ => E.TwistedTransported hm ρ y.val (κ.map Subtype.val)) f z

theorem continuous_leviAction : Continuous (E.leviAction P) :=
  (E.continuous_action.comp continuous_subtype_val).subtype_mk _

variable (a : SimilitudeRegularFibreChoices E m.val) (o : SimilitudeRegularFibreMeasures E m.val hm a)

theorem ordinaryLeviSum_of_ambient (r : ConjugacyRepresentatives (MonoidHom.id (MF)) (XF))
    (u : RegularOrbitalMeasures (MonoidHom.id (MF)) (E.base.leviHaar P) (XF))
    (e : Fin r.count ≃ Fin a.ordinary.count)
    (he : ∀ i, (a.ordinary.rep (e i)).val = (r.rep i).val.val ∧
      (u.centralizer (r.rep i)).map (fun z => z.val.val) =
        (o.ordinary.centralizer (a.ordinary.rep (e i))).map Subtype.val)
    (f : (MF) → ℂ) (hf : ∀ i, Integrable (twistedOrbitFunction (MonoidHom.id (MF)) (r.rep i).val f)
      (u.quotient (r.rep i))) :
    E.OrdinaryLeviSum P m hm a.reference f (r.signedOrbitalIntegral u (fun _ => 1) f) := by
  refine ⟨r, u, fun i => ?_, hf, rfl⟩
  refine E.ordinaryTransported_levi hm o P (a.ordinary.rep (e i)) (he i).1 ?_
  rw [Measure.map_map measurable_subtype_coe measurable_subtype_coe]
  exact (he i).2

theorem twistedLeviSum_of_ambient (r : ConjugacyRepresentatives (E.leviAction P) (XL))
    (u : RegularOrbitalMeasures (E.leviAction P) (E.upper.leviHaar PL) (XL))
    (e : Fin r.count ≃ Fin a.twisted.count)
    (he : ∀ i, (a.twisted.rep (e i)).val = (r.rep i).val.val ∧
      (u.centralizer (r.rep i)).map (fun z => z.val.val) =
        (o.twisted.centralizer (a.twisted.rep (e i))).map Subtype.val)
    (f : (ML) → ℂ) (hf : ∀ i, Integrable (twistedOrbitFunction (E.leviAction P) (r.rep i).val f)
      (u.quotient (r.rep i))) :
    E.TwistedLeviSum P m hm a.reference f (r.signedOrbitalIntegral u (fun _ => 1) f) := by
  refine ⟨r, u, fun i => ?_, hf, rfl⟩
  refine E.twistedTransported_levi hm o P (a.twisted.rep (e i)) (he i).1 ?_
  rw [Measure.map_map measurable_subtype_coe measurable_subtype_coe]
  exact (he i).2

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
