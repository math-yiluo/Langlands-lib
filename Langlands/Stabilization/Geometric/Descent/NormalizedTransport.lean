import Langlands.Stabilization.Geometric.Descent.OrbitRatios
import Langlands.Stabilization.Geometric.UnipotentCellIntegrals

/-! # Transport between normalized measures at conjugate points -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {q : GlobalCentralExtension G Q} {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {k : H.Indices S} {d : LocalDescendant q x k}

/-- At a fixed point, the ratio relative to a basis element determines the measure. -/
def DeterminesMeasure (D : DistributionBasis ζ S T) (k : H.Indices S) : Prop :=
  ∀ {y : Z.domain S k} {m n : OrbitalLift.QuotientMeasure y} {c : ζ.OrbitalClass S} {r : ℂˣ},
    D.OrbitalRatio c m r → D.OrbitalRatio c n r → m = n

namespace LocalDescendant

attribute [local instance] orbitMeasurable

variable {l : localLifts q x} {y z : Z.domain S k}
    {m : OrbitalLift.QuotientMeasure y} {n : OrbitalLift.QuotientMeasure z}

/-- Postcompose transport by a change of representative in the target orbit. -/
def OrbitalTransport.moveTarget (P : d.OrbitalTransport l m n) (g : Z.domain S k) :
    d.OrbitalTransport l m (n.move g) := by
  let θ := MonoidHom.id (Z.domain S k)
  have : BorelSpace (OrbitSpace z) := ⟨rfl⟩
  have : BorelSpace (OrbitSpace (twistedConj θ g z)) := ⟨rfl⟩
  let e := (twistedQuotientConj θ g z).toMeasurableEquiv
  have hp : MeasurePreserving e n.ν (n.move g).ν := ⟨e.measurable, rfl⟩
  refine ⟨P.change.trans e, hp.comp P.preserves, ?_⟩
  intro p
  rw [← P.conjugates p]
  have he (a : OrbitSpace z) : orbitPoint (twistedConj θ g z) (e a) = orbitPoint z a := by
    induction a using Quotient.inductionOn with
    | h v =>
      change twistedConj θ (g⁻¹ * v) (twistedConj θ g z) = twistedConj θ v z
      rw [twistedConj_mul, mul_inv_cancel_left]
  exact congrArg (fun a : Z.domain S k => d.pointsEquiv a.val) (he (P.change p))

/-- Replace the transported endpoint by another lift with its label and ratio. -/
theorem OrbitalTransport.changeTarget {a b : UnipotentLift D k}
    (P : d.OrbitalTransport l m a.measure) (hu : DeterminesMeasure D k)
    (hb : b.DetectsConjugacy) (he : a.label = b.label) (hr : a.ratio = b.ratio) :
    Nonempty (d.OrbitalTransport l m b.measure) := by
  obtain ⟨v, hv⟩ := isConj_iff.mp (a.isConj_of_label_eq b hb he)
  obtain ⟨g, hg⟩ := (Z.heightCorrection T.arch).conjugator k a.point.val b.point.val
    (fun w => isConj_iff.mpr ⟨v w, congrFun hv w⟩)
  have hy : b.point = twistedConj (MonoidHom.id _) g⁻¹ a.point := by
    apply Subtype.ext
    rw [twistedConj_apply, inv_inv]
    exact hg.symm
  have ho : a.orbit = b.orbit := D.orbital.injective (congrArg Subtype.val he)
  have hn : D.OrbitalRatio b.orbit (a.measure.move g⁻¹) b.ratio := by
    refine ⟨?_, fun f => (a.measure.move_integrable g⁻¹ _).mpr (a.normalized.integrable f), ?_⟩
    · rw [← hy, b.normalized.represents]
    · intro f
      rw [← ho, ← hr]
      exact (a.measure.move_eval g⁻¹ _).trans (a.normalized.value_eq f)
  suffices ∀ {w : Z.domain S k} (t : OrbitalLift.QuotientMeasure w), w = b.point →
      D.OrbitalRatio b.orbit t b.ratio → Nonempty (d.OrbitalTransport l m t) →
        Nonempty (d.OrbitalTransport l m b.measure) from
    this _ hy.symm hn ⟨P.moveTarget g⁻¹⟩
  rintro w t rfl ht hP
  rwa [← hu ht b.normalized]

/-- Equal ratios and conjugacy up to the local descendant suffice for transport. -/
theorem transport_of_conjugateAt
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))
    (hu : DeterminesMeasure D k) {a b : UnipotentLift D k}
    (ha : d.Transportable a) (hb : b.DetectsConjugacy)
    (hc : d.ConjugateAt l.val a b) (hr : a.ratio = b.ratio) :
    Nonempty (d.OrbitalTransport l a.measure b.measure) := by
  obtain ⟨c, _, ⟨P⟩⟩ := ha l
  have he := (d.translatedLabel_iff h l a b ha hb).mpr hc
  have hp := P.orbitalRatio h (a := a.label) (b := c.label) rfl rfl a.normalized c.normalized
  exact P.changeTarget hu hb (hp.1.symm.trans he) (hp.2.symm.trans hr)

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
