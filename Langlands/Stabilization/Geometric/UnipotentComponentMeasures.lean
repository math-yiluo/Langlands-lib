import Langlands.Stabilization.Geometric.UnipotentSystemSeries
import Langlands.Stabilization.Geometric.UnipotentInducedMeasure
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Quotient measures on the component representatives -/

noncomputable section
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical
set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace OrbitalLift.QuotientMeasure

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {x : H} (m : OrbitalLift.QuotientMeasure x) (g : H)

/-- Move the quotient measure by the map induced by left translation by
`g⁻¹`, so the new representative is `g⁻¹ * x * g`. -/
def move : OrbitalLift.QuotientMeasure (twistedConj (MonoidHom.id H) g x) := by
  let θ := MonoidHom.id H
  let y := twistedConj θ g x
  letI := borel (LeftQuotient (twistedCentralizer θ x))
  have : BorelSpace (LeftQuotient (twistedCentralizer θ x)) := ⟨rfl⟩
  letI := borel (LeftQuotient (twistedCentralizer θ y))
  have : BorelSpace (LeftQuotient (twistedCentralizer θ y)) := ⟨rfl⟩
  let e := twistedQuotientConj θ g x
  refine ⟨m.ν.map e, (Measure.map_ne_zero_iff e.measurable.aemeasurable).mpr m.nonzero,
    (Measure.Regular.map_iff e).mpr m.regular, ?_⟩
  intro h
  have hc : Continuous (Langlands.Induction.quotientRight (twistedCentralizer θ y) h) :=
    (continuous_id.mul_const h).quotient_map' _
  refine ⟨hc.measurable, ?_⟩
  have he : Langlands.Induction.quotientRight (twistedCentralizer θ y) h ∘ e =
      e ∘ Langlands.Induction.quotientRight (twistedCentralizer θ x) h := by
    funext p
    induction p using Quotient.inductionOn with
    | h a =>
      change Quotient.mk _ (g⁻¹ * a * h) = Quotient.mk _ (g⁻¹ * (a * h))
      rw [mul_assoc]
  rw [Measure.map_map hc.measurable e.measurable, he, ← Measure.map_map e.measurable
    (m.invariant h).measurable, (m.invariant h).map_eq]

theorem move_integrable (f : H → ℂ) :
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
    let y := twistedConj (MonoidHom.id H) g x
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) y))
    Integrable (twistedOrbitFunction (MonoidHom.id H) y f) (m.move g).ν ↔
      Integrable (twistedOrbitFunction (MonoidHom.id H) x f) m.ν := by
  let θ := MonoidHom.id H
  let y := twistedConj θ g x
  let := borel (LeftQuotient (twistedCentralizer θ x))
  have : BorelSpace (LeftQuotient (twistedCentralizer θ x)) := ⟨rfl⟩
  let := borel (LeftQuotient (twistedCentralizer θ y))
  have : BorelSpace (LeftQuotient (twistedCentralizer θ y)) := ⟨rfl⟩
  let e := (twistedQuotientConj θ g x).toMeasurableEquiv
  refine (integrable_map_equiv e (twistedOrbitFunction θ y f) (μ := m.ν)).trans ?_
  have he : twistedOrbitFunction θ y f ∘ e = twistedOrbitFunction θ x f := by
    funext p
    induction p using Quotient.inductionOn with
    | h a =>
      change f (twistedConj θ (g⁻¹ * a) (twistedConj θ g x)) = f (twistedConj θ a x)
      rw [twistedConj_mul, mul_inv_cancel_left]
  rw [he]

theorem move_eval (f : H → ℂ) :
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) x))
    let y := twistedConj (MonoidHom.id H) g x
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id H) y))
    orbitalIntegral y (m.move g).ν f = orbitalIntegral x m.ν f := by
  let θ := MonoidHom.id H
  let y := twistedConj θ g x
  let := borel (LeftQuotient (twistedCentralizer θ x))
  have : BorelSpace (LeftQuotient (twistedCentralizer θ x)) := ⟨rfl⟩
  let := borel (LeftQuotient (twistedCentralizer θ y))
  have : BorelSpace (LeftQuotient (twistedCentralizer θ y)) := ⟨rfl⟩
  exact twistedOrbitalIntegral_twistedQuotientConj θ g x m.ν f

end OrbitalLift.QuotientMeasure

open Descent
open scoped CategoryTheory.MonObj
attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type u}

theorem DistributionBasis.OrbitalRatio.of_class_eq {i j : G.Index}
    {x : Z.domain S (G.indices S i)} {y : Z.domain S (G.indices S j)}
    {m : OrbitalLift.QuotientMeasure x} {a : ℂˣ} {c d : ζ.OrbitalClass S}
    (h : D.OrbitalRatio c m a)
    (he : (⟨i,ConjClasses.mk x.val⟩ : Σ k, ConjClasses (G.ComponentPoints S (G.indices S k))) =
      ⟨j,ConjClasses.mk y.val⟩)
    (hd : Z.orbit (Z.domain S) (G.indices S j) y.val = d.val) :
    ∃ n : OrbitalLift.QuotientMeasure y, D.OrbitalRatio d n a := by
  obtain rfl : i = j := congrArg Sigma.fst he
  have hc := ConjClasses.mk_eq_mk_iff_isConj.mp (eq_of_heq (Sigma.mk.inj he).2)
  obtain ⟨u,hu⟩ := isConj_iff.mp hc
  obtain ⟨g,hg⟩ := (Z.heightCorrection T.arch).conjugator (G.indices S i) x.val y.val
    (fun v => isConj_iff.mpr ⟨u v, congrFun hu v⟩)
  have hcd : d = c := by
    apply Subtype.ext
    rw [← hd]
    apply Z.orbit_eq_of_point (x := ⟨G.indices S i,y.val⟩)
    rw [← h.represents]
    refine ⟨1,g,congrArg (Sigma.mk (G.indices S i)) ?_⟩
    rw [map_one, one_mul, hg]
  subst d
  have hy : y = twistedConj (MonoidHom.id _) g⁻¹ x := by
    apply Subtype.ext
    rw [twistedConj_apply, inv_inv]
    exact hg.symm
  subst y
  let j := G.indices S i
  let : ∀ v : S, TopologicalSpace ((G.localGroup v.val).component (j v)).points :=
    fun v => ((G.localGroup v.val).component (j v)).pointTopology
  let : ∀ v : S, IsTopologicalGroup ((G.localGroup v.val).component (j v)).points :=
    fun v => ((G.localGroup v.val).component (j v)).isTopologicalGroup_points
  have : IsTopologicalGroup (Z.domain S j) := inferInstanceAs
    (IsTopologicalGroup ↥(Z.domain S j))
  exact ⟨m.move g⁻¹,hd,fun f => (m.move_integrable g⁻¹ _).mpr (h.integrable f),
    fun f => (m.move_eval g⁻¹ _).trans (h.value_eq f)⟩

namespace UnipotentSeries

variable (P : UnipotentSeries D B) (i : G.Index)

/-- Restrict the rational indexing to one component. -/
def componentLabel : ↥(UnipotentIndices G S i) ↪ B where
  toFun b := P.labels.symm ⟨⟨i,b.val⟩,(UnipotentIndices.mem_iff _).mp b.property⟩
  inj' _ _ h := Subtype.ext (eq_of_heq (Sigma.mk.inj
    (congrArg Subtype.val (P.labels.symm.injective h))).2)

abbrev componentFinite [Fintype B] : Fintype ↥(UnipotentIndices G S i) :=
  Fintype.ofInjective _ (P.componentLabel i).injective

variable (hb : UnipotentBoundedStatement.{u})

theorem componentMeasure (b : ↥(UnipotentIndices G S i)) :
    ∃ n, (UnipotentIndices.orbit b ζ hb T.arch).HasOrbitalRatio D n
      (P.P.ratio (P.componentLabel i b)) := by
  let k := P.componentLabel i b
  refine (P.P.realizes k).of_class_eq (i := (P.P.rep k).i) (j := i)
    (y := (UnipotentIndices.orbit b ζ hb T.arch).heightPoint) ?_ (RationalOrbit.represents_heightPoint (UnipotentIndices.orbit b ζ hb T.arch))
  have he : (P.P.rep k).unipotentFactorClass = ⟨i,b.val⟩ :=
    (P.tag k).symm.trans (congrArg Subtype.val (P.labels.apply_symm_apply _))
  change (⟨(P.P.rep k).i,ConjClasses.mk (G.rationalAt S (P.P.rep k).i
    ((P.P.rep k).s⁻¹ * (P.P.rep k).x))⟩ : Σ j, ConjClasses (G.ComponentPoints S (G.indices S j))) = _ at he
  rw [P.identity k, inv_one, one_mul] at he
  rw [← UnipotentIndices.mk_rep b] at he
  exact he

/-- Use the transported measures with exactly the original ratios. -/
def componentRatios : UnipotentIndices.Ratios D i hb T.arch where
  measure b := (P.componentMeasure i hb b).choose
  ratio b := P.P.ratio (P.componentLabel i b)
  realizes b := (P.componentMeasure i hb b).choose_spec

end UnipotentSeries
end Langlands.Stabilization.Geometric
