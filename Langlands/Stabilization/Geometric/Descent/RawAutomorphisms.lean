import Langlands.Stabilization.Geometric.Descent.RationalLiftAutomorphism
import Langlands.Stabilization.Geometric.Descent.RationalTransport
import Langlands.Stabilization.Geometric.UnipotentCellIntegrals

/-! # Action of rational automorphisms on measured unipotent orbits -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open Ordinary.RationalTest GeometricTests LocalDescendant
attribute [local instance] Component.pointTopology component_group partTopology
  GlobalCentralTorus.domain_group orbitMeasurable

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {q : GlobalCentralExtension G Q} {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {k : H.Indices S} {y z : Z.domain S k}

local instance tupleMeasurable (H : GlobalKGroup F) (S : Finset (Place F)) (k : H.Indices S) :
    MeasurableSpace (H.ComponentPoints S k) := borel _

/-- Push the quotient measure onto the conjugacy class in the full group of local points. -/
def orbitMeasure (m : OrbitalLift.QuotientMeasure y) : Measure (H.ComponentPoints S k) :=
  m.ν.map (fun p => (orbitPoint y p).val)

private theorem measurable_point (y : Z.domain S k) :
    Measurable (fun p => (orbitPoint y p).val) := by
  have : BorelSpace (OrbitSpace y) := ⟨rfl⟩
  have : BorelSpace (H.ComponentPoints S k) := ⟨rfl⟩
  have hc : Continuous (orbitPoint y) := by
    apply continuous_quot_lift
    change Continuous (fun p : Z.domain S k => p⁻¹ * y * p)
    exact (continuous_inv.mul continuous_const).mul continuous_id
  exact (continuous_subtype_val.comp hc).measurable

theorem LocalDescendant.OrbitalTransport.map_orbitMeasure
    {d : LocalDescendant q x k} {l : localLifts q x}
    {m : OrbitalLift.QuotientMeasure y} {n : OrbitalLift.QuotientMeasure z}
    (P : d.OrbitalTransport l m n) :
    (orbitMeasure m).map (d.liftAut l) = orbitMeasure n := by
  have : BorelSpace (H.ComponentPoints S k) := ⟨rfl⟩
  rw [orbitMeasure, orbitMeasure, ← P.preserves.map_eq,
    Measure.map_map (d.liftAut_continuous l).measurable (measurable_point y),
    Measure.map_map (measurable_point z) P.change.measurable]
  apply congrArg (fun f => m.ν.map f)
  funext p
  exact (congrArg d.pointsEquiv.symm (P.conjugates p)).symm.trans
    (d.pointsEquiv.symm_apply_apply _)

/-- An arithmetic condition on the raw unipotent coefficients of a single group.
It refers only to the action on the group and equality of transported orbit measures. -/
def RawInvariant.AutomorphismInvariant (a : RawInvariant ζ S) (i : H.Index)
    (hb : UnipotentBoundedStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) : Prop :=
  ∀ (σ : (H.component i).G ≅ (H.component i).G), Z.embed i ≫ σ.hom = Z.embed i →
    Continuous (localizedEnd S σ.hom) → ∀ {u v : (H.component i).points}
      (hu : (H.component i).Unipotent u) (hv : (H.component i).Unipotent v),
    let y := RationalOrbit.pure ζ hb hS hu
    let z := RationalOrbit.pure ζ hb hS hv
    ∀ (m : OrbitalLift.QuotientMeasure y.heightPoint) (n : OrbitalLift.QuotientMeasure z.heightPoint),
      (orbitMeasure m).map (localizedEnd S σ.hom) = orbitMeasure n → a z n = a y m

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} (X : InvariantTerm.{u,v,w,r} A e) {a : RawInvariant X.character S}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}

theorem InvariantTerm.rawConjugation_of_automorphism
    (ha : RawInvariant.AutomorphismInvariant a X.l hb hS) : X.RawConjugation a hb hS := by
  intro g l hl u v hu hv y z m n P
  obtain ⟨σ, hσ, he⟩ := X.rational_liftAut g l hl
  have heq : ⇑(localizedEnd S σ.hom) = ⇑(X.d.liftAut l) := funext he
  apply ha σ hσ _ hu hv m n
  · rw [heq]
    exact P.map_orbitMeasure
  · rw [heq]
    exact X.d.liftAut_continuous l

end Langlands.Stabilization.Geometric.Descent
