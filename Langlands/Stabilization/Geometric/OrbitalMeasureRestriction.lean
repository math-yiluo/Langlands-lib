import Langlands.Stabilization.Geometric.UnramifiedTensorMeasures
import Langlands.Stabilization.Geometric.UnramifiedProductBasis

/-! Locating a point of a measured orbit from its restricted tests. -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory TopologicalSpace Set
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v

namespace Langlands.Stabilization.Geometric

namespace OrbitalEvaluation

attribute [local instance] measurableSpace

variable {P R : Type u} {X : Type v} [MeasurableSpace X] {π : P → X} {ρ : R → X}
    {T : Submodule ℂ (P → ℂ)} {U : Submodule ℂ (R → ℂ)}
    {L : T →ₗ[ℂ] ℂ} {M : U →ₗ[ℂ] ℂ} {s t : Set X}

theorem weighted_cut (D : OrbitalEvaluation π s L) {f g : T}
    {B : Set X} (hb : MeasurableSet B) (hg : g.val = (π ⁻¹' B).indicator f.val) :
    D.weighted f B = L g := by
  rw [D.weighted_apply f hb,D.eval,hg]

theorem exists_point (D : OrbitalEvaluation π s L) (f : T)
    {B : Set X} (hb : MeasurableSet B) (h : D.weighted f B ≠ 0) :
    ∃ y, π (D.point y) ∈ B ∧ f.val (D.point y) ≠ 0 := by
  by_contra! hn
  have he : (fun y => (π ⁻¹' B).indicator f.val (D.point y)) = fun _ => 0 := by
    funext y
    by_cases hy : D.point y ∈ π ⁻¹' B
    · rw [indicator_of_mem hy,hn y hy]
    · rw [indicator_of_notMem hy]
  exact h (by rw [D.weighted_apply f hb,he,integral_zero,mul_zero])

variable [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]

/-- Compare two parametrizations over one quotient. Only the cuts of
the two fixed tests need to be realized in the test spaces. -/
theorem meet (D : OrbitalEvaluation π s L) (E : OrbitalEvaluation ρ t M)
    (f : T) (g : U) (a : ℂ) (ht : MeasurableSet t) (hn : a * M g ≠ 0)
    (hc : ∀ B : Set X, IsClopen B → ∃ (p : T) (q : U),
      p.val = (π ⁻¹' B).indicator f.val ∧ q.val = (ρ ⁻¹' B).indicator g.val ∧ L p = a * M q) :
    ∃ y, π (D.point y) ∈ t ∧ f.val (D.point y) ≠ 0 := by
  have h (B : Set X) (hb : IsClopen B) : D.weighted f B = (a • E.weighted g) B := by
    obtain ⟨p,q,hp,hq,e⟩ := hc B hb
    rw [smul_apply,smul_eq_mul,D.weighted_cut hb.isOpen.measurableSet hp,
      E.weighted_cut hb.isOpen.measurableSet hq,e]
  have eq : D.weighted f = a • E.weighted g := by
    refine VectorMeasure.ext_of_generateFrom {B : Set X | IsClopen B} h ?_ ?_ (h univ isClopen_univ)
    · exact BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom
    · intro B hb C hc _
      exact IsClopen.inter hb hc
  exact D.exists_point f ht (by rw [eq,smul_apply,smul_eq_mul,E.own g ht]; exact hn)

end OrbitalEvaluation

open OrbitalLift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel
  GlobalKGroup.pointBorel GlobalKGroup.points_borel GlobalKGroup.points_secondCountable

namespace DistributionBasis.OrbitalRatio

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S W : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {d : ζ.OrbitalClass S}
    {j : G.Indices S} {x : Z.domain S j} {m : QuotientMeasure x} {a : ℂˣ}
    (R : D.OrbitalRatio d m a) (hc : ConjugacyMeasureStatement.{u})
    (q : GlobalCentralExtension G Q) (h : W ⊆ S)

def project (Z : GlobalCentralTorus G) (q : GlobalCentralExtension G Q) (h : W ⊆ S)
    (p : Z.Domain S) : Q.Points W :=
  q.projectPoint (G.restrictPoints h (GeometricTests.forgetHeight Z S p))

/-- Push the evaluation of an orbital basis vector to the quotient
at the selected places, retaining its parametrization by the full orbit. -/
def evaluation :
    OrbitalEvaluation (project Z q h) Set.univ (D.invariant (D.orbital d)) := by
  let := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))
  let p := twistedOrbitFunction (MonoidHom.id _) x id
  let point := fun y => (⟨j,p y⟩ : Z.Domain S)
  have he (f : T.space) : f.val ∘ point =
      twistedOrbitFunction (MonoidHom.id _) x (fun b => f.val ⟨j,b⟩) := by
    funext y
    exact Quotient.inductionOn y (fun _ => rfl)
  refine ⟨_,m.ν,point,?_,fun _ => Set.mem_univ _,(a : ℂ)⁻¹,?_,?_⟩
  · have hp : Continuous (fun b : Z.domain S j =>
        G.restrictPoints h (⟨j,b.val⟩ : G.Points S)) := by
      let i : G.Indices W := fun v => j ⟨v.val,h v.property⟩
      let f : Z.domain S j → G.ComponentPoints W i :=
        fun b v => b.val ⟨v.val,h v.property⟩
      have hf : Continuous f := by
        refine continuous_pi fun v => ?_
        have he : Continuous (fun b : G.ComponentPoints S j => b ⟨v.val,h v.property⟩) :=
          continuous_apply (⟨v.val,h v.property⟩ : S)
        exact he.comp continuous_subtype_val
      exact continuous_sigmaMk.comp hf
    exact q.continuous_projectPoint.measurable.comp
      (hp.measurable.comp (m.orbit_embedding hc).measurable)
  · intro f
    rw [he]
    exact R.integrable f
  · intro f
    change D.invariant (D.orbital d) f = (a : ℂ)⁻¹ * ∫ y, (f.val ∘ point) y ∂m.ν
    rw [he]
    change _ = (a : ℂ)⁻¹ * OrbitalLift.value m f
    rw [R.value_eq, inv_mul_cancel_left₀ (Units.ne_zero _)]

theorem evaluation_mem (y : (R.evaluation hc q h).Domain) :
    GeometricTests.forgetHeight Z S ((R.evaluation hc q h).point y) ∈ d.val := by
  rw [← R.represents]
  change LeftQuotient (twistedCentralizer (MonoidHom.id _) x) at y
  induction y using Quotient.inductionOn with
  | h b =>
    refine ⟨1,b⁻¹,?_⟩
    rw [map_one,one_mul,MulAut.conj_apply,Subgroup.coe_inv,inv_inv]
    rfl

end DistributionBasis.OrbitalRatio
end Langlands.Stabilization.Geometric
