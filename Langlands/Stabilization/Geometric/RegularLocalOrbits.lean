import Langlands.Stabilization.Geometric.OrbitalHaarFactors
import Langlands.Stabilization.Geometric.LeviHeightHaar
import Langlands.Stabilization.Geometric.SL2CentralSeparationProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.Endoscopy.Weighted.ToralOrbitRational
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Strongly regular points as measured local arguments -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.Ordinary.RationalTest
open Langlands.Endoscopy.Weighted.TorusFixedOrbit MeasureTheory
open scoped CategoryTheory.MonObj Classical

universe u
namespace Langlands.Stabilization.Geometric
open OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_secondCountable place_locallyCompact
  orbitMeasurableSpace orbitBorelSpace

namespace Component.StronglyRegular

variable {k : Type u} [Field k] [CharZero k] {C : Component k} {x : C.points}
    (hx : C.StronglyRegular x)

def torus (hx : C.StronglyRegular x) : CommGroupScheme (Spec (CommRingCat.of k)) :=
  { (Descent.fullCentralizer C.reductive x).group with comm := hx.2.isCommMonObj }

def inclusion (hx : C.StronglyRegular x) : hx.torus.toGrp ⟶ C.G :=
  (Descent.fullCentralizer C.reductive x).hom

theorem represents : (C.G.pointCentralizer x).IsRepresentedBy hx.inclusion :=
  (Descent.fullCentralizer C.reductive x).represents

theorem fixed (Z : Over (Spec (CommRingCat.of k))) (t : Z ⟶ hx.torus.X) :
    (conjugationSchemeAction C.G).act (t ≫ hx.inclusion.hom.hom) (toUnit Z ≫ x) = toUnit Z ≫ x := by
  have ht : t ≫ hx.inclusion.hom.hom ∈ (C.G.pointCentralizer x).carrier Z := by
    rw [← hx.represents.2]
    exact ⟨t,rfl⟩
  rw [pointCentralizer,SchemeAction.mem_stabilizer] at ht
  exact ht

theorem maximal : IsMaximalTorus hx.inclusion := by
  refine isMaximalTorus_of_torusCentralizer_eq hx.2
    (Descent.fullCentralizer C.reductive x).closed
    (le_antisymm ?_ (range_le_torusCentralizer hx.inclusion))
  have hx' : x ∈ (SubgroupFunctor.range hx.inclusion).carrier (𝟙_ _) := by
    rw [hx.represents.2,mem_pointCentralizer,toUnit_unique (toUnit _) (𝟙 _),Category.id_comp]
  obtain ⟨s,hs⟩ := SubgroupFunctor.mem_range.mp hx'
  intro Z y hy
  rw [hx.represents.2,mem_pointCentralizer,← hs]
  have h := (hy Z (𝟙 Z) (toUnit Z ≫ s)).eq
  simpa only [Category.id_comp,Category.assoc] using h

include hx in
theorem commutative : IsMulCommutative (twistedCentralizer (MonoidHom.id _) x) := by
  have lift (g : twistedCentralizer (MonoidHom.id _) x) :
      ∃ t : rationalPoints hx.torus.toGrp, rationalPoints.map hx.inclusion t = g.val := by
    have hg : g.val ∈ (C.G.pointCentralizer x).carrier (𝟙_ _) := by
      rw [mem_pointCentralizer,toUnit_unique (toUnit _) (𝟙 _),Category.id_comp]
      have e : g.val⁻¹ * x * g.val = x := g.property
      rw [mul_assoc,inv_mul_eq_iff_eq_mul] at e
      exact e.symm
    rw [← hx.represents.2] at hg
    exact SubgroupFunctor.mem_range.mp hg
  refine ⟨⟨fun g h => Subtype.ext ?_⟩⟩
  obtain ⟨s,hs⟩ := lift g
  obtain ⟨t,ht⟩ := lift h
  rw [Subgroup.coe_mul,Subgroup.coe_mul,← hs,← ht,← map_mul,← map_mul,mul_comm]

include hx in
theorem closed [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    IsClosed (TwistedOrbit (ContinuousMulEquiv.refl _) x) := by
  have h := isClosed_range_act_of_torus C.reductive (conjugationSchemeAction C.G)
    hx.maximal x hx.fixed
  have he : TwistedOrbit (ContinuousMulEquiv.refl _) x =
      Set.range (fun g : C.points => (conjugationSchemeAction C.G).act g x) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨g⁻¹,?_⟩
      change (conjugationSchemeAction C.G).act g⁻¹ x = _
      rw [conjugationSchemeAction_act,inv_inv]
      rfl
    · rintro ⟨g,rfl⟩
      refine ⟨g⁻¹,?_⟩
      change g⁻¹⁻¹ * x * g⁻¹ = (conjugationSchemeAction C.G).act g x
      rw [conjugationSchemeAction_act]
      rw [inv_inv]
  rw [he]
  exact h

end Component.StronglyRegular

variable {F : Type u} [Field F] [NumberField F] (G : GlobalKGroup F)
    {v : Place F} {j : (G.localGroup v).Index} {x : ((G.localGroup v).component j).points}

attribute [local instance] pointSigma pointSigma_borel in
theorem regular_measure (hx : ((G.localGroup v).component j).StronglyRegular x) :
    Nonempty (QuotientMeasure x) := by
  let H := ((G.localGroup v).component j).points
  let A := twistedCentralizer (MonoidHom.id _) x
  have hc : IsClosed (A : Set H) := isClosed_centralizer_id x
  have : LocallyCompactSpace A := hc.locallyCompactSpace
  have : SecondCountableTopology A := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hmod (g : H) : Measure.modularCharacter g = 1 := by
    obtain ⟨i,hi⟩ := index_surjective G v j
    have hloc : ∃ C : Component F, Nonempty (ComponentLocalization C ((G.localGroup v).component j)) :=
      ⟨G.component i,hi ▸ ⟨(G.localization v).component i⟩⟩
    obtain ⟨_,⟨a⟩⟩ := hloc
    exact HeightHaar.component_modular a g
  have hr := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one hmod
    (Measure.haar : Measure H)
  have hrA : (Measure.haar : Measure A).IsMulRightInvariant := by
    apply (forall_measure_preimage_mul_right_iff _).mp
    intro g S _
    rw [show (fun a : A => a * g) = (fun a => g * a) from
      funext fun a => hx.commutative.is_comm.comm a g]
    exact measure_preimage_mul _ _ _
  obtain ⟨ν,hν⟩ := compatibleMeasureExists A hc (Measure.haar : Measure H) (Measure.haar : Measure A)
  exact ⟨⟨ν,hν.nonzero,hν.regular,hν.right_invariant⟩⟩

open Langlands.Global.AdelicGroupPoints

private local instance (w : FinitePlace F) : ValuativeRel (AtPlace F (.inr w)) :=
  (CompletionPadic.topologicalData w).valuativeRel
private local instance (w : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr w)) :=
  (CompletionPadic.topologicalData w).localField

variable {w : FinitePlace F} {a : (G.localGroup (.inr w)).Index}
    {y : ((G.localGroup (.inr w)).component a).points}

def measuredFinite (hy : ((G.localGroup (.inr w)).component a).StronglyRegular y)
    (m : QuotientMeasure y) : FinitePlaceOrbit ((G.localGroup (.inr w)).component a).points where
  y := y
  m := m
  integrable f := by
    let θ := ContinuousMulEquiv.refl ((G.localGroup (.inr w)).component a).points
    let : MeasurableSpace (LeftQuotient (twistedCentralizer θ y)) := borel _
    let : BorelSpace (LeftQuotient (twistedCentralizer θ y)) := ⟨rfl⟩
    exact @twistedOrbitFunction_integrable_of_isClosed _ _ _ θ y
      inferInstance inferInstance inferInstance inferInstance hy.closed _ _ m.ν
      m.regular.toIsFiniteMeasureOnCompacts f f.continuous f.hasCompactSupport

end Langlands.Stabilization.Geometric
