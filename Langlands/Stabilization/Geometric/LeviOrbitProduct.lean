import Langlands.Stabilization.Geometric.LeviDomainSupport
import Langlands.Stabilization.Geometric.OrbitalLift
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral
import Langlands.TraceFormula.PiOrbitalProductFormula
import Langlands.TraceFormula.Ordinary.ComponentLocal
import Langlands.AlgebraicGeometry.PointTopology.PointSecondCountabilityProof
import Langlands.Global.AdelesSecondCountable
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Centralizer quotients on the global height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology Topology Set
open scoped Classical CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

namespace OrbitalLift

/-- The left quotient by the ordinary centralizer. -/
abbrev OrbitSpace {H : Type*} [Group H] (x : H) :=
  LeftQuotient (twistedCentralizer (MonoidHom.id H) x)

section Subgroup

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] (D : Subgroup H)
    (hd : IsClosed (D : Set H)) (hc : ∀ g : H, ∃ z ∈ Subgroup.center H, g * z ∈ D)
    (x : D)

private def multiplyCenter (D : Subgroup H) : D × Subgroup.center H →* H where
  toFun a := a.1.val * a.2.val
  map_one' := one_mul _
  map_mul' a b := by
    change a.1.val * b.1.val * (a.2.val * b.2.val) = a.1.val * a.2.val * (b.1.val * b.2.val)
    rw [mul_assoc, ← mul_assoc b.1.val, Subgroup.mem_center_iff.mp a.2.property, mul_assoc, mul_assoc]

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] in
include hc in
private theorem multiplyCenter_onto : Function.Surjective (multiplyCenter D) := by
  intro g
  obtain ⟨z, hz, hg⟩ := hc g
  exact ⟨(⟨g * z, hg⟩, ⟨z⁻¹, (Subgroup.center H).inv_mem hz⟩), mul_inv_cancel_right g z⟩

include hd hc in
private theorem multiplyCenter_open : IsOpenMap (multiplyCenter D) := by
  have hz : IsClosed (Subgroup.center H : Set H) := by
    rw [show (Subgroup.center H : Set H) = ⋂ g : H, {z | g * z = z * g} by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_center_iff]]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  let : SigmaCompactSpace D := hd.sigmaCompactSpace
  let : SigmaCompactSpace (Subgroup.center H) := hz.sigmaCompactSpace
  exact (multiplyCenter D).isOpenMap_of_sigmaCompact (multiplyCenter_onto D hc)
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))

local notation "C" => twistedCentralizer (MonoidHom.id H) x.val
local notation "B" => twistedCentralizer (MonoidHom.id D) x
local notation "incl" => subgroupQuotientMap D C B (mem_centralizer_subgroup_iff D x)

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] in
private theorem forget_center (a : D × Subgroup.center H) :
    leftQuotientMap C (multiplyCenter D a) = incl (leftQuotientMap B a.1) := by
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change a.1.val * a.2.val * a.1.val⁻¹ ∈ C
  rw [Subgroup.mem_center_iff.mp a.2.property, mul_inv_cancel_right, twistedCentralizer_id]
  exact Subgroup.center_le_centralizer _ a.2.property

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] in
include hc in
private theorem incl_surjective : Function.Surjective incl := by
  intro q
  refine Quotient.inductionOn q ?_
  intro g
  obtain ⟨a, rfl⟩ := multiplyCenter_onto D hc g
  exact ⟨leftQuotientMap B a.1, (forget_center D x a).symm⟩

include hd hc in
private theorem incl_open : IsOpenMap incl := by
  intro U hU
  have he : incl '' U = leftQuotientMap C '' (multiplyCenter D ''
      ((fun a : D × Subgroup.center H => leftQuotientMap B a.1) ⁻¹' U)) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction y using Quotient.inductionOn with
      | h g => exact ⟨_, ⟨(g, 1), hy, rfl⟩, forget_center D x (g, 1)⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ha, (forget_center D x a).symm⟩
  rw [he]
  exact (leftQuotient_isOpenQuotientMap C).isOpenMap _ (multiplyCenter_open D hd hc _
    (hU.preimage ((leftQuotient_isOpenQuotientMap B).continuous.comp continuous_fst)))

/-- The subgroup and ambient centralizer quotients agree when any
conjugator can be corrected by a central element. -/
def centralQuotient : OrbitSpace x ≃ₜ OrbitSpace x.val :=
  (Equiv.ofBijective incl ⟨subgroupQuotientMap_injective _ _ _ (mem_centralizer_subgroup_iff D x),
    incl_surjective D hc x⟩).toHomeomorphOfContinuousOpen
    (continuous_subgroupQuotientMap _ _ _ (mem_centralizer_subgroup_iff D x)) (incl_open D hd hc x)

end Subgroup

open Ordinary.RationalTest GeometricTests
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact partTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}

theorem place_secondCountable : (w : Place F) → SecondCountableTopology (AtPlace F w)
  | .inl w => infiniteCompletion_secondCountableTopology F w
  | .inr w => finiteCompletion_secondCountableTopology F w

theorem place_locallyCompact : (w : Place F) → LocallyCompactSpace (AtPlace F w)
  | .inl w => placeCompletion.locallyCompactSpace F (.inl w)
  | .inr w => placeCompletion.locallyCompactSpace F (.inr w)

theorem component_secondCountable {k : Type*} [Field k] [CharZero k]
    [TopologicalSpace k] [IsTopologicalRing k] [SecondCountableTopology k] (A : Component k) :
    SecondCountableTopology A.points := by
  let := component_affine A
  let := component_finiteType A
  let : SecondCountableTopology (RingPoint k A.G.X k) :=
    affineSchemePointSecondCountability k k A.G.X
  exact (rationalPointHomeomorph k A.G.X).isEmbedding.secondCountableTopology

attribute [local instance] place_secondCountable place_locallyCompact component_secondCountable

theorem closed_domain (W : GlobalCentralTorus M) (V : Finset (Place F)) (j : M.Indices V) :
    IsClosed (W.domain V j : Set (M.ComponentPoints V j)) := by
  have core (i : M.Index) (k : M.Indices V) (e : M.indices V i = k) :
      IsClosed ((e ▸ W.componentDomain V i : Subgroup (M.ComponentPoints V k)) :
        Set (M.ComponentPoints V k)) := by
    subst k
    exact W.isClosed_componentDomain V i
  exact core _ _ (M.onto V j).choose_spec

/-- The centralizer quotient of a lift in the height domain identifies
with the full product of the local centralizer quotients. -/
def orbitProduct (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (x : W.domain V j) :
    OrbitSpace x ≃ₜ ∀ v : V, OrbitSpace (x.val v) :=
  (centralQuotient (W.domain V j) (closed_domain W V j) (W.heightCorrection hV j) x).trans
    (piCentralizerQuotientHomeomorph x.val)

@[simp] theorem orbitProduct_mk (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (x g : W.domain V j) :
    orbitProduct hV x (Quotient.mk _ g) = fun v : V => Quotient.mk _ (g.val v) := rfl

end OrbitalLift

end Langlands.Stabilization.Geometric
