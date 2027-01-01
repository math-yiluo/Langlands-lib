import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberRefinement
import Langlands.Representation.Archimedean.CoverOppositeModularIntegrability
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalWeightConull

/-! # Determination on Levi components by generic slices -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.ChamberComponent

open Langlands.RealReductive _root_.MeasureTheory
open private oppositePair_oppositePair from Langlands.Representation.Archimedean.CoverOppositeModularIntegrability

universe u v b
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B P : ParabolicPair R} {V : Type b} [TopologicalSpace V] [T2Space V]

/-- For functions with the same right covariance, equality on the opposite
radical determines equality throughout the identity component. -/
theorem extend_connected (P : ParabolicPair R) {F F' : G → V} (hf : Continuous F)
    (hf' : Continuous F')
    (hcov : ∀ x y : G, y ∈ P.inducingSubgroup → F x = F' x → F (x * y) = F' (x * y))
    (hn : ∀ n ∈ P.oppositePair.nilradicalSubgroup, F n = F' n)
    (g : G) (hg : g ∈ Subgroup.connectedComponentOfOne G) : F g = F' g := by
  let H := Subgroup.connectedComponentOfOne G
  let : ConnectedSpace ↥H :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : G)))
  let := R.identityComponent.t2Space
  let := R.identityComponent.locallyCompactSpace
  let := R.identityComponent.secondCountableTopology
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haar
  have he : (fun x : H => F x) =ᵐ[μ] fun x : H => F' x := by
    filter_upwards [P.componentPair.ae_mem_range_oppositeCellMap μ
      R.identityComponent.isInnerType_of_connectedSpace] with x hx
    obtain ⟨n,hnx⟩ := hx
    have hy := (P.componentPair_inducing ((n : H)⁻¹ * x)).mp (QuotientGroup.eq.mp hnx)
    have hnn : (n.val : G) ∈ P.oppositePair.nilradicalSubgroup := by
      rw [← P.oppositePair.componentPair_nilradical_map]
      exact ⟨n.val,(le_of_eq P.componentPair.coverNbar_id) n.property,rfl⟩
    have hh := hcov (n.val : G) ((n.val : G)⁻¹ * (x : G)) hy (hn _ hnn)
    rwa [mul_inv_cancel_left] at hh
  exact congrFun (Measure.eq_of_ae_eq he (hf.comp continuous_subtype_val)
    (hf'.comp continuous_subtype_val)) ⟨g,hg⟩

variable {U : Subgroup G} {χ : U →* ℂˣ} {k z : G}

omit [TopologicalSpace V] [T2Space V] in
private theorem agree_radical (h : GenericPosition B χ k) (s : B.StandardFace P.oppositePair)
    (w : P.zeroLeviSubgroup) (hw : (w : G) ∈ R.maximalCompact) (hp : (w : G) ∈ B.parabolicSubgroup)
    (he : z⁻¹ * (w : G) ∈ B.zeroLeviSubgroup) {F F' : G → V}
    (hc : ∀ x y : G, y ∈ B.zeroLeviSubgroup → F x = F' x → F (x * y) = F' (x * y))
    (hs : ∀ n : U, F ((n : G)⁻¹ * (k * z)) = F' ((n : G)⁻¹ * (k * z)))
    (n : U) (m : P.zeroLeviSubgroup)
    (hm : m ∈ (innerPair h.minimal s).oppositePair.nilradicalSubgroup) :
    F ((n : G)⁻¹ * k * (w : G) * (m : G)) = F' ((n : G)⁻¹ * k * (w : G) * (m : G)) := by
  let a := k * (w : G)
  have ha : a * (m : G) * a⁻¹ ∈ U :=
    ((h.mul_chamber_stabilizer hw hp).radical _).mpr (inner_radical_le h.minimal s hm)
  let u : U := ⟨a * (m : G) * a⁻¹,ha⟩
  have e := hc _ _ he (hs (u⁻¹ * n))
  have eq : ((↑(u⁻¹ * n) : G)⁻¹ * (k * z)) * (z⁻¹ * (w : G)) =
      (n : G)⁻¹ * k * (w : G) * (m : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, u, a]
    group
  rwa [eq] at e

/-- A slice at `k * z` suffices for all arguments `n⁻¹ * k * m` with `m` in
the flag class of `z` when comparison is preserved by the two right actions. -/
theorem agree_on_class (h : GenericPosition B χ k) (s : B.StandardFace P.oppositePair)
    (hk : z ∈ R.maximalCompact) (hp : z ∈ B.parabolicSubgroup)
    {F F' : G → V} (hf : Continuous F) (hf' : Continuous F')
    (hc : ∀ x y : G, y ∈ B.zeroLeviSubgroup → F x = F' x → F (x * y) = F' (x * y))
    (hm : ∀ (x : G) (y : P.zeroLeviSubgroup), y ∈ (innerPair h.minimal s).inducingSubgroup →
      F x = F' x → F (x * (y : G)) = F' (x * (y : G)))
    (hs : ∀ n : U, F ((n : G)⁻¹ * (k * z)) = F' ((n : G)⁻¹ * (k * z)))
    (n : U) (m : P.zeroLeviSubgroup)
    (he : (QuotientGroup.mk z : G ⧸ flagSubgroup B) = QuotientGroup.mk (m : G)) :
    F ((n : G)⁻¹ * k * (m : G)) = F' ((n : G)⁻¹ * k * (m : G)) := by
  obtain ⟨w,hw,hq,he',hw'⟩ := compare_representatives h.minimal s hk hp m he
  let a := (n : G)⁻¹ * k * (w : G)
  have hcont : Continuous (fun x : P.zeroLeviSubgroup => a * (x : G)) :=
    continuous_const.mul continuous_subtype_val
  have hcov (x y : P.zeroLeviSubgroup) (hy : y ∈ (innerPair h.minimal s).inducingSubgroup)
      (hx : F (a * (x : G)) = F' (a * (x : G))) :
      F (a * (↑(x * y) : G)) = F' (a * (↑(x * y) : G)) := by
    rw [Subgroup.coe_mul, ← mul_assoc]
    exact hm _ _ hy hx
  have e := extend_connected (innerPair h.minimal s) (hf.comp hcont) (hf'.comp hcont) hcov
    (agree_radical h s w hw hq he' hc hs n) _ hw'
  simpa only [Function.comp_apply, a, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
    mul_inv_cancel_left] using e

variable [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem locallyCompact_U (h : GenericPosition B χ k) : LocallyCompactSpace U := by
  have := R.locallyCompactSpace
  have he : (U : Set G) = (fun g => k⁻¹ * g * k) ⁻¹' (B.nilradicalSubgroup : Set G) :=
    Set.ext h.mem_iff
  have hu : IsClosed (U : Set G) := he.symm ▸ B.isClosed_nilradicalSubgroup.preimage
    ((continuous_const.mul continuous_id).mul continuous_const)
  exact hu.locallyCompactSpace

/-- The full generic cell of the minimal inducing pair for a chosen position. -/
def sliceCell (h : GenericPosition B χ k) : JacquetCell U := by
  let := locallyCompact_U h
  exact h.full Measure.haar inferInstance

theorem generic_sliceCell (h : GenericPosition B χ k) :
    GenericCell B B.oppositePair (sliceCell h) χ := by
  have e := oppositePair_oppositePair B
  refine ⟨h.minimal,?_,?_,h.compact,h.radical,h.continuous,h.unitary,h.generic⟩
  · rw [e]
    exact ⟨⟨le_rfl,fun _ hx => hx.2.le⟩⟩
  · rw [B.oppositePair.coverNbar_id,e]
    rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.ChamberComponent
