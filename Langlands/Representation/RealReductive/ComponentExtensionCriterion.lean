import Langlands.Representation.RealReductive.FiniteIndexScalarRecognition
import Langlands.Representation.RealReductive.ComponentExtensionInduction
import Langlands.Representation.RealReductive.ComponentDiscreteSeries
import Langlands.Representation.RealReductive.ConnectedSeriesIntertwiner

/-! # A compact stabilizer test for a scalar extension of a parabolic coefficient -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (τ : HilbertRepresentation.{v,i} P.componentPair.zeroLeviSubgroup)
local notation "M" => P.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => Subgroup.connectedComponentOfOne M
local notation "f" => P.componentZeroLeviInclusion
local notation "j" => P.compactLeviToZeroLevi
set_option maxHeartbeats 2200000

/-- An irreducible constituent of the coefficient on the component pair. -/
def IsComponentConstituent : Prop :=
  τ.IsIrreducible ∧ ∃ i : τ.Space →ₗᵢ[ℂ] σ.Space,
    ∀ x y, i (τ.action x y) = σ.action (f x) (i y)

/-- All compact stabilizers of one connected discrete-series parameter
lie in the indicated subgroup of the ambient group. -/
def HasComponentStabilizerBound (U : Subgroup G) : Prop :=
  ∃ (t : LieSubalgebra ℝ P.zeroLevi.lieAlgebra) (p : t →ₗ[ℝ] ℂ)
    (_ : MeasurableSpace M) (_ : BorelSpace M) (μ : Measure P.zeroLevi.zeroGroup),
    P.zeroLevi.IsCompactCartan t ∧
    P.zeroLevi.HasConnectedDiscreteSeriesParameter P.zeroLevi_zeroGroup_eq_top μ σ t p ∧
    ∀ g ∈ P.zeroLevi.maximalCompact, P.zeroLevi.FixesCartanParameter t p g → (g : G) ∈ U

theorem exists_discreteSeries_componentConstituent (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    ∃ τ : HilbertRepresentation.{v,w} P.componentPair.zeroLeviSubgroup,
      P.IsComponentConstituent σ τ ∧ P.componentPair.zeroLevi.IsIrreducibleDiscreteSeries τ ∧
      τ.IsUnitary := by
  obtain ⟨n,ρ,⟨i,hi,_,hs⟩,hρ⟩ := P.exists_discreteSeries_componentCoefficient σ hd
  let : Nontrivial σ.Space := hd.1.1
  obtain ⟨a⟩ : Nonempty (Fin n) := by
    by_contra! hempty
    obtain ⟨x,hx⟩ := exists_ne (0 : σ.Space)
    obtain ⟨y,hy⟩ := hs x
    change ∑ b, i b (y b) = x at hy
    exact hx (hy.symm.trans (Finset.sum_of_isEmpty _))
  exact ⟨ρ a,⟨(hi a).1,i a,(hi a).2⟩,hρ a⟩

variable {U : Subgroup G} [U.Normal]
local notation "p₀" => MonoidHom.comp (QuotientGroup.mk' U) P.zeroLeviSubgroup.subtype
local notation "V" => MonoidHom.ker p₀

private theorem connected_le_component_kernel (hU : H ≤ U) : D ≤ V := by
  intro g hg
  exact (QuotientGroup.eq_one_iff _).mpr (hU ((continuous_subtype_val.mapsTo_connectedComponent
    (1 : M)) hg))

theorem exists_disjoint_component_of_stabilizer (hU : H ≤ U)
    (hs : P.HasComponentStabilizerBound σ U) :
    ∃ ρ : HilbertRepresentation.{v,w} D, ρ.IsIrreducible ∧ HasNoIntertwinersOutside V ρ.action ∧
      ∃ k : ρ.Space →ₗᵢ[ℂ] σ.Space, ∀ (h : D) z, k (ρ.action h z) = σ.action h (k z) := by
  obtain ⟨t,p,m,b,μ,ht,⟨ρ,hρ,k,hk⟩,hfix⟩ := hs
  have hD := P.connected_le_component_kernel hU
  have h₀ := P.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (P.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan ht)
  exact ⟨ρ,hρ.2.2.2.2.1,intertwiner_eq_zero_of_fixesCartanParameter_mem ht h₀ hρ hD
    (fun g hg hf => (QuotientGroup.eq_one_iff _).mpr (hfix g hg hf)),k,hk⟩

private theorem component_factor (m : P.compactLevi)
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * ((m : R.maximalCompact) : G))
    (v : V) : ∃ x, v.val = f x ∨ v.val = f x * j m := by
  have hv : ((v.val : M) : G) ∈ U := (QuotientGroup.eq_one_iff _).mp v.property
  obtain ⟨x,h|h⟩ := hg ⟨_,hv⟩
  · have hx : ((v.val : M) : G) ∈ H := h.symm ▸ x.property
    exact ⟨⟨⟨v.val,hx⟩,(P.componentPair_zeroLevi _).mpr v.val.property⟩,.inl rfl⟩
  · let y := v.val * (j m)⁻¹
    have hy : (y : G) = x.val := by
      change ((v.val : M) : G) * (((m : R.maximalCompact) : G))⁻¹ = x.val
      rw [show ((v.val : M) : G) = _ from h,mul_inv_cancel_right]
    have hy' : (y : G) ∈ H := hy.symm ▸ x.property
    exact ⟨⟨⟨y,hy'⟩,(P.componentPair_zeroLevi _).mpr y.property⟩,.inr (inv_mul_cancel_right _ _).symm⟩

/-- Any embedded irreducible constituent gives the required model if the
scalar and compact stabilizer tests hold. -/
theorem isComponentExtensionInduction_of_stabilizer [Finite (G ⧸ U)]
    (hU : H ≤ U) (m : P.compactLevi) (hm : ((m : R.maximalCompact) : G) ∈ U) (b : ℂ)
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * ((m : R.maximalCompact) : G))
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hc : ∀ z, σ.action (j m) z = b • z)
    (hs : P.HasComponentStabilizerBound σ U) (ht : P.IsComponentConstituent σ τ) :
    P.IsComponentExtensionInduction σ τ hU m hm b := by
  obtain ⟨ρ,hr,hd,k,hk⟩ := P.exists_disjoint_component_of_stabilizer σ hU hs
  obtain ⟨ht,i,hi'⟩ := ht
  let : Finite (M ⧸ V) := Finite.of_injective _ (QuotientGroup.quotientKerEquivRange p₀).injective
  let t := Fintype.ofFinite (M ⧸ V)
  have hD := P.connected_le_component_kernel hU
  exact ⟨t,HilbertRepresentation.exists_scalarModel_of_embeddings f
    (fun x => (QuotientGroup.eq_one_iff _).mpr (hU x.val.property))
    ⟨j m,(QuotientGroup.eq_one_iff _).mpr hm⟩ b (P.component_factor m hg)
    hi hu hD hd hr.1 ht i k hi' hk (fun _ => hc _)⟩

end Langlands.RealReductive.ParabolicPair
