import Langlands.Representation.RealReductive.CentralInvolutionExtension
import Langlands.Representation.RealReductive.FiniteIndexInducedCommutant
import Langlands.Representation.RealReductive.FiniteIndexHilbertConstituent

/-! # Induction after extension by a central involution -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.RealReductive.HilbertRepresentation

universe v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (σ : HilbertRepresentation.{v,w} H) {c : G} {a : ℂ}
  (hc : c ∈ Subgroup.center G) (hc₂ : c ^ 2 = 1) (ha₂ : a ^ 2 = 1)
  (hcompat : ∀ h : c ∈ H, ∀ x, σ.action ⟨c,h⟩ x = a • x) (hH : IsOpen (H : Set G))

local notation "U" => (H ⊔ Subgroup.zpowers c : Subgroup G)
local notation "π" => centralInvolutionAction H σ hc hc₂ ha₂ hcompat
local notation "τ" => centralInvolutionExtension H σ hc hc₂ ha₂ hcompat hH

include hH in
theorem isOpen_sup_zpowers (c : G) : IsOpen (↑(H ⊔ Subgroup.zpowers c : Subgroup G) : Set G) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hH.mem_nhds H.one_mem)
    (show H ≤ H ⊔ Subgroup.zpowers c from le_sup_left))

variable [(H ⊔ Subgroup.zpowers c : Subgroup G).Normal]
  [Fintype (G ⧸ (H ⊔ Subgroup.zpowers c : Subgroup G))]
local notation "ρ" => finiteIndexHilbertInduction U τ (isOpen_sup_zpowers H hH c)
local notation "L" => LinearIsometryEquiv.piLpCongrLeft 2 ℂ σ.Space (Fintype.equivFin (G ⧸ U))

/-- Extend by a compatible scalar, induce, and reindex the finite sum to retain
 the universe of the original carrier. -/
def centralInvolutionInduction : HilbertRepresentation.{v,w} G :=
  (ρ).transport L

local notation "δ" => centralInvolutionInduction H σ hc hc₂ ha₂ hcompat hH

/-- The canonical identification with functions on the quotient. -/
def centralInvolutionInductionEquiv : (δ).Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => σ.Space) :=
  ((ρ).transportEquiv L).symm

local notation "e" => centralInvolutionInductionEquiv H σ hc hc₂ ha₂ hcompat hH

theorem centralInvolutionInductionEquiv_intertwines (g : G) (x : (δ).Space) :
    e ((δ).action g x) = finiteIndexInducedAction U π g (e x) :=
  (ρ).transportEquiv_symm_intertwines L g x

theorem centralInvolutionInduction_unitary (hu : σ.IsUnitary) : (δ).IsUnitary := by
  have ht : (ρ).IsUnitary := inner_finiteIndexInducedAction U π
    (centralInvolutionAction_inner H σ hc hc₂ ha₂ hcompat hu)
  exact ht.transport L

variable [H.Normal]

theorem centralInvolutionInduction_irreducible (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hd : ∀ g ∉ U, ∀ T : σ.Space →L[ℂ] σ.Space,
      (∀ (h : H) x, T (σ.action h x) = σ.action (MulAut.conjNormal g h) (T x)) → T = 0) :
    (δ).IsIrreducible := by
  have ht : IsTopologicallyIrreducible (finiteIndexInducedAction U π) := by
    apply isTopologicallyIrreducible_finiteIndexInducedAction U π
      (centralInvolutionAction_inner H σ hc hc₂ ha₂ hcompat hu)
      (centralInvolutionAction_irreducible H σ hc hc₂ ha₂ hcompat hi)
    intro g hg T hT
    apply hd g hg T
    intro h x
    rw [← centralInvolutionAction_inclusion H σ hc hc₂ ha₂ hcompat h,
      ← centralInvolutionAction_inclusion H σ hc hc₂ ha₂ hcompat (MulAut.conjNormal g h)]
    exact hT _ x
  exact ht.transport (L).toContinuousLinearEquiv (ρ).action

end Langlands.RealReductive.HilbertRepresentation
