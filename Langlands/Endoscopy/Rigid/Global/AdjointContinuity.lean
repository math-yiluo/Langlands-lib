import Langlands.Endoscopy.Rigid.Global.AdjointDiscrepancy
import Langlands.Endoscopy.Rigid.Global.CoherentTwists
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Baire.Lemmas

/-! # Continuity of the adjoint cocycle over a number field

A Baire category argument gives local constancy without a choice of
continuous conjugators or a specified field of definition of the isomorphism.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open Langlands.AlgebraicGeometry.PointTopology Filter
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {C G H Q : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Geometric points over a number field are countable for affine groups of finite type. -/
theorem countable_geometricPoints (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] : Countable (G.affinePoints A) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max F K).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) («A» := AffineCoordinateRing F G.X)
  refine Function.Injective.countable (f := fun g : G.affinePoints A =>
    fun a : ↥s => GaloisPoint.coordinates F G K g a) ?_
  intro g h e
  apply (GaloisPoint.coordinates F G K).injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  exact fun a ha => congrFun e ⟨a, ha⟩

variable {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}

/-- For each fixed conjugator the discrepancy locus in the Galois group is closed. -/
theorem isClosed_twistDiscrepancy [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (x : G.affinePoints A) :
    IsClosed {σ : Γ | TwistDiscrepancy ψ σ x} := by
  unfold TwistDiscrepancy
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro g
  apply IsLocallyConstant.isClosed_fiber
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h₁ := (QuotientMap.smul_isLocallyConstant G g).comp_continuous continuous_inv
  have h₂ := QuotientMap.smul_isLocallyConstant H (isoPoints ψ (σ⁻¹ • g))
  filter_upwards [h₁.eventually_eq σ, h₂.eventually_eq σ] with τ hτ he
  change τ⁻¹ • g = σ⁻¹ • g at hτ
  change τ • isoPoints ψ (σ⁻¹ • g) = σ • isoPoints ψ (σ⁻¹ • g) at he
  rw [hτ, he]

namespace IsGeometricInner

variable {p : G ⟶ Q} (hp : IsAdjointQuotient p) (h : IsGeometricInner ψ)

/-- Local constancy of the actual cocycle attached to a fixed inner isomorphism. -/
theorem adjointCocycle_lc [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] :
    IsLocallyConstant (h.adjointCocycle hp).val := by
  have := hp.isConnectedReductive.smooth
  have := hp.isConnectedReductive.isAffineHom
  have := countable_geometricPoints G
  let D := fun x : G.affinePoints A => {σ : Γ | TwistDiscrepancy ψ σ x}
  have hU : ⋃ x, D x = Set.univ := Set.eq_univ_of_forall fun σ => Set.mem_iUnion.mpr (h σ)
  obtain ⟨x, ρ, hρ⟩ := nonempty_interior_of_iUnion_of_closed
    (f := D) (fun x => isClosed_twistDiscrepancy x) hU
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  let a := ρ * σ⁻¹
  have ha : a * σ ∈ interior (D x) := by simpa [a] using hρ
  have ht : Continuous (fun τ : Γ => a * τ) := continuous_const.mul continuous_id
  filter_upwards [((isOpen_interior.preimage ht).mem_nhds ha)] with τ hτ
  have he : (h.adjointCocycle hp).val (a * τ) = (h.adjointCocycle hp).val (a * σ) :=
    ((h.adjointCocycle_eq_iff hp).mpr (interior_subset (show a * τ ∈ interior (D x) from hτ))).trans
      ((h.adjointCocycle_eq_iff hp).mpr (interior_subset ha)).symm
  rw [(h.adjointCocycle hp).property a τ, (h.adjointCocycle hp).property a σ] at he
  exact MulAction.injective a (mul_left_cancel he)

/-- Use the ordinary adjoint cocycle as input to the coherent family construction,
with the projection to the adjoint group factored through any `f`. -/
def representative (hH : IsConnectedReductive H) (f : C ⟶ G) :
    InnerRepresentative f (f ≫ p) H := by
  have := hH.isAffineHom
  have := hH.smooth
  exact {
    source := hp.isConnectedReductive
    target := hH
    iso := ψ
    c := h.adjointCocycle hp
    lc := h.adjointCocycle_lc hp
    discrepancy := by
      intro σ x hx
      apply (h.adjointCocycle_eq_iff hp).mp
      change _ = (x ≫ f.hom.hom) ≫ p.hom.hom
      rw [Category.assoc]
      exact hx.symm }

end IsGeometricInner

end Langlands.Endoscopy.Rigid.Global
