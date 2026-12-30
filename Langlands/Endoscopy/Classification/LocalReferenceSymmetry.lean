import Langlands.Endoscopy.Classification.LocalReferenceCharts
import Langlands.Endoscopy.Classification.LocalReferenceProducts
import Langlands.Endoscopy.GeometricTransfer.Averaging

/-! # Symmetry of restrictions and principal preimages -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
universe u z t v w i g r o a

namespace TransferCoordinate
variable (A : TransferCoordinate.{u,u,z})

/-- Every automorphism below the chosen datum lifts on its restriction
map, and any two restrictions with the same label differ by a symmetry
of the chosen datum. This criterion concerns data with no irrelevant
restrictions. -/
structure RestrictionSymmetry : Prop where
  empty : IsEmpty (A.F.Irrelevant A.e)
  lift : ∀ r, ∀ σ ∈ A.F.aut (A.F.pair A.e r), ∃ τ ∈ A.F.aut (A.F.top A.e),
    ∀ q, σ (A.F.restrict A.e r q) = A.F.restrict A.e r (τ q)
  align : ∀ r s, A.F.pair A.e r = A.F.pair A.e s → ∃ τ ∈ A.F.aut (A.F.top A.e),
    ∀ q, HEq (A.F.restrict A.e r (τ q)) (A.F.restrict A.e s q)

theorem conditions_of_fixed (h : A.RestrictionSymmetry) {q : A.stable.Q}
    (hq : q ∈ A.F.fixed (A.F.top A.e)) : A.Conditions q := by
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro r σ hσ
    obtain ⟨τ, hτ, eq⟩ := h.lift r σ hσ
    rw [eq, hq τ hτ]
  · intro r s hrs
    obtain ⟨τ, hτ, eq⟩ := h.align r s hrs
    simpa only [hq τ hτ] using eq q
  · let _ := h.empty
    exact fun r => isEmptyElim r

theorem projected_eq_fixed (hp : A.LocalProjection) (h : A.RestrictionSymmetry) :
    A.projected = A.F.fixed (A.F.top A.e) := by
  ext q
  exact ⟨A.fixed, fun hq => (hp q).mpr (A.conditions_of_fixed h hq)⟩

end TransferCoordinate

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,w,i,g,r,o} K} {D : B.Transfers.{t,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I}

namespace Side.PrincipalChart
variable {M : Multiset B.C.Block} {p : B.Side x M}
    {I : Type g} {row : I → (B.group p.key).ConjugacyRow}
    (C : p.PrincipalChart.{t,v,w,i,g,r,o,a,u,u,z} D row)

/-- The orbital values used in the product calculation are invariant
under the finite group acting on the principal target quotient. -/
structure InvariantRows : Prop where
  projection : C.A.LocalProjection
  symmetry : C.A.RestrictionSymmetry
  finite : Finite (C.A.F.aut (C.A.F.top C.A.e))
  invariant : ∀ δ, ∀ σ ∈ C.A.F.aut (C.A.F.top C.A.e), ∀ q, C.read δ (σ q) = C.read δ q

theorem projected_read (h : C.InvariantRows) (q : C.A.stable.Q) :
    ∃ p ∈ C.A.projected, ∀ δ, C.read δ p = C.read δ q := by
  let G := C.A.F.aut (C.A.F.top C.A.e)
  let _ : Finite G := h.finite
  refine ⟨GeometricTransfer.average G q, ?_, fun δ => ?_⟩
  · rw [C.A.projected_eq_fixed h.projection h.symmetry]
    exact fun σ hσ => GeometricTransfer.average_fixed G σ hσ q
  · exact LinearMap.congr_fun (GeometricTransfer.dual_average_eq G (δ := C.read δ)
      (h.invariant δ)) q

theorem lift_of_invariant (h : C.InvariantRows) (q : C.A.stable.Q) :
    ∃ t, p.PrincipalImage D t ∧
      ∀ δ, (B.group p.key).orbital (row δ) (p.atKey rfl t).val = C.read δ q := by
  obtain ⟨q', hq', e⟩ := C.projected_read h q
  obtain ⟨t, ht, et⟩ := C.lift hq'
  exact ⟨t, ht, fun δ => (et δ).trans (e δ)⟩

end Side.PrincipalChart

namespace Transfers.ReferenceChart
variable (C : ReferenceChart.{t,v,w,i,g,r,o,a,u,u,z} D x s)

/-- Factorization is required only on the indicated orbital values.
The two classes need not come with preimages. -/
def Factors (q : C.ambient.stable.Q) : Prop :=
  ∃ p n, ∀ δ, C.values q δ = C.pos.read δ p * C.neg.read δ n

structure Symmetries : Prop where
  projection : C.ambient.LocalProjection
  ambient : C.ambient.RestrictionSymmetry
  pos : C.pos.InvariantRows
  neg : C.neg.InvariantRows

theorem product_of_fixed (h : C.Symmetries) {q : C.ambient.stable.Q}
    (hq : q ∈ C.ambient.F.fixed (C.ambient.F.top C.ambient.e)) (pair : C.Factors q) :
    q ∈ C.ProductClasses := by
  obtain ⟨p, n, he⟩ := pair
  obtain ⟨p', hp, ep⟩ := C.pos.projected_read h.pos p
  obtain ⟨n', hn, en⟩ := C.neg.projected_read h.neg n
  refine ⟨⟨p', hp, n', hn, fun δ => ?_⟩, ?_⟩
  · rw [ep, en, he]
  · rwa [C.ambient.projected_eq_fixed h.projection h.ambient]

theorem productTests_of_trivial (h : C.Symmetries)
    (triv : ∀ σ ∈ C.ambient.F.aut (C.ambient.F.top C.ambient.e), σ = 1)
    (R : SchwartzBruhat (↥(B.group (D.choice x s).pos.key).identity ×
      ↥(B.group (D.choice x s).neg.key).identity) →ₗ[ℂ] C.ambient.stable.Q)
    (onto : C.ambient.projected ≤ LinearMap.range R)
    (pair : ∀ f g, C.Factors (R (SchwartzBruhat.tensor f g))) : C.ProductTests := by
  refine Or.inl ⟨R, onto, fun f g => C.product_of_fixed h ?_ (pair f g)⟩
  intro σ hσ
  obtain rfl := triv σ hσ
  rfl

theorem productTests_of_swap (h : C.Symmetries)
    (τ : C.ambient.stable.Q ≃ₗ[ℂ] C.ambient.stable.Q)
    (aut : τ ∈ C.ambient.F.aut (C.ambient.F.top C.ambient.e))
    (two : ∀ σ ∈ C.ambient.F.aut (C.ambient.F.top C.ambient.e), σ = 1 ∨ σ = τ)
    (R : SchwartzBruhat (↥(B.group (D.choice x s).pos.key).identity ×
      ↥(B.group (D.choice x s).pos.key).identity) →ₗ[ℂ] C.ambient.stable.Q)
    (onto : C.ambient.projected ≤ LinearMap.range R)
    (swap : ∀ f g, τ (R (SchwartzBruhat.tensor f g)) = R (SchwartzBruhat.tensor g f))
    (pair : ∀ f, C.Factors (R (SchwartzBruhat.tensor f f))) : C.ProductTests := by
  refine Or.inr ⟨R, τ, onto, aut, swap, fun f => C.product_of_fixed h ?_ (pair f)⟩
  intro σ hσ
  rcases two σ hσ with rfl | rfl
  · rfl
  · exact swap f f

end Transfers.ReferenceChart
end Langlands.Endoscopy.Classification.PacketTable
