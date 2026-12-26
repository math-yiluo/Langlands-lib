import Langlands.Endoscopy.Weighted.DiagonalExceptionalPlaces

/-! # Enumerating the auxiliary branches of a transverse section -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial DiagonalPencil LocalField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] (B : E.DiagonalModel π r)
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (p : ℕ)

/-- An enumeration without repetitions downstairs, with a closed branch over each entry. -/
structure BranchList (hx : J.Sections m x) where
  places : List ↥(B.exceptionalPlaces hx)
  nodup : places.Nodup
  complete : ∀ q, q ∈ places
  upper : ↥(B.exceptionalPlaces hx) → Ideal (B.twist.P.rationalPatch true)
  maximal (q) : (upper q).IsMaximal
  contracts (q : ↥(B.exceptionalPlaces hx)) : q.val = (upper q).under (B.twist.P.deckFixed true)
  branch (q) : B.ClosedBranch p true (upper q)

variable {B} (hx : J.Sections m x)

theorem branchList_nonempty [Fact p.Prime] [CharP F p] (hl : B.Liftable J) :
    Nonempty (B.BranchList p hx) := by
  classical
  let := (exceptionalPlaces_finite hx hl).fintype
  have lift (q : ↥(B.exceptionalPlaces hx)) : ∃ Q : Ideal (B.twist.P.rationalPatch true),
      Q.IsMaximal ∧ q.val = Q.under (B.twist.P.deckFixed true) := by
    have : q.val.IsMaximal := q.property.1
    obtain ⟨Q, hQ, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := B.twist.P.rationalPatch true) q.val
    exact ⟨Q, hQ, h.over⟩
  choose U hU hq using lift
  refine ⟨⟨Finset.univ.toList, Finset.nodup_toList _, fun q => by simp, U, hU, hq, fun q => ?_⟩⟩
  have := hU q
  exact (B.closedBranch_nonempty p true (U q)).some

namespace BranchList
attribute [instance] maximal
variable {p hx} (T : B.BranchList p hx)

theorem lower_nodup : (T.places.map Subtype.val).Nodup :=
  T.nodup.map Subtype.val_injective

theorem mem_lower (q : Ideal (B.twist.P.deckFixed true)) :
    q ∈ T.places.map Subtype.val ↔ q ∈ B.exceptionalPlaces hx := by
  rw [List.mem_map]
  exact ⟨fun ⟨q, _, h⟩ => h ▸ q.property, fun h => ⟨⟨q, h⟩, T.complete _, rfl⟩⟩

theorem order {R : TameResultant B.k D.datum E.endoscopicDatum}
    (ht : Transverse.{u,v,u} B R x) (q : ↥(B.exceptionalPlaces hx)) :
    let A := T.branch q
    let v := algebraicExtensionAddValuation A.K (SeparableClosure A.K)
      (aeval (A.toBranch.values x) (E.reducedDiscriminant B.data.T R))
    0 < v ∧ v ≤ 1 :=
  (T.branch q).exceptional_order hx R (T.contracts q) q.property ht

end BranchList

/-- The trivial quotient in the same universe as the closed branch groups. -/
def splitQuotient (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : UnramifiedQuotient F PUnit.{u+1} where
  proj := 1
  surj := fun _ => ⟨1, rfl⟩
  open_ker := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
  inertia := fun _ _ => rfl

/-- The split branch with trivial local group, still using the prescribed series. -/
def splitAuxiliary (B : E.DiagonalModel π r) : B.Branch (splitQuotient F) where
  side := false
  deck := 1
  chart := B.twist.localChart false
  injective := B.splitBranch.injective
  integral := B.splitBranch.integral
  equivariant := B.splitBranch.equivariant
  degree := 1
  cardinality := B.splitBranch.cardinality

include hx in
theorem splitAuxiliary_order (R : TameResultant B.k D.datum E.endoscopicDatum) :
    algebraicExtensionAddValuation F (SeparableClosure F)
      (aeval (B.splitAuxiliary.values x) (E.reducedDiscriminant B.data.T R)) = 0 :=
  split_order hx R

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
