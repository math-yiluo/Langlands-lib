import Langlands.Endoscopy.Classification.LocalAubert
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Constructing a packet table duality from smooth models -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis CategoryTheory
open scoped Classical
universe u v w i g r o l

namespace LocalGroup
variable (L : LocalGroup.{g})

/-- Smooth terminal models, the support rank, and the two virtual distributions.
Neither distribution has a character comparison built into the data. -/
structure AubertModels where
  sharp : L.Irr.{g,r} → SmoothRep.{0,g,r} ℂ L.X
  irreducible : ∀ π, (sharp π).IsIrreducible
  admissible : ∀ π, IsAdmissible (sharp π).representation
  separates : ∀ π σ, Nonempty (sharp π ≅ sharp σ) → π = σ
  rank : L.Irr.{g,r} → ℕ
  inner : L.Irr.{g,r} → Distribution L.X
  outer : L.Irr.{g,r} → Distribution L.X

namespace AubertModels
variable {L} (M : AubertModels.{g,r} L)

/-- Pass to an admissible isomorphism class, transporting admissibility to
the representative used by the packet table. -/
def dual (π : L.Irr.{g,r}) : L.Irr.{g,r} := by
  let c := SmoothRep.irreducibleIsoClass (M.sharp π) (M.irreducible π)
  refine ⟨c, ?_⟩
  obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose (M.irreducible π)).mp c.exists_eq.choose_spec.choose_spec
  exact isAdmissible_of_equiv e.symm (M.admissible π)

theorem dual_injective : Function.Injective M.dual := by
  intro π σ h
  exact M.separates π σ ((SmoothRep.irreducibleIsoClass_eq_iff
    (M.irreducible π) (M.irreducible σ)).mp (congrArg Subtype.val h))

theorem theta_dual (π : L.Irr.{g,r}) :
    L.theta (M.dual π) =
      Character.distribution L.haar (M.sharp π).representation (M.admissible π) := by
  let c := (M.dual π).val
  obtain ⟨e⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose (M.irreducible π)).mp c.exists_eq.choose_spec.choose_spec
  exact Character.distribution_eq_of_equivariant _ _ _ _ _ e.toLinearEquiv
    e.toIntertwiningMap.isIntertwining

/-- The two signed trace computations on the actual terminal model. -/
def Computes (π : L.Irr.{g,r}) : Prop := ∀ f : SchwartzBruhat L.X,
  let t := (-1 : ℂ) ^ M.rank π *
    Character.distribution L.haar (M.sharp π).representation (M.admissible π) f
  ((∀ y, y ∉ L.identity → f y = 0) → M.inner π f = t) ∧
    ((∀ y, y ∈ L.identity → f y = 0) → M.outer π f = t)

/-- When the distinguished subgroup is the whole group, an outer test
vanishes identically, so only the ordinary computation is needed. -/
theorem Computes.of_connected (π : L.Irr.{g,r}) (hL : ∀ x, x ∈ L.identity)
    (h : ∀ f, M.inner π f = (-1 : ℂ) ^ M.rank π *
      Character.distribution L.haar (M.sharp π).representation (M.admissible π) f) :
    M.Computes π := by
  intro f
  refine ⟨fun _ => h f, fun hf => ?_⟩
  have hz : f = 0 := Hecke.TestFunction.ext fun x => hf x (hL x)
  simp [hz]

end AubertModels
end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

abbrev Models := ∀ H, LocalGroup.AubertModels.{g,r} (B.Y.group H)

/-- Use the same terminal model and support rank for every appearance of a label.
Only the virtual distribution depends on the component. -/
def duality (M : Models B) : B.Duality where
  dual H := (M H).dual
  injective H := (M H).dual_injective
  sign H π := (-1 : ℂ) ^ (M H).rank π
  virtual P s π f := if B.C.kind P.group = .evenO ∧ s ∉ P.family.plus then
    (M P.group).outer π f else (M P.group).inner π f

variable {B} (M : Models B)

theorem virtual_of_computes {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow R x)
    (hc : ∀ j, (M (B.P x).group).Computes (X.swap.old.label j)) :
    X.Virtual (B.duality M) := by
  intro s j f hf
  let H := (B.P x).group
  let π := X.swap.old.label j
  change (if B.C.kind H = .evenO ∧ s ∉ (B.P x).family.plus then
      (M H).outer π f else (M H).inner π f) =
    (-1 : ℂ) ^ (M H).rank π * (B.Y.group H).theta ((M H).dual π) f
  rw [(M H).theta_dual]
  split
  · next h => exact (hc j f).2 ((hf h.1).2 h.2)
  · next h =>
      apply (hc j f).1
      by_cases hk : B.C.kind H = .evenO
      · exact (hf hk).1 (by_contra fun hs => h ⟨hk, hs⟩)
      · exact fun y hy => (hy (B.Y.connected _ hk y)).elim

theorem AubertFamily.virtual_of_models {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (hJ : U.J = B.duality M)
    (hc : ∀ x h c j, (M (B.P x).group).Computes ((U.source x h c).swap.old.label j)) :
    U.Virtual := by
  intro x h c
  rw [hJ]
  exact virtual_of_computes M _ (hc x h c)

end PacketTable
end Langlands.Endoscopy.Classification
