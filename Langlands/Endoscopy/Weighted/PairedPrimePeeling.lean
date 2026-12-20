import Langlands.Endoscopy.Weighted.PairedLocalMass
import Langlands.Endoscopy.Weighted.PairedLocalPeeling
import Langlands.Endoscopy.Weighted.PairedRealization
import Langlands.Endoscopy.Weighted.PrimeDescent

/-! # From splitting over large fields to a paired local comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Filter

universe z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}

namespace PairedInterval

/-- Common metric and adapted cuts for a fixed paired interval. -/
structure Splitting (I : PairedInterval M ι) (e : V ≃ₗ[ℝ] RealCocharacters A) where
  invariant : InvariantFrame ρ.first e
  spaces : LeviSpaces ι V
  flats (H : ι) : spaces.flat H = fixedFlat e ρ.first (I.pair H).first
  first : I.cuts₁.Adapted
  second : I.cuts₂.Adapted

namespace Splitting
variable {I : PairedInterval M ι} (S : I.Splitting e)

/-- The same subspaces work on the second side of the pair. -/
theorem flats₂ (H : ι) :
    S.spaces.flat H = fixedFlat (e.trans (realPush ψ)) ρ.second (I.pair H).second :=
  (S.flats H).trans (((pairedWeightSpaces.{0} ρ e).2.2 (I.pair H)).2.1)

theorem complements (L U W : ι) (hd : S.spaces.d L U W ≠ 0) :
    I.first.Complements L U W := (I.realization S.invariant S.flats).complements L U W hd

omit [FiniteDimensional ℝ V] in
theorem identity (H : ι) : S.spaces.flat H =
    (S.spaces.flat H).map (LinearIsometry.id : V →ₗᵢ[ℝ] V).toLinearMap :=
  (Submodule.map_id _).symm

variable [Fintype ι]

/-- Ordinary splitting, the two block comparisons and nonvanishing at the
bottom of the removed block, with specified ordinary values on the retained block. -/
def Peels (x : (trivial M.levi₁).Row → ℂ) (y : (trivial M.levi₂).Row → ℂ) : Prop :=
  ∃ (Place : Type z) (P : PlacePartition Place) (J : Set Place → Node M.first → ℂ)
      (K : Set Place → Node M.second → ℂ),
    (I.centers₁ S.first S.complements).rows.Ordinary P J ∧
    (I.centers₂ S.second LinearIsometry.id S.identity S.complements).rows.Ordinary P K ∧
    I.Matches J K P.whole ∧ I.Matches J K P.remove ∧ I.cuts₁.stable J P.remove ⊥ ≠ 0 ∧
    (∀ i : (trivial M.levi₁).Row, J P.keep i.val = x i) ∧
    (∀ i : (trivial M.levi₂).Row, K P.keep i.val = y i)

theorem Peels.stable {S : I.Splitting e} {x : (trivial M.levi₁).Row → ℂ}
    {y : (trivial M.levi₂).Row → ℂ} (h : S.Peels x y) :
    (trivial M.levi₁).tower.stable x (full M.levi₁) =
      (ρ.coefficient M : ℂ) * (trivial M.levi₂).tower.stable y (full M.levi₂) := by
  obtain ⟨_, P, J, K, hj, hk, hw, hr, hn, hx, hy⟩ := h
  exact I.local_of_peeling J K S.first S.second LinearIsometry.id S.identity S.complements
    P hj hk hw hr hn x y hx hy

end Splitting
end PairedInterval

variable [Fintype ι] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {L : StableLieFamily M.levi₁ π e}
  {N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
  {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}

/-- Comparisons on the two larger blocks suffice at all sufficiently large primes.
The original stable values use the given compatible measures. -/
theorem PairedAt.of_prime_peeling (H : PairedAt M L N b c) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : ψ.LatticeCompatible p) {I : PairedInterval M ι} (S : I.Splitting e)
    (x : ℕ → (trivial M.levi₁).Row → ℂ) (y : ℕ → (trivial M.levi₂).Row → ℂ)
    (hx : ∀ i, PrimeDescent (fun ℓ => x ℓ i) (L.positiveRow b i))
    (hy : ∀ i, PrimeDescent (fun ℓ => y ℓ i) (N.positiveRow c i))
    (hw : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → S.Peels (x ℓ) (y ℓ)) :
    L.stable b = (ρ.coefficient M : ℂ) * N.stable c := by
  apply (H.positive_iff p hp).mp
  have h₁ := PrimeDescent.stable (trivial M.levi₁).tower (f := x) (x := L.positiveRow b)
    hx (full M.levi₁)
  have h₂ := PrimeDescent.stable (trivial M.levi₂).tower (f := y) (x := N.positiveRow c)
    hy (full M.levi₂)
  exact h₁.unique (h₂.mul_left (ρ.coefficient M : ℂ)) (hw.mono fun _ h hℓ => (h hℓ).stable)

end Langlands.Endoscopy.Weighted
