import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.PeelingProof
import Langlands.Endoscopy.Weighted.PairedInterval

/-! # From comparison on sets of places to the two local stable recursions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {Γ : Type*} [Group Γ] {Place : Type*}

/-- At the top only the ordinary integrals reachable in the local diagram matter. -/
theorem RootInduction.Cuts.stable_top {D : BasedDatum} {σ : Γ →* D.datum.Aut}
    {S : Set D.I} {h : IsLevi D σ S} (C : (trivial h).Cuts ι)
    (J : Set Place → Node S → ℂ) (W : Set Place) (x : (trivial h).Row → ℂ)
    (hx : ∀ i : (trivial h).Row, J W i.val = x i) :
    C.stable J W ⊤ = (trivial h).tower.stable x (RootInduction.full h) := by
  have he : (C.face ⊤).roots = (RootInduction.full h).val :=
    Subtype.ext (C.full.trans (full_val h).symm)
  rw [Cuts.stable, he, ← StableTower.stable_below (rootTower σ S) (trivial h).starts
    (J W) (RootInduction.full h), funext hx]
  rfl

namespace PairedInterval

variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  {M : LeviPair ρ} (I : PairedInterval M ι)
  (J : Set Place → Node M.first → ℂ) (K : Set Place → Node M.second → ℂ)

/-- Comparison on one block, simultaneously at every intermediate Levi pair. -/
def Matches (W : Set Place) : Prop :=
  ∀ L, I.cuts₁.stable J W L = (pairedScalar M (I.pair L) : ℂ) * I.cuts₂.stable K W L

variable [Fintype ι] {V V' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {G : LeviSpaces ι V} {G' : LeviSpaces ι V'}
  (ht : I.cuts₁.Adapted) (ht' : I.cuts₂.Adapted)
  (f : V →ₗᵢ[ℝ] V') (hf : ∀ H, G'.flat H = (G.flat H).map f.toLinearMap)
  (hc : ∀ L U W, G.d L U W ≠ 0 → I.first.Complements L U W)
  (P : PlacePartition Place)
  (hj : (I.centers₁ ht hc).rows.Ordinary P J)
  (hk : (I.centers₂ ht' f hf hc).rows.Ordinary P K)

include ht ht' f hf hc hj hk

/-- Assemble two disjoint blocks using ordinary splitting and the comparison
of the two stable kernels. -/
theorem matches_union (ha : I.Matches J K P.keep) (hb : I.Matches J K P.remove) :
    I.Matches J K P.whole := by
  intro L
  rw [I.cuts₁.stable_splits (I.centers₁ ht hc) P J hj L,
      I.cuts₂.stable_splits (I.centers₂ ht' f hf hc) P K hk L, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [ha U, hb W]
  have eq := congrArg Complex.ofReal (I.compare f hf hc L U W)
  simp only [Complex.ofReal_mul, Complex.ofReal_ratCast] at eq
  linear_combination I.cuts₂.stable K P.keep U * I.cuts₂.stable K P.remove W * eq

/-- Remove a block whose bottom integral does not vanish. -/
theorem matches_keep (hw : I.Matches J K P.whole) (hr : I.Matches J K P.remove)
    (hn : I.cuts₁.stable J P.remove ⊥ ≠ 0) : I.Matches J K P.keep :=
  peeling P (G.e I.cuts₁.Z) (G'.e I.cuts₂.Z) (fun L => pairedScalar M (I.pair L))
    (I.cuts₁.stable J) (I.cuts₂.stable K)
    (G.e_triangular I.cuts₁.antitone) (G'.e_triangular I.cuts₂.antitone)
    (I.compare f hf hc) (I.cuts₁.stable_splits (I.centers₁ ht hc) P J hj)
    (I.cuts₂.stable_splits (I.centers₂ ht' f hf hc) P K hk) hw hr hn

/-- Identify the retained rows with two local systems of ordinary values.
The coefficient at the top is the fixed coroot lattice coefficient. -/
theorem local_of_peeling (hw : I.Matches J K P.whole) (hr : I.Matches J K P.remove)
    (hn : I.cuts₁.stable J P.remove ⊥ ≠ 0)
    (x : (trivial M.levi₁).Row → ℂ) (y : (trivial M.levi₂).Row → ℂ)
    (hx : ∀ i : (trivial M.levi₁).Row, J P.keep i.val = x i)
    (hy : ∀ i : (trivial M.levi₂).Row, K P.keep i.val = y i) :
    (trivial M.levi₁).tower.stable x (full M.levi₁) =
      (ρ.coefficient M : ℂ) * (trivial M.levi₂).tower.stable y (full M.levi₂) := by
  have h := I.matches_keep J K ht ht' f hf hc P hj hk hw hr hn ⊤
  rw [I.cuts₁.stable_top J P.keep x hx, I.cuts₂.stable_top K P.keep y hy, I.scalar_top] at h
  exact h

end PairedInterval
end Langlands.Endoscopy.Weighted
