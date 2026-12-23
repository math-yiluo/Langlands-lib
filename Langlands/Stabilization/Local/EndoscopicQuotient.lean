import Langlands.Stabilization.Local.CompactWeighted
import Langlands.Stabilization.Local.Weighted.WeightedQuotientStatement

/-! # The compact weighted integral on sums of transfers, MW VIII.3.9 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

universe u v w x y z m n s t p
variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer A W)
  (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)

/-- Evaluation at every presentation by transfers of the allowed distributions.
Only values of the individual forms on the allowed subspaces occur. -/
def Computes (G : Dist A →ₗ[ℂ] Dist B) : Prop :=
  ∀ (d : ∀ i, U i) (f : B.Q), G (leviTransferSum E U d) f = ∑ i, I i (d i) f

/-- The transfer presentation of II.1.15 applied to the compact forms.
The individual descent sum is independent of placement, and automorphisms
permute its weighted terms. -/
def PresentationStatement : Prop :=
  ∀ {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
    {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)
    (N : ∀ i, Submodule ℂ (U i)) {κ : Type z} (R : κ → RelevantInductions.{u,v,w,x,y} E U),
    LinearMap.ker (leviTransferSum E U) ≤ Submodule.span ℂ (weightedRelations E U N R) →
    (∀ i, ∀ δ ∈ N i, I i δ = 0) →
  ∀ (L : κ → Type t) [∀ r, Fintype (L r)] (d : ∀ r, L r → ℂ)
    (Q : ∀ r, L r → (R r).space →ₗ[ℂ] Dist B),
    (∀ r j δ, I ((R r).target j) ((R r).induce j δ) = ∑ l, d r l • Q r l δ) →
    (∀ r, ∀ a ∈ (R r).automorphisms, ∃ e : L r ≃ L r, ∀ l δ,
      d r l • Q r l (a δ) = d r (e l) • Q r (e l) δ) →
    Computes E U I (endoscopicIntegral E U I) ∧
    ∀ b b', leviTransferSum E U b = leviTransferSum E U b' →
      ∀ f, ∑ i, I i (b i) f = ∑ i, I i (b' i) f

/-- At a fixed test function an identity linear in the distribution can be
checked one datum at a time. -/
def SingleTransferStatement : Prop :=
  ∀ {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
    {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)
    (G : Dist A →ₗ[ℂ] Dist B), Computes E U I G →
  ∀ (f : B.Q) (ψ : Module.Dual ℂ (Dist A)),
    (∀ γ ∈ LinearMap.range (leviTransferSum E U), G γ f = ψ γ) ↔
    ∀ i, ∀ δ ∈ U i, I i δ f = ψ ((E i).transfer.dualMap δ)

/-- Matching support in a transfer presentation. Stable support points have
correspondents in the ordinary support. Compact sets of stable points have
ordinary correspondents contained in compact sets modulo the two actions. -/
def SupportTransferStatement : Prop :=
  ∀ {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
    {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (E i).target)) (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B)
    (G : Dist A →ₗ[ℂ] Dist B), Computes E U I G →
  ∀ (M : Type m) {X : Type s} [Group M] [MulAction M X] [TopologicalSpace X]
    (H : ι → Type n) (Y : ι → Type t) [∀ i, Group (H i)] [∀ i, MulAction (H i) (Y i)]
    [∀ i, TopologicalSpace (Y i)] {Γ : Type p} (γ : Γ → Dist A) (supp : Γ → Set X)
    (stable : ∀ i, U i → Set (Y i)) (rel : ∀ i, Y i → X → Prop),
    (∀ g, ∃ d, leviTransferSum E U d = γ g ∧
      ∀ i, ∀ y ∈ stable i (d i), ∃ x ∈ supp g, rel i y x) →
    (∀ i, ∀ K : Set (Y i), IsCompact K → ∃ Ω : Set X, IsCompact Ω ∧
      ∀ y ∈ saturation (H i) K, ∀ x, rel i y x → x ∈ saturation M Ω) →
    (∀ i, SupportedOnCompact (H i) (stable i) (fun δ f => I i δ f)) →
    SupportedOnCompact M supp (fun g f => G (γ g) f)

def EndoscopicQuotientStatement : Prop :=
  (WeightedQuotientLaws.{u,v,w,x,y,z} → PresentationStatement.{u,v,w,x,y,z,t}) ∧
  SingleTransferStatement.{u,v,w,x} ∧ SupportTransferStatement.{u,v,w,x,m,n,s,t,p}

end Langlands.Stabilization.Local.Weighted
