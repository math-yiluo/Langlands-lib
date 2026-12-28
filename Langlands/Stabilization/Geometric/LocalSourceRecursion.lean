import Langlands.Stabilization.Geometric.LocalSupplementarySupport

/-! # Compact support of modified rows on the source Levi -/

noncomputable section

open Set MeasureTheory Topology Langlands.Global Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

universe u v w r k l z s m n t x a b

namespace Langlands.Stabilization.Geometric

variable {Γ : Type z} {X : Type s} [TopologicalSpace X] {M : Type m} [Group M]
  [MulAction M X] {supp : Γ → Set X}

/-- Compact parameter sets admit compact sets of representatives, allowing
the action of `M`. Only one point per locus has to be represented. -/
def CompactLifts (M : Type m) [Group M] [MulAction M X] (supp : Γ → Set X)
    {Y : Type t} [TopologicalSpace Y] (p : Γ → Y) : Prop :=
  ∀ K : Set Y, IsCompact K → ∃ U : Set X, IsCompact U ∧
    ∀ i, p i ∈ K → ¬Disjoint (supp i) (saturation M U)

namespace CompactLifts

variable {Y : Type t} [TopologicalSpace Y] {p : Γ → Y}
  {E : Type a} {F : Γ → E → ℂ}

theorem supported (h : CompactLifts M supp p) (hf : ClassSupport p F) :
    SupportedOnCompact M supp F := by
  intro f
  obtain ⟨K, hk, hK⟩ := hf f
  obtain ⟨U, hu, hU⟩ := h K hk
  exact ⟨U, hu, fun i hi => of_not_not fun hn => hU i (hK i hn) hi⟩

/-- A continuous class map invariant under the auxiliary action suffices
to transport compact support from the matching auxiliary loci. -/
theorem matching (h : CompactLifts M supp p) {T : Type b} [TopologicalSpace T]
    (H : Type n) [Group H] [MulAction H T] (locus : Γ → Set T)
    (π : T → Y) (hc : Continuous π) (hi : ∀ (z : H) x, π (z • x) = π x)
    (hp : ∀ i, ∀ x ∈ locus i, π x = p i) (K : Set T) (hk : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧
      ∀ i, ¬Disjoint (locus i) (saturation H K) → ¬Disjoint (supp i) (saturation M L) := by
  obtain ⟨L, hl, hL⟩ := h (π '' K) (hk.image hc)
  refine ⟨L, hl, fun i hn => hL i ?_⟩
  obtain ⟨_, hx, z, x, hx', rfl⟩ := Set.not_disjoint_iff.mp hn
  exact ⟨x, hx', (hi z x).symm.trans (hp i _ hx)⟩

theorem weighted (h : CompactLifts M supp p)
    {G : Type u} [Group G] [TopologicalSpace G]
    (Z : Subgroup G) {T : Type v} [TopologicalSpace T] (π : G → T) (hp : Continuous π)
    (hi : ∀ (z : Z) (g x : G), π (z.val * (g * x * g⁻¹)) = π x)
    (j : Y → T) (hj : IsProperMap j) (d : Γ → G) (hd : ∀ i, π (d i) = j (p i))
    (z : Γ → Z) (μ : ∀ i, OrbitalLift.QuotientMeasure (d i))
    (w : ∀ i, LeftQuotient (twistedCentralizer (MonoidHom.id G) (d i)) → ℂ) (c : Γ → ℂ)
    (test : E → G → ℂ) (ht : ∀ f, HasCompactSupportModulo Z (test f))
    (he : ∀ i f, F i f = c i * ∫ q, w i q * twistedOrbitFunction (MonoidHom.id G) (d i)
      (fun x => test f ((z i).val * x)) q ∂(μ i).ν) :
    SupportedOnCompact M supp F :=
  h.supported (ClassSupport.of_weighted_orbits Z π hp hi j hj d hd z μ w c test ht he)

end CompactLifts

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A B : ι → Tests.{u,v}}
  {W : Type k} [Group W] [TopologicalSpace W]

/-- The triangular compact recursion, with support assumed only for its
original weighted orbital integrals. -/
structure CompactRows (M : Type m) [Group M] [MulAction M X] (supp : Γ → Set X)
    (A : ι → Tests.{u,v}) (cI : Γ → CompactSystem.Row A ℂ) where
  system : CompactSystem A
  J : Γ → ∀ G, (A G).Test →ₗ[ℂ] ℂ
  recursion : ∀ i, system.Recursion (J i) (cI i)
  weighted : ∀ G, SupportedOnCompact M supp fun i f => J i G f

namespace CompactRows

variable {cI : Γ → CompactSystem.Row A ℂ} {E : Type a} {F : Γ → E → ℂ}

theorem ordinary (h : CompactRows M supp A cI) (G : ι) (q : E → (A G).Q)
    (he : ∀ i f, F i f = cI i G (q f)) :
    SupportedOnCompact M supp F := by
  have hi := CompactSystem.support h.system M supp h.J cI h.recursion h.weighted
  intro f
  obtain ⟨K, hk, hK⟩ := hi G (q f)
  exact ⟨K, hk, fun i hd => (he i f).trans (hK i hd)⟩

theorem principal (h : CompactRows M supp A cI) (S : StableSystem.{u,v,w,r,k} A B W)
    (G : ι) (q : E → (A G).Q)
    (he : ∀ i f, F i f = S.stableIntegral (cI i) G (q f)) :
    SupportedOnCompact M supp F := by
  have hi := CompactSystem.support h.system M supp h.J cI h.recursion h.weighted
  have hs := (StableSystem.stableSupport S M supp cI hi G).1
  intro f
  obtain ⟨K, hk, hK⟩ := hs (q f)
  exact ⟨K, hk, fun i hd => (he i f).trans (hK i hd)⟩

theorem individual {C D : Tests.{u,v}} (S : StableSystem.{u,v,w,r,k} A B W)
    (R : EndoscopicFamily.{u,v,w,k,l} C B W) (I : ∀ G, Dist D →ₗ[ℂ] Dist (A G))
    (δ : Γ → Dist D) (h : CompactRows M supp A (fun i G => I G (δ i))) :
    SupportedOnCompact M supp (fun i f => R.compactIntegral S I (δ i) f) := by
  have hi := CompactSystem.support h.system M supp h.J _ h.recursion h.weighted
  exact (EndoscopicFamily.compactIntegralSupport (C := C) StableSystem.stableSupport
    S I M supp δ hi).1 R

end CompactRows

/-- The chosen transfer arguments may use different support spaces and
central actions. Meeting a compact set modulo that action must imply
meeting a compact set modulo `M` on the source. -/
theorem endoscopic_support {C D : Tests.{u,v}} {κ : Type x} [Fintype κ]
    (R : κ → WeightedTransfer D W) (U : ∀ j, Submodule ℂ (Dist (R j).target))
    (I : ∀ j, Dist (R j).target →ₗ[ℂ] Dist C)
    (G : Dist D →ₗ[ℂ] Dist C) (hg : Computes R U I G)
    (γ : Γ → Dist D) (d : Γ → ∀ j, U j) (hd : ∀ i, leviTransferSum R U (d i) = γ i)
    {Y : κ → Type t} [∀ j, TopologicalSpace (Y j)]
    (H : κ → Type n) [∀ j, Group (H j)] [∀ j, MulAction (H j) (Y j)]
    (locus : ∀ j, Γ → Set (Y j))
    (match_support : ∀ j, ∀ K : Set (Y j), IsCompact K → ∃ L : Set X, IsCompact L ∧
      ∀ i, ¬Disjoint (locus j i) (saturation (H j) K) → ¬Disjoint (supp i) (saturation M L))
    (hi : ∀ j, SupportedOnCompact (H j) (locus j) fun i f => I j (d i j) f)
    {E : Type a} {F : Γ → E → ℂ} (q : E → C.Q) (he : ∀ i f, F i f = G (γ i) (q f)) :
    SupportedOnCompact M supp F := by
  intro f
  choose K hk hK using fun j => hi j (q f)
  choose L hl hL using fun j => match_support j (K j) (hk j)
  refine ⟨⋃ j, L j, isCompact_iUnion hl, fun i hs => ?_⟩
  rw [he, ← hd, hg]
  refine Finset.sum_eq_zero fun j _ => hK j i ?_
  by_contra hn
  exact hL j i hn (hs.mono_right (saturation_mono _ (subset_iUnion L j)))

end Langlands.Stabilization.Geometric
