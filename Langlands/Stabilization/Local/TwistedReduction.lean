import Langlands.Stabilization.Local.TwistedExterior

/-! # Compact reduction for a twisted Levi and its regular weighted recursion -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Classical

/-- The ambient orbits meeting a compact set meet the Levi only in
Levi conjugates of points from a compact set. -/
def CompactReduction {G M : Type} [Group G] [Group M] [TopologicalSpace G]
    [MeasurableSpace G] [TopologicalSpace M] {B : TwistedSpace G G} {C : TwistedSpace M M}
    (P : ParabolicChart B C) : Prop :=
  ∀ K : Set G, IsCompact K → ∃ Ω : Set M, IsCompact Ω ∧
    ∀ m x, B.conj x (P.j m) ∈ K → m ∈ saturation (Conjugators C) Ω

def TwistedReductionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ {Y V : StableSpace F} (A : TargetLevi Y V), CompactReduction A.W.down.chart) ∧
    ∀ {X M : SourceSpace F} (L : SourceLevi X M),
    CompactReduction L.L.chart ∧
    (∀ (H : Geometry L) (h : H.Equi),
      SupportedOnCompact (Conjugators (rationalTwist M.α))
        (fun p : L.L.regular => {p.val.val}) (fun p f => H.raw h p f)) ∧
    ∀ {N : Type} [PartialOrder N] [Fintype N] (G : N → SourceSpace F)
      (E : ∀ g, SourceLevi (G g) M) (reg : ∀ g, L.L.regular ⊆ (E g).L.regular)
      (H : ∀ g, Geometry (E g)) (h : ∀ g, (H g).Equi)
      (S : CompactSystem (fun g => (G g).tests))
      (cI : L.L.regular → Row (fun g => (G g).tests) ℂ),
      (∀ p g f, cI p g ((G g).tests.classOf f) =
        (H g).raw (h g) ⟨p.val, reg g p.property⟩ f -
          ∑ l ∈ Finset.univ.filter (· < g), cI p l (S.cφ l g f)) →
      ∀ g, SupportedOnCompact (Conjugators (rationalTwist M.α))
        (fun p : L.L.regular => {p.val.val}) (fun p x => cI p g x)

end Langlands.Stabilization.Local.Twisted
