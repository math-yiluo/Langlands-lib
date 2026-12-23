import Langlands.Endoscopy.Classification.LocalAubertGeometry
import Langlands.Endoscopy.Classification.LocalPacketProjection

/-! # The co-tempered construction with determinant input from tempered packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily CoTempered HarmonicAnalysis
open scoped Classical
universe u v w i g r o a t l b m d
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- The hypotheses refer only to the starting packet table and matching
relations. They make no use of the duality map. -/
def Transfers.ReferenceTests (n : ℕ) : Prop :=
  ∀ x : Key K, x.G.degree ≤ n → x.G.CoTempered x.ψ → x.G.Tempered x.ψ →
    B.S.SpansSupport (B.P x) (D.OverlapTest x) ∧
    (B.C.kind (B.P x).group = .evenO →
      ∃ t : B.S.DetTwist (B.P x).group, Nonempty (B.Action x t))

/-- Restriction to a clopen component preserves Schwartz–Bruhat tests.
The character evaluations are already linear on this test space. -/
theorem splitComponentTests (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) :
    B.S.ComponentTests (B.P x).group := by
  let L := B.group x
  have hc : IsLocallyConstant (B.S.component (B.P x).group) := by
    change IsLocallyConstant (fun z : L.X => if z ∈ L.identity then (0 : ZMod 2) else 1)
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    by_cases hz : z ∈ L.identity
    · refine ⟨L.identity, L.identity.isOpen, hz, fun y hy => ?_⟩
      simp [hz, show y ∈ L.identity from hy]
    · refine ⟨(L.identity : Set L.X)ᶜ, L.identity.isClosed.isOpen_compl, hz, fun y hy => ?_⟩
      simp [hz, show y ∉ L.identity from hy]
  constructor
  · intro f d
    refine ⟨hc.comp₂ (SchwartzBruhat.locallyConstant f)
      (fun c y => if c = d then y else 0), (SchwartzBruhat.hasCompactSupport f).mono ?_⟩
    intro z hz hzero
    apply hz
    change f.val z = 0 at hzero
    simp [hzero]
  · intro f f₁ f₂ h π
    have e : (f : SchwartzBruhat L.X) = (f₁ : SchwartzBruhat L.X) + (f₂ : SchwartzBruhat L.X) :=
      Subtype.ext (funext h)
    exact (congrArg (L.theta π) e).trans (map_add _ _ _)

namespace AubertFamily
variable (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

theorem reference_extension (tests : D.ReferenceTests n) :
    (U.transfers D).ReferenceTests n := by
  intro x h c ht
  obtain ⟨span,action⟩ := tests x h c ht
  refine ⟨span, ?_⟩
  unfold Action
  rw [U.extend_tempered ht]
  exact action

theorem overlap_of_reference (hp : ∀ y, B.Presents y) (ht : D.TemperedThrough n)
    (hc : ∀ (x : Key K) h c, x.G.Tempered x.ψ → U.ComparisonAt D x h c)
    (tests : D.ReferenceTests n) : U.Overlap := by
  intro x h c hx
  let X := U.source x h c
  have hf := X.packet_free U.J (ht X.swap.original h X.swap.tempered).2.2
  obtain ⟨span,act⟩ := tests x h c hx
  exact B.S.matches_of_reference (X.packet U.J) (B.packet x) hf (ht x h hx).2.2
    (localIndependence.2 B x) (fun e => ⟨B.splitComponentTests x, act e⟩) span
    (U.distribution_overlap D hp ht hc x h c hx)

end AubertFamily
end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})

include pr ord

theorem reference_compatibility
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (ht : L.row.TemperedInput G)
    (tests : (L.row.transfer G.extension).ReferenceTests G.degree) :
    (F G.extension).Overlap := by
  have comp : ∀ K, K = G.extension → ∀ (x : Key K) h c, x.G.Tempered x.ψ →
      (F K).ComparisonAt (L.row.transfer K) x h c := by
    rintro K e ⟨H, rfl, ψ⟩ h c htψ
    obtain ⟨Y, same⟩ := geo H e h ψ c (.inr htψ)
    have hc := L.comparison_of_geometry G P pr ord Y ht h
    rw [same] at hc
    exact (F H.extension).comparison_of_through _ h le_rfl c hc
  exact (F G.extension).overlap_of_reference _ (L.presents _) (L.row.temperedThrough G ht _)
    (comp _ rfl) tests

variable (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (geo : (L.extend F R).StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P
      (fun K => (F K).installed))
    (tests : (L.row.transfer G.extension).ReferenceTests G.degree)
    (C : Comparisons W)

include geo tests

/-- Only the original tempered prescription needs an even orthogonal
determinant action. In particular, compatibility is derived before any
transport of that action to the Aubert packet. -/
theorem construct_of_reference (hh : (L.row.claims C).Hypothesis511 G) :
    L.ConstructedCharacters G F R := by
  have ht := (L.extend_tempered F R G).mpr ((L.row.boundary C G).2.1.mp hh)
  have ho : (F G.extension).Overlap := by
    apply (F G.extension).overlap_of_installed
    apply (L.extend F R).reference_compatibility G P (fun K => (F K).installed) pr ord geo ht
    change (((F G.extension).transfers (L.transfer G.extension)).row).ReferenceTests G.degree
    rw [transfers_row]
    exact (F G.extension).reference_extension _ tests
  obtain ⟨H,same⟩ := StageGeometry.target (L.extend F R) G P (fun K => (F K).installed) geo
  exact L.construct_of_hypothesis511 G F R P H same ho pr ord C hh

theorem construct_of_reference_early (hb : (L.row.claims C).Below G) (he : L.row.Early C G) :
    L.ConstructedCharacters G F R :=
  L.construct_of_reference G P F pr ord R geo tests C (((L.row.boundary C G).2.2 hb he).2.2.1)

theorem construct_of_reference1104 (h0 : ∀ K, (L.table K).TrivialEndpoint)
    (hh : (L.row.claims C).Hypothesis1104 G) (supp : L.Supplement G) :
    L.ConstructedCharacters G F R := by
  have ranges := L.pointRanges h0 G
  have hp := (ranges.2.2.2 C).1.mp hh
  exact L.construct_of_reference G P F pr ord R geo tests C
    ((ranges.2.2.2 C).2.1.mpr ((ranges.2.2.1 hp).mpr supp))

end LocalSystem
end Langlands.Endoscopy.Classification
