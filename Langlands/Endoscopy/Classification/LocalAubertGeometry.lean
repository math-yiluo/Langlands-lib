import Langlands.Endoscopy.Classification.LocalAubertApplication
import Langlands.Endoscopy.Classification.LocalAubertOverlap

/-! # Geometric comparison on the intersection and the co-tempered stage -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily CoTempered
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.AubertFamily
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {n k : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n) (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Restrict the degree range while retaining the same rows and duality. -/
def through (le : k ≤ n) : B.AubertFamily.{u,v,w,i,g,r,o,l} k where
  R := U.R
  J := U.J
  source x h c := U.source x (h.trans le) c

theorem through_self : U.through le_rfl = U := rfl

theorem comparison_of_through {x : Key K} (le : k ≤ n) (h : x.G.degree ≤ k)
    (c : x.G.CoTempered x.ψ) (hc : (U.through le).ComparisonAt D x h c) :
    U.ComparisonAt D x (h.trans le) c := by
  obtain ⟨hs,hv,hp,cl,he⟩ := hc
  have cl' : Closed (n := n) D x := fun s =>
    ⟨⟨(cl s).1.1.trans le, (cl s).1.2⟩, ⟨(cl s).2.1.trans le, (cl s).2.2⟩⟩
  exact ⟨hs, hv, hp, cl', he⟩

/-- On a tempered input the component actions and matching test spans
can be supplied on the initial table. -/
theorem installed_tests (tests : U.OverlapTests D) :
    U.installed.OverlapTests (U.transfers D) := by
  intro x h c ht
  obtain ⟨span, components⟩ := tests x h c ht
  refine ⟨span, ?_⟩
  rw [U.packet_eq, U.extend_tempered ht]
  exact components

theorem overlap_of_installed (ho : U.installed.Overlap) : U.Overlap := by
  intro x h c ht
  have eq := ho x h c ht
  unfold AubertRow.Assigned at eq
  rw [U.packet_eq, U.extend_tempered ht] at eq
  exact eq

end PacketTable.AubertFamily

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W)) (P : StarPlace.{t,u} W)
    (F : ∀ K, (L.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (pr : PrincipalReductionStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d,l})
    (ord : OrderedAubertStatement.{u,v,w,i,g,max g (t+1) r,o,a,l})

/-- Geometric realizations at the target and on the intersection in its
coefficient field, using a common family through the target degree. -/
def StageGeometry : Prop :=
  ∀ H : Index (Quadratic W), H.extension = G.extension → ∀ (h : H.degree ≤ G.degree)
    (ψ : H.Param) (c : H.CoTempered ψ), H = G ∨ H.Tempered ψ →
      ∃ Y : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P,
        Y.U = (F H.extension).through h

theorem StageGeometry.target
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F) :
    ∃ H : ∀ (ψ : G.Param) (c : G.CoTempered ψ),
      GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P,
      ∀ ψ c, (H ψ c).U = F G.extension := by
  refine ⟨fun ψ c => (geo G rfl le_rfl ψ c (.inl rfl)).choose, ?_⟩
  intro ψ c
  exact (geo G rfl le_rfl ψ c (.inl rfl)).choose_spec.trans (F G.extension).through_self

include pr ord

/-- Extract the transfers before there is any assignment. Only the
exchanged tempered key is used as an input to the cuts. -/
theorem comparison_of_geometry {H : Index (Quadratic W)} {ψ : H.Param}
    {c : H.CoTempered ψ} (Y : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P)
    (ht : L.row.TemperedInput G) (h : H.degree ≤ G.degree) :
    Y.U.ComparisonAt (L.row.transfer H.extension) (H.key ψ) le_rfl c := by
  let D := L.row.transfer H.extension
  let x := H.key ψ
  let z := (Y.U.source x le_rfl c).swap
  have hold : D.ECR1 z.original ∧ D.ECR2 z.original := (ht H h z.φ z.tempered).1.2
  obtain ⟨hs,hv⟩ := Y.signs.star_virtual
  have h1 := pr L.row Y.U x le_rfl c Y.Y Y.principal Y.norm Y.jac Y.ind
  have hp := Y.U.principal_of_aubert D x le_rfl c Y.Y.transport.inputTrace Y.Y.cuts h1
    (Y.Y.principalKeys Y.haar Y.matching) hold.1 (L.presents _ _)
  exact ⟨hs x le_rfl c, hv x le_rfl c, ⟨Y.Y.cuts, hp, Y.Y.normalized Y.U Y.detects⟩,
    endoscopic_of_ordered (L := L.row) (x := x) ord starCatalog swapLabels
      Y.M Y.coord Y.U le_rfl c Y.ops.operators.models Y.signs.duality Y.endoscopy hold.2⟩

theorem overlap_of_geometry
    (geo : L.StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P F)
    (ht : L.row.TemperedInput G)
    (tests : (F G.extension).OverlapTests (L.row.transfer G.extension)) :
    (F G.extension).Overlap := by
  have comp : ∀ K, K = G.extension → ∀ (x : Key K) h c, x.G.Tempered x.ψ →
      (F K).ComparisonAt (L.row.transfer K) x h c := by
    rintro K e ⟨H, rfl, ψ⟩ h c htψ
    obtain ⟨Y, same⟩ := geo H e h ψ c (.inr htψ)
    have hc := L.comparison_of_geometry G P pr ord Y ht h
    rw [same] at hc
    exact (F H.extension).comparison_of_through _ h le_rfl c hc
  exact (F G.extension).overlap_of_tests _ (L.presents _) (L.row.temperedThrough G ht _)
    (comp _ rfl) tests

variable (R : ∀ K, ((F K).transfers (L.transfer K)).Operators)
    (geo : (L.extend F R).StageGeometry.{u,v,w,i,g,r,o,a,t,l,b,m,d} G P
      (fun K => (F K).installed))
    (tests : (F G.extension).OverlapTests (L.row.transfer G.extension))
    (C : Comparisons W)

include geo tests

theorem overlap_on_extension (hh : (L.row.claims C).Hypothesis511 G) :
    (F G.extension).Overlap := by
  have ht := (L.extend_tempered F R G).mpr ((L.row.boundary C G).2.1.mp hh)
  apply (F G.extension).overlap_of_installed
  apply (L.extend F R).overlap_of_geometry G P (fun K => (F K).installed) pr ord geo ht
  change (F G.extension).installed.OverlapTests
    (((F G.extension).transfers (L.transfer G.extension)).row)
  rw [transfers_row]
  exact (F G.extension).installed_tests _ tests

/-- Construct the simultaneous character stage with the overlap derived
from the geometry and tests, and tempered input on the initial system. -/
theorem construct_of_geometry (hh : (L.row.claims C).Hypothesis511 G) :
    L.ConstructedCharacters G F R := by
  obtain ⟨H,same⟩ := StageGeometry.target (L.extend F R) G P (fun K => (F K).installed) geo
  have ho := L.overlap_on_extension G P F pr ord R geo tests C hh
  exact L.construct_of_hypothesis511 G F R P H same ho pr ord C hh

theorem construct_of_geometry_early (hb : (L.row.claims C).Below G) (he : L.row.Early C G) :
    L.ConstructedCharacters G F R :=
  L.construct_of_geometry G P F pr ord R geo tests C (((L.row.boundary C G).2.2 hb he).2.2.1)

end LocalSystem
end Langlands.Endoscopy.Classification
