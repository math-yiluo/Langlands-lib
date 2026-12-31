import Langlands.Endoscopy.Classification.ProperWeilPairs
import Langlands.Endoscopy.Classification.ProperHeadTests
import Langlands.Endoscopy.Classification.ProperCoordinateCriterion

/-! # The proper packet criterion with Weil weights and finite tests on inducing labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection SimultaneousTransfer Langlands.Weil.Local
open Parameter Parameter.LocalKind CoTempered Langlands.Correspondence
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u t v k i r o a l f b d z s m α β γ
variable {p : ℕ} [Fact p.Prime] {F E : PadicField.{t} p}
    {K : Option (Quadratic (localWeilGroup F))} {x : Key K}
local instance sampleTopology (E : PadicField.{t} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology

namespace PacketTable.TwistCoordinates.Along
open Transfers.Operators PacketTable.GeneralLinear
variable {B : PacketTable.{t,v,k,i,t,max t r,o} K}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    {M : B.TensorCatalog ρ} {e : ReciprocityCandidate E} {ν : localWeilGroup E →* B.C.U}
    (H : Along (F := F) (E := E) M e ν)

/-- Existence of inducing coordinates suffices for the topology of the pullbacks. -/
def weights : WeilWeights E B.C :=
  WeilWeights.pull ν (by obtain ⟨_,hu⟩ := H; exact hu.characters)

theorem apply_weights (η) (hη : B.C.character η) (z : localWeilGroup E) :
    H.weights η hη z = η (ν z) := rfl

variable {D : B.Transfers.{t,v,k,i,t,max t r,o,a}} (R : D.Operators)
    {c : SupercuspidalMap.{t,0,max t r} E}
    (ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier)
    (hc : SupercuspidalDeterminantCompatibility E e c)

theorem comparison_iff (S : HeadTests.{t,v,k,i,t,r,o} B M.weilRow R.linear.group ι hc) :
    S.Matches R.linear.rep ∧ WeilPairs.{t,v,k,i,r,o,a} R x e H.weights ι ↔
    ∃ J : TwistCoordinates.{t,v,k,i,r,o} (F := F) (E := E) M e, J.chart.Realizes e ν ∧
      R.linear.CoherentRows.{t,v,k,i,t,r,o} c M.weilRow ι ∧
      MatrixPairs.{t,v,k,i,r,o,a} R x J.chart ι := by
  constructor
  · rintro ⟨h,pairs⟩
    obtain ⟨J,hu⟩ := H
    exact ⟨J,hu,(S.coherent_iff _).mpr h,(WeilPairs.iff_matrix hu hu.characters).mp pairs⟩
  · rintro ⟨J,hu,h,pairs⟩
    exact ⟨(S.coherent_iff R.linear.rep).mp h,(WeilPairs.iff_matrix hu hu.characters).mpr pairs⟩

end PacketTable.TwistCoordinates.Along

namespace LocalSystem
open PacketTable.Transfers.Operators
open CoTempered.PacketCoordinates CoTempered.OrderedSwap
variable {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) ((L.table G.extension).C.dim b)}
    {M : (L.table G.extension).TensorCatalog ρ} {e : ReciprocityCandidate E}
    {c : SupercuspidalMap.{t,0,max (t+1) r} E}

/-- With the GL tests fixed from the reference heads, the section and flip conditions
are necessary and sufficient under the ordered Weil and geometric hypotheses. -/
theorem proper_weil_samples
    {ν : localWeilGroup E →* (L.table G.extension).C.U}
    (H : PacketTable.TwistCoordinates.Along.{t,v,k,i,max (t+1) r,o} (F := F) (E := E) M e ν)
    (hc : SupercuspidalDeterminantCompatibility E e c) (ht : SupercuspidalTwistCompatibility E e c)
    {ι : ∀ n, ((L.row.ops G.extension).linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    (h : (PacketTable.GeneralLinear.headTests.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension)
      M.weilRow (L.row.ops G.extension).linear.group ι hc).Matches (L.row.ops G.extension).linear.rep)
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,s,m})
    (P : L.PureRange C G) (below : (L.row.componentClaims D).Below G)
    (smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (T : (L.row.ops G.extension).ProperCharts.{t,v,k,i,t,max (t+1) r,o,a} (fun _ q =>
      (L.row.ops G.extension).ProperChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} q) (G.key ψ))
    (hn : ¬ G.Tempered ψ)
    (pr : PrincipalReduction.{t,v,k,i,t,max (t+1) r,o,a} (L.row.ops G.extension) (G.key ψ))
    (pairs : WeilPairs.{t,v,k,i,max (t+1) r,o,a} (L.row.ops G.extension) (G.key ψ) e H.weights ι)
    (geo : ∀ s, (L.table G.extension).SimpleSides (G.key ψ) s →
      (L.row.transfer G.extension).OverlapGeometry.{t,v,k,i,t,max (t+1) r,o,a,α,β,γ} (G.key ψ) s)
    (ord : SimultaneousTransfer.ParabolicChart.OrdinaryInductionTraceStatement.{t,max (t+1) r})
    (ind : SimultaneousTransfer.ParabolicChart.InductionTraceStatement.{t,t,max (t+1) r,max (t+1) r})
    {q : (L.table G.extension).Presentation (G.key ψ)} (hq : 0 < q.t) :
    let R := L.row.ops G.extension
    (∃ Q, R.ProperPacket.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) (R.sectionValue q) Q) ↔
      R.SectionLevels.{t,v,k,i,t,max (t+1) r,o,a} q ∧ R.FlipSamples.{t,v,k,i,t,max (t+1) r,o,a} q := by
  obtain ⟨J,_,hh,hp⟩ := (H.comparison_iff.{t,v,k,i,max (t+1) r,o,a} (x := G.key ψ)
    (L.row.ops G.extension) ι hc (PacketTable.GeneralLinear.headTests.{t,v,k,i,t,max (t+1) r,o}
      (L.table G.extension) M.weilRow (L.row.ops G.extension).linear.group ι hc)).mp ⟨h,pairs⟩
  exact proper_matrix_samples.{u,t,v,k,i,r,o,a,l,f,b,d,z,s,m,α,β,γ} (L := L) J hc ht hh
    ordered rules reflection P below smaller I T hn pr hp geo ord ind hq

end LocalSystem
end Langlands.Endoscopy.Classification
