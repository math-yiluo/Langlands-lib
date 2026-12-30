import Langlands.Endoscopy.Classification.ProperInducingBlocks
import Langlands.Endoscopy.Classification.ProperPairCover

/-! # Ordered contraction in the coordinates of the inducing blocks -/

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
local instance coordinateTopology (E : PadicField.{t} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology

namespace PacketTable.Transfers.Operators
open OrderedCuts
variable {B : PacketTable.{t,v,k,i,t,max t r,o} K} {D : B.Transfers.{t,v,k,i,t,max t r,o,a}}
    {R : D.Operators} {s : A (B.P x).I} {b : B.C.Block}
    {U : UnitChart E B.C} {ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}

/-- The two orbital formulas use the pullback of the determinant character
through the given matrix coordinates. -/
structure PairIntegrals (R : D.Operators) (U : UnitChart E B.C)
    (ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier)
    (q : B.Presentation x) {s : Packet.A (B.P x).I} {b : B.C.Block}
    (A : D.FactorPair s (project q.keep s) b) where
  ambient : SliceChart.{t,v,k,i,t,r,o,a} R q
  factor : SliceChart.{t,v,k,i,t,r,o,a} R A.presentation
  single : ambient.Single b
  measure : single.Normalized
  factorMeasure : (A.single factor).Normalized
  upper : D.OrderedCuts x s
  lower : D.OrderedCuts q.residual (project q.keep s)
  orbits : PairOrbits ambient A factor upper lower (A.weight factor single (U.single b (ι _)))
  descent : upper.Descent
  upperMatches : upper.Realizes
  lowerMatches : lower.Realizes

/-- One aligned placement per non-simple representative. -/
def MatrixPairs (R : D.Operators) (x : Key K) (U : UnitChart E B.C)
    (ι : ∀ n, (R.linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier) : Prop :=
  ∀ s, ¬ B.SimpleSides x s → ∃ (q : B.Presentation x) (j : Fin q.t) (δ : ZMod 2),
    q.t = 1 ∧ q.Together s δ ∧ D.PairAlignment s (project q.keep s) (q.gl j) δ ∧
    ∀ A : D.FactorPair s (project q.keep s) (q.gl j), A.side = δ →
      Nonempty (PairIntegrals.{t,v,k,i,r,o,a} R U ι q A) ∧ A.TopTests R

theorem MatrixPairs.aligned (h : MatrixPairs.{t,v,k,i,r,o,a} R x U ι)
    (tw : ∀ b, R.linear.BlockTwists b (U.single b (ι _))) :
    AlignedPairs.{t,v,k,i,t,r,o,a,t} R x := by
  intro s hs
  obtain ⟨q,j,δ,ht,hp,ha,hc⟩ := h s hs
  refine ⟨q,j,δ,ht,hp,ha,?_⟩
  intro A he
  obtain ⟨⟨J⟩,top⟩ := hc A he
  exact ⟨⟨⟨J.ambient,J.factor,J.single,U.single _ (ι _),tw _,J.measure,J.factorMeasure,
    J.upper,J.lower,J.orbits,J.descent,J.upperMatches,J.lowerMatches⟩⟩,top⟩

end PacketTable.Transfers.Operators
namespace LocalSystem
open PacketTable.Transfers.Operators
section
variable {L : LocalSystem.{t,v,k,i,t,max t r,o,a} (localWeilGroup F)}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) ((L.table K).C.dim b)}
    {M : (L.table K).TensorCatalog ρ} {e : ReciprocityCandidate E}
    {c : SupercuspidalMap.{t,0,max t r} E}

/-- The GL character identity in ordered descent follows from the same
centered quotients as the induction catalogue. -/
theorem proper_matrix_descent (H : PacketTable.TwistCoordinates (F := F) (E := E) M e)
    (hc : SupercuspidalDeterminantCompatibility E e c) (ht : SupercuspidalTwistCompatibility E e c)
    {ι : ∀ n, ((L.row.ops K).linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    (h : (L.row.ops K).linear.CoherentRows c M.weilRow ι)
    (lower : ∀ G : Index (Quadratic (localWeilGroup F)), G.Smaller x.G → ∀ φ, L.WordPacket G φ)
    (hn : ¬ x.G.Tempered x.ψ) (pr : PrincipalReduction.{t,v,k,i,t,r,o,a} (L.row.ops K) x)
    (pairs : MatrixPairs.{t,v,k,i,r,o,a} (L.row.ops K) x H.chart ι)
    (geo : ∀ s, (L.table K).SimpleSides x s →
      (L.row.transfer K).OverlapGeometry.{t,v,k,i,t,max t r,o,a,α,β,γ} x s)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{t,max t r}) :
    ProperDescent.{t,v,k,i,t,r,o,a,α,β,γ} (L.row.ops K) x := by
  obtain ⟨cat,tw⟩ := induction_twists (L := L.row) H hc ht h
  exact proper_pair_descent.{t,v,k,i,r,o,a,t,α,β,γ} cat lower hn pr (pairs.aligned tw) geo ord

end
open CoTempered.PacketCoordinates CoTempered.OrderedSwap
variable {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) ((L.table G.extension).C.dim b)}
    {M : (L.table G.extension).TensorCatalog ρ} {e : ReciprocityCandidate E}
    {c : SupercuspidalMap.{t,0,max (t+1) r} E}

/-- With the same matrix identifications throughout, only the section and
simultaneous flip tests remain in the proper packet criterion. -/
theorem proper_matrix_samples
    (H : PacketTable.TwistCoordinates.{t,v,k,i,max (t+1) r,o} (F := F) (E := E) M e)
    (hc : SupercuspidalDeterminantCompatibility E e c) (ht : SupercuspidalTwistCompatibility E e c)
    {ι : ∀ n, ((L.row.ops G.extension).linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    (h : (L.row.ops G.extension).linear.CoherentRows.{t,v,k,i,t,max (t+1) r,o} c M.weilRow ι)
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
    (pairs : MatrixPairs.{t,v,k,i,max (t+1) r,o,a} (L.row.ops G.extension) (G.key ψ) H.chart ι)
    (geo : ∀ s, (L.table G.extension).SimpleSides (G.key ψ) s →
      (L.row.transfer G.extension).OverlapGeometry.{t,v,k,i,t,max (t+1) r,o,a,α,β,γ} (G.key ψ) s)
    (ord : SimultaneousTransfer.ParabolicChart.OrdinaryInductionTraceStatement.{t,max (t+1) r})
    (ind : SimultaneousTransfer.ParabolicChart.InductionTraceStatement.{t,t,max (t+1) r,max (t+1) r})
    {q : (L.table G.extension).Presentation (G.key ψ)} (hq : 0 < q.t) :
    let R := L.row.ops G.extension
    (∃ Q, R.ProperPacket.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) (R.sectionValue q) Q) ↔
      R.SectionLevels.{t,v,k,i,t,max (t+1) r,o,a} q ∧ R.FlipSamples.{t,v,k,i,t,max (t+1) r,o,a} q := by
  have descent := proper_matrix_descent.{t,v,k,i,max (t+1) r,o,a,α,β,γ}
    (L := L) (x := G.key ψ) H hc ht h smaller hn pr pairs geo ord
  exact proper_samples.{u,t,v,k,i,r,o,a,l,f,b,d,z,s,m,α,β,γ} ordered rules reflection P below
    smaller I ⟨E,ρ,M,e,c,hc,PacketTable.GeneralLinear.CoherentRows.fromRows.{t,v,k,i,t,max (t+1) r,o} h⟩ T descent ord ind hq

end LocalSystem
end Langlands.Endoscopy.Classification
