import Langlands.Endoscopy.CoTempered.MixedLabel
import Langlands.Endoscopy.CoTempered.MixedTable
import Langlands.Endoscopy.CoTempered.JacquetWord
import Langlands.Endoscopy.CoTempered.JacquetAmbient
import Langlands.Endoscopy.CoTempered.MixedCase

/-! # The two marked quotients in the packet realization of case (4c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter MixedReplacement
open Langlands.Classification.LeftCuspidalDerivative SmoothRep ECR.NegativeExtraction
open scoped Classical
universe u g r i o w t v k a l n f h₀
namespace MixedMarked

/-- An embedding on the negative line, together with single Jacquet
multiplicities and the action of Aubert duality on the two end classes. -/
def Embeds {U : Type w} (J : ℕ → Module.End ℕ (U →₀ ℕ)) (d k s : ℕ) (a t : U) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u f,u}) (x : ℝ) (G : ℕ → LocalGroup.{u})
    (_ : ∀ n, NonarchimedeanGroup (G n).X) (L : Line F T ρ x G U) (b : ℕ)
    (N : ℕ → Module.End ℕ (U →₀ ℕ)) (z : ℤ) (m : ℕ) (D : GLObject.{u,f} F T m)
    (π : GroupObject.{u,f} G (powerRank ρ.rank k (powerRank ρ.rank s m)))
    (hπ : π.IsIrreducible) (hτ : (L.induce m D).IsIrreducible) (A : Equiv.Perm U),
    2 * (x + (z : ℝ)) + (d : ℝ) = 1 ∧ powerRank ρ.rank k (powerRank ρ.rank s m) ≤ b ∧
    (letI := T.topology; D.HasFiniteLength) ∧
    L.Reads b N (fun e => d ≤ e ∧ e ≤ d+2*s ∧ e % 2 = d % 2) ∧
    IsSubrepresentation π (L.induce _ (JacquetWord.product F T ρ x D z k s)) ∧
    (∀ e, d ≤ e → e ≤ d+2*s → e % 2 = d % 2 → ECR.AubertDerivative A (N e) (J e)) ∧
    A (L.name _ (irreducibleIsoClass π hπ)) = a ∧ A (L.name m (irreducibleIsoClass _ hτ)) = t

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (D' : StarData.{u,g,r,i,o})
    (E : MixedGamma.Expansion c.X C D')
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts} (j : N.Occ)
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    {dual : W → W} {hg : dual c.X.block = c.X.block} {hρ : dual C.ρ = C.ρ}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)

/-- The split comparison, the inner tempered presentation, and Jacquet data
for the two marked classes. No occurrence of either inner packet is chosen. -/
structure Data where
  Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)
  diag : MixedRank.Diagonal c.X.D.factors.lift Y.X (MixedShift.replacement c.X C dual hρ hg).blocks
  T : MixedPairing.Comparison J y x
  s : Packet.A (B.P y).I
  norm : MixedSplit.Normalizations.{u,t,v,k,i,g,r,o,a,n} c.X.D.factors.lift E.A
    (swapRep c.X.D.factors.gl) c.X.D.factors.ψE c.X.D.factors.μ Y T s
  paired : B.Paired y
  move : T.move s = p.component p.flipAll
  inverse : T.dual (A.J.ambient ((B.packet x).label (N.matchOcc j))) =
    (B.packet x).label (N.matchOcc j)
  table : JacquetTable B W
  swap : JacquetSwap.{u,g,r,i,o,w,t,v,k,h₀} c.blocks table.L
  amb : JacquetAmbient c table swap
  laws : amb.Laws
  inputs : (amb.setting laws).Inputs
  res : MixedTable.Fiber table.L h.residual
  ext : MixedTable.Fiber table.L z
  one : h.t = 1
  good : {j // B.C.goodType (B.P z).group (h.gl j)}
  keep : ∀ i, table.L.label z (h.keep i) = table.L.label h.residual i
  added : ∀ b, table.L.label z (h.places (.inr (good,b))) = (c.X.block,c.X.D.b)
  erase : A.U.erase s = e (h.places (.inr (good,false)))
  diff : (B.P q.residual).group ≠ (B.P y).group
  I : Module.End ℕ (TableIrr B →₀ ℕ)
  cover₀ : res.Covers A.F I (natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base)
  cover : ext.Covers A.V I (natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base +
    Multiset.replicate 2 (c.X.block,c.X.D.b))
  base : MixedTail.Data.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
    (tableSpectrum B table.L table.code table.jac) C swap.occ I
  enlarged : (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    ∀ D : StarChain (c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b))
      (table.system.cotValue (amb.dual c.y.2)),
    D.ρ = C.ρ → D.d = C.d → D.t = C.t → D.m = C.m → D.CaseC →
    Nonempty (MixedTail.Data.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
      (tableSpectrum B table.L table.code table.jac) D (amb.dual c.y.2) I)
  positive : ¬ (B.group q.residual).Tempered (A.J.residual ((B.packet p.residual).label j.1))
  first : Embeds.{u,max (r+1) g v,f} (table.jac C.ρ) C.d (C.m-1) ((C.t-C.d)/2)
    (TableOcc.code swap.occ) ⟨(B.P q.residual).group,A.J.residual ((B.packet p.residual).label j.1)⟩
  second : (c.X.block ≠ C.ρ ∨ c.X.D.b < C.d) →
    Embeds.{u,max (r+1) g v,f} (table.jac C.ρ) C.d (C.m-1) ((C.t-C.d)/2)
      (TableOcc.code (amb.dual c.y.2)) ⟨(B.P y).group,A.J.ambient ((B.packet x).label (N.matchOcc j))⟩
  top : c.X.block = C.ρ → C.t ≤ c.X.D.b → ∀ a : L.Occ,
    A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient a.1 →
    A.J.ambient ((B.packet x).label (N.matchOcc j)) = A.V.quotient (L.matchOcc a) →
    MixedLabel.AtTop.{u,w,max o t,max (r+1) g v,i,o,max g (r+1),f}
      (tableSpectrum B table.L table.code table.jac) C.ρ c.X.D.b C.d C.t I
      (res.occ a.1) (ext.occ (L.matchOcc a)) ⟨(B.P q.residual).group,A.F.quotient a.1⟩
      ⟨(B.P y).group,A.V.quotient (L.matchOcc a)⟩

end MixedMarked

/-- Construct the same-type input to the scalar step from the marked
embeddings, the packet comparisons and the Jacquet realizations. -/
def MixedMarkedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (D' : StarData.{u,g,r,i,o})
    (E : MixedGamma.Expansion c.X C D')
    {x y z : Key K} {p : B.Presentation x} {N : p.Counts} (j : N.Occ)
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    {dual : W → W} {hg : dual c.X.block = c.X.block} {hρ : dual C.ρ = C.ρ}
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks),
    C.CaseC → (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    MixedMarked.Data.{u,g,r,i,o,w,t,v,k,a,l,n,f,h₀} c C D' E j A →
    Nonempty (MixedCase.Same.{u,g,r,i,o,w,t,v,k,a,l,n,max o t,o} c C D' E j A)

#check MixedMarkedStatement
end Langlands.Endoscopy.CoTempered
