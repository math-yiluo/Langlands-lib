import Langlands.Endoscopy.CoTempered.MixedPlane
import Langlands.Endoscopy.CoTempered.MixedSignProof
import Langlands.Endoscopy.CoTempered.MixedTransitionProof
import Langlands.Endoscopy.CoTempered.MixedCrossProof
import Langlands.Endoscopy.CoTempered.MixedPairingProof
import Langlands.Endoscopy.CoTempered.MixedRankProof
import Langlands.Endoscopy.CoTempered.MixedShiftProof
import Langlands.Endoscopy.CoTempered.MixedGammaProof
import Langlands.Endoscopy.CoTempered.MixedReplacementProof
import Langlands.Endoscopy.CoTempered.MixedOppositeProof
import Langlands.Endoscopy.CoTempered.InitialZetaProof
import Langlands.Endoscopy.CoTempered.RawZetaProof
import Langlands.Endoscopy.CoTempered.JacquetZetaProof
import Langlands.Endoscopy.CoTempered.StarSummandProof

/-! # Transport of the scalar equation through an inner plane packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l n f j₁
set_option maxHeartbeats 1800000

private theorem crossing {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {m n m' n' : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) m}
    {G : ARep nonarchimedean (weilSubgroup F E) n}
    {A' : ARep nonarchimedean (weilSubgroup F E) m'}
    {G' : ARep nonarchimedean (weilSubgroup F E) n'}
    (hm : m = m') (hA : HEq A A') (hn : n = n') (hG : HEq G G') :
    MixedCross.ratio lift ψ μ A G = MixedCross.ratio lift ψ μ A' G' := by
  subst m' n'
  rw [eq_of_heq hA, eq_of_heq hG]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {W : Type w} [DecidableEq W] {x y base z : Key K}
    {p : B.Presentation x} {N : p.Counts} {q : B.Presentation y} {H : q.Counts}
    {X : StarCaseData.{u,g,r,i,o,w} W} {C : StarChain X.φ₀ X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual X.block = X.block}
    {Y : StarData.{u,g,r,i,o}} (E : MixedGamma.Expansion X C Y) (j : N.Occ)
    (A : MixedPlane R p N q H base z (MixedShift.replacement X C dual hρ hg).blocks)

/-- The marked sign data for a same-type crossing. The last two conditions
compare the inner packet directly with the derivative system. -/
structure Same where
  family : MixedSplit.Family X.D.factors.lift E.A (swapRep X.D.factors.gl)
  diag : MixedRank.Diagonal X.D.factors.lift family.X (MixedShift.replacement X C dual hρ hg).blocks
  T : MixedPairing.Comparison J y x
  s : Packet.A (B.P y).I
  norm : MixedSplit.Normalizations.{u,t,v,k,i,g,r,o,a,n} X.D.factors.lift E.A
    (swapRep X.D.factors.gl) X.D.factors.ψE X.D.factors.μ family T s
  move : T.move s = p.component p.flipAll
  inverse : T.dual (A.J.ambient ((B.packet x).label (N.matchOcc j))) = (B.packet x).label (N.matchOcc j)
  i₀ : (B.packet base).Occ
  inducing : A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient i₀
  coord : (B.P z).I
  erase : A.U.erase s = Packet.e coord
  M : MixedShift.Data.{u,g,r,i,o,w,f,j₁} X C
  duality : M.dual = dual
  labels : (B.packet z).Occ → M.S.Rep
  values : ∀ b, B.sign z b (Packet.e coord) = M.S.gen (labels b) X.block X.D.b
  identify : ∀ b, A.J.ambient ((B.packet x).label (N.matchOcc j)) = A.V.quotient b → labels b = M.τ

private theorem rankSign (M : MixedShift.Data.{u,g,r,i,o,w,f,j₁} X C) (hd : M.dual = dual) :
    let D := (MixedShift.replacement X C dual hρ hg).blocks
    correction (natBlocks (D.extend D.diagonal)) D.gl.1 D.gl.2.val = M.rankSign := by
  subst dual
  rfl

variable {A E j}
/-- A single marked occurrence determines the dual head, the sign of the
inner constituent, and the numerator of the corrected gamma quotient. -/
theorem Same.comparison (U : Same.{u,g,r,i,o,w,t,v,k,a,n,f,j₁} E j A)
    (real : R.Realizes p N) (facts : StarMixedFacts R x) :
    ExtendsAtZero (fun s => U.M.rankSign *
      MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ E.A (swapRep X.D.factors.gl) s)
      (B.sign x (N.matchOcc j) (p.component p.flipAll) / U.M.value) := by
  obtain ⟨k, b, hk, hmult, hquot, hsign⟩ := (A.action real facts).2.2.2 j U.i₀ U.inducing
  have hl : (B.packet x).label (N.matchOcc j) = U.T.dual ((B.packet y).label k) := by
    rw [hk, U.inverse]
  obtain ⟨pair, ind, ecr, -⟩ := facts x le_rfl
  have he := mixedSign mixedTransition mixedCross mixedPairing X.D.factors.lift U.family.base
    X.D.factors.ψE X.D.factors.μ U.family.X U.family.k U.family.parity U.family.temp
    J y x U.T U.s (facts _ A.degree).1 pair ind ecr U.norm.minus U.norm.whole U.norm.plus
      k (N.matchOcc j) hmult hl
  rw [mixedRank _ _ _ U.diag, rankSign (hρ := hρ) (hg := hg) U.M U.duality,
    crossing _ _ _ U.family.mixedDim U.family.mixed U.family.glDim U.family.gl,
    U.move, hsign U.s, U.erase, U.values, U.identify b (hk.symm.trans hquot)] at he
  exact he

private theorem noComponent (T : StarKeyData Y B p)
    (bad : ¬ B.C.goodType (B.P x).group (p.gl T.j)) : Y.su = none := by
  have h := T.su
  rw [starGenerator, dite_eq_right bad] at h
  have aux {I J : Type i} (e : I = J) (u : Option I) (hu : HEq u (none : Option J)) : u = none := by
    subst J
    exact eq_of_heq hu
  exact aux (congrArg StarMember.J T.ambient) _ h

private theorem residual_value {U V : StarMember.{g,r,i,o}} {j : Option U.J} {k : Option V.J}
    (h : U = V) (hj : HEq j k) : U.value j = V.value k := by
  subst V
  rw [eq_of_heq hj]

variable {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

/-- Transport the equation at the smaller mixed member in both parity cases. -/
theorem equation (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (hc : C.CaseC) (E : MixedGamma.Expansion c.X C Y)
    {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (A : MixedPlane R p N q H base z (MixedShift.replacement c.X C dual hρ hg).blocks)
    (real : R.Realizes p N) (facts : StarMixedFacts R x) (T : StarKeyData Y B p)
    (j : N.Occ) {M : StarMaps Y} (hat : StarAt R p N j T M)
    (gl : p.gl T.j = c.pres.gl c.T.j)
    (types : ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P c.key).group b)
    (hr : Y.residual = c.X.D.residual) (he : HEq Y.eτ c.X.D.eτ)
    (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (Same.{u,g,r,i,o,w,t,v,k,a,n,f,j₁} E j A)) : Y.Equation → c.X.D.Equation := by
  have hb : Y.b = c.X.D.b := by rw [← T.adim, gl, c.T.adim]
  have hv : Y.residualValue = c.X.D.residualValue := residual_value hr he
  by_cases ty : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)
  · obtain ⟨U⟩ := good ty
    have hval : Y.ambientValue = B.sign x (N.matchOcc j) (p.component p.flipAll) := by
      rw [(starSummand R p).1 T, hat.ambient]
    have hsq : Y.ambientValue ^ 2 = 1 := by
      rw [hval]
      rcases (facts _ le_rfl).1.2 (N.matchOcc j) (p.component p.flipAll) with h|h <;>
        rw [h] <;> norm_num
    apply (mixedShift mixedReplacement mixedGamma initialZeta rawZeta jacquetZeta
      c.X C Y hc E U.M _ hb hv hsq).2
    rw [hval]
    exact U.comparison real facts
  · have bad : ¬ B.C.goodType (B.P x).group (p.gl T.j) := by rwa [gl, types]
    have parity : c.X.block = C.ρ → c.X.D.b % 2 ≠ C.d % 2 := by
      intro h₀ h₁
      have hm := C.mem C.d le_rfl C.dt rfl
      rw [← h₀] at hm
      apply ty
      apply (c.blocks.parity _ hm).mpr
      simp only [Nat.even_iff, h₁]
    exact (mixedOpposite mixedGamma initialZeta rawZeta jacquetZeta c.X C Y hc E
      (noComponent c.T ty) (noComponent T bad) parity hb hv).2.2.2

end Langlands.Endoscopy.CoTempered.MixedPlane
