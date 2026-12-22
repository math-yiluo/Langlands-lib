import Langlands.Endoscopy.CoTempered.JacquetChains

/-! # The two strings on the assigned tempered occurrences -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open Langlands.MoeglinWaldspurger MixedPoints MixedOccurrence MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h f q

namespace JacquetNegative
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [dec : DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p} {P : F.TopologicalData}
    (M : JacquetNegative.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} D F P)

private theorem starts (A : JacquetAmbient c T D)
    (I : ExistenceInputs c.N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b) : M.Starts A := by
  constructor
  · have std : S.IsStandardModule ((B.packet c.pres.residual).label c.T.inducingOcc)
        c.mark.hnt.m₀ c.mark.hnt.τ₀ :=
      (congrArg (fun Y : StarMember.{g,r,i,o} =>
        S.IsStandardModule (Y.packet.label Y.occ) c.mark.hnt.m₀ c.mark.hnt.τ₀) c.T.inducing).mp
          c.mark.hnt.standard₀
    have he : M.U.symm (TableOcc.code D.occ) =
        ⟨(B.P c.pres.residual).group,(B.packet c.pres.residual).label c.T.inducingOcc⟩ :=
      JacquetHead.preimage M.action D.assigned c.T.inducingOcc
    rw [he]
    exact M.read _ _ _ _ _ std.1 std.2.1 (M.sub _ _ _ _ std)
  · intro s hs
    obtain ⟨G,τ,_,std⟩ := hs
    have he : M.U.symm (TableOcc.code (A.dual s)) =
        ⟨(B.P c.key).group,(B.packet c.key).label (c.N.matchOcc ⟨c.y.1,s⟩)⟩ :=
      JacquetHead.preimage M.action A.assigned _
    rw [he, c.N.preserves]
    have hr := M.read (B.P c.key).group (c.N.label _ s) _ G τ std.1 std.2.1 (I.sub _ _ _ _ std)
    rw [show c.X.D.b = c.X.D.factors.b.val from rfl,
      JacquetHead.project_hnt S M.line M.z _ _ M.gl _ _ c.X.gl] at hr
    exact hr

private theorem data
    (neg : HNTNegativeStatement.{f,q,w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (A : JacquetAmbient c T D) (H : A.Laws) (hs : M.Starts A) :
    Nonempty (HNTChains.Data.{f,q,w,max o t,o} F P M.ρ M.x (A.setting H)) := by
  have hdec : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  obtain ⟨L,hL⟩ := neg F P M.ρ M.x (tableSpectrum B T.L T.code T.jac) c.X.block
    (fun _ => True) M.N M.U M.H (fun d _ => M.commute d)
    (fun a b hr y d _ => M.negative a b hr y d) (fun σ d _ => M.positive σ d)
    (fun σ d _ => T.top σ c.X.block d)
  exact ⟨⟨M.z,M.offset,M.base,L,(hL _ _).mpr hs.1,fun s h => (hL _ _).mpr (hs.2 s h)⟩⟩

end JacquetNegative

theorem jacquetChains : JacquetChainsStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} := by
  intro criterion neg points runs chains central V _ _ K B J Λ S R W _ ok c T D p _ F P M A H I
  have hs := M.starts A I
  have hd := M.data neg A H hs
  refine ⟨hs,hd,?_⟩
  intro present unique
  have crit : T.system.Criterion := criterion (tableSpectrum B T.L T.code T.jac)
    (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
  apply (chains points runs F P M.ρ M.x T.system crit).2 (A.setting H) hd.some
  intro odd empty
  obtain ⟨Z⟩ := present odd empty
  exact (central Z odd empty I unique).2.2

end Langlands.Endoscopy.CoTempered
