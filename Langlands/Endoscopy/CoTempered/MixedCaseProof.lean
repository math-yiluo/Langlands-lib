import Langlands.Endoscopy.CoTempered.MixedCase

/-! # Proof of the scalar transition at the two marked packets -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.Transfers.Operators
open Packet Parameter MixedReplacement
open scoped Classical
universe u g r i o w t v k a l n f j₁
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

namespace MixedCase
variable (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
  (C : StarChain c.X.φ₀ c.X.p₀) {x : Key K} {p : B.Presentation x}
  {dual : W → W} {hg : dual c.X.block = c.X.block} {hρ : dual C.ρ = C.ρ}

private theorem ofNone {I J : Type i} (h : I = J) (x : Option I) (hx : HEq x (none : Option J)) :
    x = none := by
  subst J
  exact eq_of_heq hx

private theorem noGenerator {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p)
    (bad : ¬ B.C.goodType (B.P x).group (p.gl T.j)) : D.su = none := by
  have h := T.su
  rw [starGenerator, dite_eq_right bad] at h
  exact ofNone (congrArg StarMember.J T.ambient) _ h

private theorem sameResidual {U V : StarMember.{g,r,i,o}} {j : Option U.J} {k : Option V.J}
    (h : U = V) (hj : HEq j k) : U.value j = V.value k := by
  subst V
  rw [eq_of_heq hj]

private theorem sameCorrection (M : MixedShift.Data.{u,g,r,i,o,w,f,j₁} c.X C)
    (h : M.dual = dual) :
    correction (natBlocks ((MixedShift.replacement c.X C dual hρ hg).blocks.extend
      (MixedShift.replacement c.X C dual hρ hg).blocks.diagonal)) c.X.block c.X.D.b = M.rankSign := by
  subst dual
  rfl

end MixedCase

open MixedCase

theorem mixedCase : MixedCaseStatement.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁} := by
  intro replacement action head realize aubert order acts sign transition cross pairing rank split
    shift opp gamma initial raw zeta summand V _ _ K B J Λ S R W _ ok c C hc D' E x y z p N j q H h L
    dual hg hρ A T M hd hat hdeg hs hm hg₀ htype hr he good
  have ha := (action head realize aubert order acts R p N q H h L _ A).1
  refine ⟨x,p,N,j,D',T,M,hat,ha,?_,hs,hm,?_⟩
  · let D := MixedShift.replacement c.X C dual hρ hg
    have hb := C.mem C.d le_rfl C.dt rfl
    have ht := C.mem C.t C.dt le_rfl C.parity
    have hk : D.φ.count (D.ρ,D.d) = D.k + 2 := by
      change C.m = C.m - 2 + 2
      have := hc.2.2.1
      omega
    obtain ⟨_,_,_,hp,heq,_⟩ := replacement D c.X.dim (fun _ _ => True)
      (fun z hz => ⟨c.blocks.length_pos hz,hd z hz,trivial⟩) C.hd C.dt C.parity.symm hk ht
      (c.blocks.dim_pos hb)
    rw [← T.degree₀, hdeg, ← c.X.degree]
    change degree c.X.dim D.blocks.residual < D.originalDegree c.X.dim
    omega
  have hb : D'.b = c.X.D.b := by rw [← T.adim, hg₀, c.T.adim]
  have hr' : D'.residualValue = c.X.D.residualValue := sameResidual hr he
  by_cases ty : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)
  · obtain ⟨U⟩ := good ty
    obtain ⟨_,b,hb',hcomp⟩ := split sign transition cross pairing rank action head realize aubert order acts
      _ _ _ _ _ U.Y R p N q H h L _ A U.diag U.T U.s U.norm U.paired U.move j U.i₀ U.inducing U.inverse
    have hval : D'.ambientValue = B.sign x (N.matchOcc j) (p.component p.flipAll) := by
      rw [(summand R p).1 T, hat.ambient]
    have hsq : D'.ambientValue ^ 2 = 1 := by
      rw [hval]
      rcases A.paired.2 (N.matchOcc j) (p.component p.flipAll) with h'|h' <;> rw [h'] <;> norm_num
    apply (shift replacement gamma initial raw zeta c.X C D' hc E U.M _ hb hr' hsq).2
    rw [hval, ← sameCorrection c C (hg := hg) (hρ := hρ) U.M U.duality]
    rw [U.erase,U.values,U.identify b hb'] at hcomp
    exact hcomp
  · have ty' : ¬ B.C.goodType (B.P x).group (p.gl T.j) := by
      rw [hg₀, htype]
      exact ty
    have parity : c.X.block = C.ρ → c.X.D.b % 2 ≠ C.d % 2 := by
      intro h₀ h₁
      have hm₀ := C.mem C.d le_rfl C.dt rfl
      rw [← h₀] at hm₀
      apply ty
      apply (c.blocks.parity _ hm₀).mpr
      simp only [Nat.even_iff, h₁]
    exact (opp gamma initial raw zeta c.X C D' hc E (noGenerator c.T ty) (noGenerator T ty')
      parity hb hr').2.2.2
end Langlands.Endoscopy.CoTempered
