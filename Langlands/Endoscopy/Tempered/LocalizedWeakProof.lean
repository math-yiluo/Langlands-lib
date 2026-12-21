import Langlands.Endoscopy.Tempered.LocalizedWeakStatement
import Langlands.Endoscopy.Tempered.PacketSignsProof
import Langlands.Endoscopy.Tempered.TableWeakProof
import Langlands.Endoscopy.Tempered.TableTraceProof
import Langlands.Endoscopy.Tempered.TwoCosetDetectionProof
import Langlands.Endoscopy.Tempered.SimultaneousTraceProof
import Langlands.Endoscopy.Tempered.WeakLeviTestsProof

/-! # Isolating a prescribed local component -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization Langlands.Endoscopy.Classification HarmonicAnalysis
universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J Z p z U H

namespace TablePlace
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    {D : Place.{x,c,G,V,f,h} N F} {k : X}

/-- Retain the same scalar on supported table tests. -/
theorem WeakWith.weak {A : LocalPair.{f,h} F} (hp : P.WeakWith A) : P.Weak := by
  obtain ⟨e, he, _, h⟩ := hp
  exact ⟨e, he, h⟩

private theorem operatorModel {φ : SchwartzBruhat P.H → F} (B : P.BlocksAt D k φ) :
    Nonempty (P.OperatorModel.{u,v,w,i,g,r,o,a,f,h,V} (D.pair k) φ) := by
  obtain ⟨inc, proj, hr, hd, ha⟩ := B
  let M := localModel D k
  exact ⟨⟨M.V, inc, proj, hr, M.R, hd, fun f => M.action (φ f), ha,
    fun f => (M.hasFiniteTrace (φ f)).1⟩⟩

private theorem testMaps (B : P.MatchedAt.{u,v,w,i,g,r,o,a,x,c,G,V,f,h,p,z} D k) :
    P.Realizes (D.pair k) := by
  obtain ⟨φ, ψ, pos, neg, b, ⟨hp⟩, ⟨hn⟩, hval, hmatch⟩ := B
  obtain ⟨M⟩ := operatorModel b
  exact (tableTrace P (D.pair k) φ M).2 ψ pos neg hp hn hval hmatch

private theorem detectEither (h : P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q})
    {C : LocalPair F} {φ : SchwartzBruhat P.H → F} (hop : P.OperatorTests C φ) :
    (∃ p, C.op p ≠ 0) ∧ ∀ f, C.op (φ f) = P.R.value P.p P.z (P.extend f) := by
  rcases h with h | h <;> obtain ⟨T⟩ := h
  · exact P.detect T hop
  · let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
    have : P.haar.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal P.H
      (P.B.group P.x).identity.isOpen (P.B.group P.x).haar
    obtain ⟨hval, f, hf, hn⟩ := twoCosetDetection P T
    refine ⟨⟨φ f, ?_⟩, fun g => (hop g).trans (hval g).1⟩
    rw [hop, hf]
    exact hn

private theorem detectAux (h : P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q})
    {φ : SchwartzBruhat P.H → F} (B : P.BlocksAt D k φ) : ∃ p, (D.pair k).op p ≠ 0 := by
  obtain ⟨M⟩ := operatorModel B
  exact (detectEither h (tableTrace.{u,v,w,i,g,r,o,a,f,h,V,r,r} P (D.pair k) φ M).1).1

end TablePlace

set_option maxHeartbeats 600000 in
/-- Isolate a summand above the given packet component and use its scalar
on both the local pair and the supported tests of the tempered row. -/
theorem localizedWeak :
    LocalizedWeakStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,Z,p,z,U,H} := by
  intro P hpres ht _hlift hd ι _ B A M Q H₀ cse _ hcomp heven J₀ a₀ hx₀ ha₀ N F D C hD
    hsum π hcov T hY ψ hind hlocal
  let x₀ : Signs.X Q cse := ⟨Q.project a₀, hx₀⟩
  obtain ⟨mark, hinj, hsign⟩ := packetSigns Q J₀
  obtain ⟨hmark, hdet⟩ := (hsign a₀).2 _ ha₀
  have hplus := fun h => hdet (heven h)
  have hpacket : Signs.AtPacket Q J₀ x₀.val (P.p.component P.z) := by
    intro a y hy
    change Q.project a = Q.project a₀ ↔ _
    rw [← hinj.eq_iff, ((hsign a).2 y hy).1, hmark]
  -- Choose the origin in the global summation range and read it on both lifts.
  obtain ⟨f, g, j₀, k₀, loc, hf, _, hj, hij, _, _, _, hloc, htranslate⟩ := hcomp
  obtain ⟨i, hi, e, he, hsub⟩ := htranslate x₀
  have hread : C.read (D.distinguished.loc.component (N.component i)) = x₀.val := by
    rw [C.index, ← hi, hloc]
    obtain ⟨a, ha⟩ := A.onto i.val
    rw [← ha, C.localize, hf]
  obtain ⟨hmatch, haux, hexp⟩ := hlocal i
    (by rw [D.distinguished.loc.operatorSquare, N.operatorClass, hread]; exact hpacket)
    (by rw [D.distinguished.loc.stableSquare, N.stableClass, hread]; exact hpacket)
  -- Each tuple of real tests gives one archimedean test for all components.
  have hx := hexp j₀ hj hij e he (fun y => (hsub y).1)
  obtain ⟨_, _, _, _, hfac, htrans⟩ := simultaneousTests D hD
  obtain ⟨hcoord, hc, hlevi⟩ := weakLeviTests π hcov e.toEmbedding T
  have hr := hlevi D.comparison _ hx (fun t => ⟨fun v => ψ v (t v), fun _ => rfl⟩)
  have : ∀ v, Nonempty ((T.tests e.toEmbedding).Y v) := hY
  refine ⟨i, hread, ?_⟩
  refine tableWeakOfDetection P hpres ht hplus D.comparison i hsum hfac htrans
    (TablePlace.testMaps hmatch) (fun _ => TablePlace.detectEither hd) ?_ (T.tests e.toEmbedding)
    (Signs.coord (M := M) e.toEmbedding) hcoord hc hind hr.1
  intro v
  obtain ⟨Q', hQ, φ, hφ⟩ := haux v
  exact TablePlace.detectAux hQ hφ

end Langlands.Endoscopy.Tempered
