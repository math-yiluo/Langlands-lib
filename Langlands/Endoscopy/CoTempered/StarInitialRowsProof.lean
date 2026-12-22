import Langlands.Endoscopy.CoTempered.Initial.Readout

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification InitialOrdinary ECR
open scoped Classical

universe u g r i o w t v k a l h f

set_option maxHeartbeats 1400000 in
theorem starInitialRows : StarInitialRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f} := by
  intro W inst
  have hi : inst = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst inst
  intro V _ _ K B J Λ S R ok c P T D U hpresent hp hu hg he hz hπ
  subst U
  obtain ⟨Z⟩ := hz hπ
  let H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D := Z.rules.inputs hg he hπ
  have hq : Z.ops.A D.occ.code = initialInducingCode c :=
    Z.rules.agrees.trans (dualCode c T D)
  obtain ⟨hseg,hres⟩ := readInducing c T Z.ops Z.read
  refine ⟨H,⟨ordinaryRowOfLabels c P T D H hp hπ Z.ordinary Z.labels ?_ (hpresent _) ?_⟩,?_⟩
  · change (Z.ops.res (Z.ops.A D.occ.code)).key = _
    rw [hq]
    exact Z.separate _ _ _ c.mark.ordinary.temp hres
  · change Z.ops.seg (Z.ops.A D.occ.code) = _
    rw [hq,hseg]
  intro ht
  let G := Z.same ht
  have hr (hn : ¬Even c.X.D.b) := readAmbient c T Z.ops (G.read hn)
  refine ⟨{
    E := G.ambient.initial
    aubert := ?_
    good := ?_
    residual := fun hn => (hr hn).2
    label := fun j hn hj => residualLabel c T ht j hn hj (G.residual hn)
    faithful := fun hn => TemperedBlockLabels.faithful (G.residual hn) (G.cat hn)
    f := Z.labels.f
    weil := InitialSegmentLabels.weil c Z.labels
    inducing := hseg
    ambient := fun hn => (hr hn).1
    emb := G.emb
    opposite := G.opposite
    half := fun hn h₁ h₂ => pullAmbient c T Z.ops (G.pull hn h₁ h₂)
    zero := ?_
    rankOne := ?_
  }⟩
  · rintro σ (rfl|rfl)
    · exact Z.rules.agrees
    · have hh : G.ambient.initial.occ = G.ambient.dual c.y.2 := by
        unfold InitialAmbientRow.occ JacquetAmbient.dual
        rw [c.mark.ambient]
        rfl
      rw [hh]
      exact G.agrees
  · intro hn
    have hkey := Z.separate _ _ _ c.T.temp (hr hn).2
    rw [← hkey]
    exact (Z.ops.res (initialAmbientCode c)).good
  · intro hn h₁
    have h := G.zero hn h₁
    exact ⟨h.highest,AubertDerivative.of_multiplicity h.dual,h.restrict⟩
  · intro hn h₁
    have h := G.isolated hn h₁
    exact ⟨AubertDerivative.of_multiplicity h.dual,h.rankOne⟩

end Langlands.Endoscopy.CoTempered
