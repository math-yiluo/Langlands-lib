import Langlands.Endoscopy.CoTempered.StarTests

/-! # From the equation and the diagram to a distinguished summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MainDiagram
open scoped Classical

universe u g r i o w t v k a l d e h f b j m n

set_option maxHeartbeats 1800000 in
theorem starTests : StarTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,d,e,h,f,b,j,m,n} := by
  intro lem L₀ _ _ L G hG K x p N bounds real stage
  have packet : L.PacketInput x.G := by
    rcases bounds with eq | lt
    · rw [eq]
      exact hG
    · exact ⟨fun ψ _ => hG.2 x.G lt ψ, fun H h => hG.2 H (h.trans lt)⟩
  have tests : HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops K) p N := by
    cases x with
    | mk G' eq ψ =>
      subst K
      intro z
      let := stage.dec
      obtain ⟨U, eqn⟩ := lem.reduction lem.select lem.existence lem.removal lem.gamma
        lem.induction.1 lem.induction.2 lem.chain lem.scalar lem.good lem.values lem.mixed
        lem.one lem.summand (L.ops G'.extension) stage.S stage.W stage.ok stage.catalog
        stage.steps N real z (stage.inducing z) (stage.source z) (stage.existence z)
        (stage.pure z) (stage.removal z)
      obtain ⟨C, paths⟩ := stage.paths z U
      have atU := U.diagram C.maps rfl
      refine ⟨U.s, U.X, U.key, C.maps, atU, ?_⟩
      let := U.X.nonarchimedean
      obtain ⟨countable, analytic⟩ := paths
      exact (lem.diagram lem.image lem.standard lem.classicalDiagram lem.scalar L G' ψ packet
        p N ⟨z,U.s⟩ U.key C atU analytic).2.2.2 eqn
  exact ⟨tests, fun S mf => ((lem.summand (L.ops K) p).2 N S mf).2 tests⟩

end Langlands.Endoscopy.CoTempered
