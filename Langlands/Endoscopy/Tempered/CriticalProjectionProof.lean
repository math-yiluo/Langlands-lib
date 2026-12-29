import Langlands.Endoscopy.Tempered.CriticalProjectionStatement
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Classification.ResidualGenerators

/-! # Specializing the smaller conclusions on residual ordered pairs -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q b₁ c₁ d₁

theorem criticalProjection :
    CriticalProjectionStatement.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      M,J,Z,T,Q,b₁,c₁,d₁} := by
  intro F _ _ L 𝒜 late spectral H C below restricted site E mem P D allowed charts
  have smaller : ∀ (K : Option (Quadratic F)) (q : Key K), q.G.Smaller H →
      (L.transfer K).ECR1 q ∧ (L.transfer K).ECR2 q := by
    rintro K ⟨G, rfl, ψ⟩ lt
    obtain ⟨_, _, _, _, _, _, _, allG, _⟩ := below G lt
    exact (allG ψ).1.2
  refine ⟨fun q _ lt _ => (smaller _ q lt).2, ?_, ?_⟩
  · intro q eq lt temp z n hn ha
    obtain ⟨Y, A, kernel, geo, gen⟩ := charts ⟨n, hn, ha⟩ q eq lt temp z
    have add := ((localFactors P.B).2.2 P.D q z).1
    change q.G.degree < H.degree at lt
    have pos := smaller P.K (P.D.choice q z).pos.key
      (show (P.D.choice q z).pos.key.G.degree < H.degree by omega)
    have neg := smaller P.K (P.D.choice q z).neg.key
      (show (P.D.choice q z).neg.key.G.degree < H.degree by omega)
    exact kernel.tensorRelation geo pos.1 neg.1 A gen ((smaller _ q lt).2 z) n
  · intro assembled finite tests
    exact (restricted site E mem assembled finite tests).2.2.2.2

end Langlands.Endoscopy.Tempered
