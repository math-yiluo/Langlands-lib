import Langlands.Endoscopy.Tempered.CriticalLevelStatement

/-! # The proper trace and the restored identity term on a critical row -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open LevelComparison EllipticFamilies

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M p₁ p₂ p₃ v₁ k₁

set_option maxHeartbeats 1500000 in
theorem criticalLevel :
    CriticalLevelStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,M,p₁,p₂,p₃,v₁,k₁} := by
  intro fibre hecke cor levels descent term sum compare split fixed joint ordinary discrete
    partition mult fibres sigma level sums weyl endo P E assembled deg Z Idx H D C' V₀ _ _ N a₀
    J res e φ G t c q Idx' O I R S stab classes V _ _ _ _ _ _ κ L _ _ norm common chars full
  obtain ⟨C, R', C'', expanded, spec, eq, use⟩ :=
    fibre hecke cor levels descent term sum compare split fixed joint ordinary discrete partition
      mult fibres sigma J φ res e O I R S stab classes L norm common chars full
  refine ⟨C, R', C'', expanded, spec, eq, ?_⟩
  intro M₀ hs ha h R₀ _ ξ ψ H₀ A X T identities coeff atLevels
  have applyFibre := use M₀ hs ha h X (classicalConstant H₀ ψ.Components) T
  suffices Grouped X hs ha h (distributions J φ M₀ e) (classicalConstant H₀ ψ.Components) T ∧
      (Descends X hs T → Compared X hs ha h (distributions J φ M₀ e)
        (classicalConstant H₀ ψ.Components)) from
    ⟨this.1, fun desc => ⟨identities, coeff, this.2 desc⟩⟩
  apply applyFibre
  intro f
  obtain ⟨U, hU, fU, Y, e₀, hf, matching, radius, active, unit, value, ⟨reg⟩, ⟨ell⟩⟩ := atLevels f
  let d := G.D.level U hU
  refine ⟨U, hU, fU, Y, hf, matching, radius, ?_⟩
  exact (level sums weyl endo).1 L d (d.fibre (q ∘ classOf) t c) fU X T f hs ha h H₀
    (O.active U) O.iota (fun j => O.contribution D q C'' φ j (Y j)) e₀
    (stable J φ e.val f) (M₀ e f) active unit value reg ell

end Langlands.Endoscopy.Tempered
