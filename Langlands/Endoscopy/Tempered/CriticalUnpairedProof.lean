import Langlands.Endoscopy.Tempered.CriticalUnpairedStatement
import Langlands.Endoscopy.Tempered.CriticalFormsProof
import Langlands.Endoscopy.Tempered.CriticalReadoutProof
import Langlands.Endoscopy.Tempered.MokSignsProof
import Langlands.Stabilization.StandardModel.CriticalComponentsProof
import Langlands.Stabilization.StandardModel.ComponentSignsProof
import Langlands.Stabilization.StandardModel.TorusEllipticProof
import Langlands.Stabilization.StandardModel.PureTwoPlaceProof
import Langlands.Stabilization.StandardModel.PureComponentFormsProof
import Langlands.Stabilization.StandardModel.RestrictedProductFormsProof
import Langlands.Stabilization.StandardModel.ComponentFormsProof
import Langlands.Stabilization.StandardModel.ParameterImageProof
import Langlands.Stabilization.StandardModel.RankOneCoverProof
import Langlands.Stabilization.StandardModel.RankOneProof
import Langlands.Stabilization.StandardModel.CriticalBalanceProof
import Langlands.Stabilization.StandardModel.ExceptionalExpansionProof
import Langlands.Stabilization.StandardModel.ExceptionalFamiliesProof
import Langlands.Stabilization.StandardModel.ExceptionalLeviProof
import Langlands.Stabilization.Global.HeckeProductBlocksProof

/-! # The exceptional products on the specified localization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Analysis.OperatorIdeals

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ t l z y d₁ a₁ b₁ c₁ y₁ n₁ g₁
open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean
open Langlands.Endoscopy.Classification
open scoped NumberField
open CriticalTrace Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
universe b₂ z₂

theorem criticalUnpaired :
    CriticalUnpairedStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂} := by
  intro K hs ha σ P E assembled deg Z Idx H D C' V₀ _ _ N a₀ J e R₀ _ ξ A tests M₀ series nonreg
    ready other input
  constructor
  · intro i t h
    dsimp only
    rw [E.D.distinguished.loc.operatorSquare, E.lifts.operatorClass,
      E.D.distinguished.loc.stableSquare, E.lifts.stableClass, E.coords.index, ← h,
      E.coords.localize]
    exact ⟨rfl, rfl⟩
  right
  refine ⟨?_, ?_⟩
  · cases he : E.regime with
    | regular => exact (nonreg he).elim
    | symplecticDouble => exact .inl rfl
    | orthogonalTriple => exact .inr rfl
  obtain ⟨sel, j, D₀, simple, model, ⟨cover⟩, U₀, cov, hg, sources⟩ := input
  let G := sel.data σ.2.1 j
  let ψ := G.ψ
  let φ := E.linear assembled deg
  let t₀ := D.t φ
  let c₀ := D.c φ
  let R := K.supplementary
  obtain ⟨res, bounds⟩ := ready.bounds
  obtain ⟨surj, ⟨π⟩, pres⟩ := K.traces K.family K.levels K.projection K.weights K.multiplicity
    R.leading R.positive J t₀ c₀ U₀ cov ready.admissible ready.symmetric
    (res.traceable t₀ c₀) (res.bounded t₀ c₀ bounds)
  let he := surj e.val (ready.lift e model)
  obtain ⟨ρ, α, hρ, hα, _, applyForms⟩ := criticalForms criticalComponents componentSigns
    torusElliptic mokSigns E.A E.regime E.D E.inputs ψ G.det
  obtain ⟨L, source⟩ := sources he π ρ α hρ hα
  obtain ⟨_, X, C, bar, adj, roots, terms, sep, products, pureTerms⟩ :=
    pureTwoPlace pureComponentForms restrictedProductForms componentForms parameterImage
      componentSigns hs ha ψ G.abelian G.barred G.adjoint G.roots G.split E.D E.inputs
      G.places G.admissible (fun i => α i.val) L j
  obtain ⟨grouped, P₀, T, B₀, packet, active, fin, loc⟩ :=
    source X C bar adj roots terms sep products
  have comp := ready.ordinary e D₀ X simple terms grouped
  obtain ⟨block, _⟩ := rankOneCover cover X.barred
  have away := ready.away _ other
  let G₀ := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
  let b₀ := classicalConstant (outerStabilizer (J.datum e.val) ψ) ψ.Components
  let c := arthurCoefficient D₀ * b₀ / 4
  obtain ⟨_, hp, hb, _, lhs, _⟩ := pres hs ha e.val he X π
  have ids := criticalBalance J φ M₀ hs ha σ e X U₀ he ready.balance lhs
  have coeff : (arthurCoefficient D₀ : ℝ) = J.weight e := by
    exact_mod_cast comp.coefficient.symm.trans (J.coefficient e)
  have hD : 0 < arthurCoefficient D₀ := by
    exact_mod_cast (show (0 : ℝ) < arthurCoefficient D₀ from coeff.symm ▸ J.positive e)
  have : Finite (J.datum e.val).Out := by
    rcases finite_or_infinite (J.datum e.val).Out with hfin | hinf
    · exact hfin
    · exact (hD.ne' (by simp [arthurCoefficient, Nat.card_eq_zero_of_infinite])).elim
  have : Finite ψ.Components := X.components.finite
  have hconst : 0 < b₀ := by
    unfold b₀ classicalConstant
    rw [Subgroup.index_eq_card]
    exact mul_pos (by exact_mod_cast Nat.card_pos) (inv_pos.mpr (by exact_mod_cast Nat.card_pos))
  have hc : 0 < c := div_pos (mul_pos hD hconst) (by norm_num)
  obtain ⟨hn, π', hpres, hbound, hfin⟩ := exceptionalExpansion
    exceptionalLevi K.negative K.hilbert G₀ e.val P₀ T B₀ c hc hp hb packet active fin
  let H' := ExceptionalExpansion.expansion G₀ e.val P₀ T B₀ c hn π'
  have hi := ((heckeProductBlocks ⟨R.place, R.family, R.single, R.rows, R.leading, R.positive⟩ H'.positive hbound).2 (loc hn π')).1
  obtain ⟨_, _, _, arthur, _⟩ := exceptionalFamilies StandardModel.rankOne (R.positive R.leading).1
    J φ M₀ hs ha σ e D₀ X comp block U₀ he hg ids away H' (fun _ => rfl) hpres hfin hi
  obtain ⟨pair, eq, _⟩ := arthur
  obtain ⟨generic, _, ordinary⟩ :=
    applyForms hs ha X terms (G.places.test G.admissible G.split) pureTerms
  have read := (criticalReadout criticalComponents componentSigns torusElliptic
    E.A E.regime E.D (X.terms hs ha)).2.1 (ordinary (G.rotations series)).1
  exact ⟨pair, eq.symm ▸ generic (G.generic series), eq.symm ▸ read⟩

end Langlands.Endoscopy.Tempered
