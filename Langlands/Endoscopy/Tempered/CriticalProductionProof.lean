import Langlands.Endoscopy.Tempered.CriticalProductionStatement

/-! # Selecting the comparison at a supplied row -/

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
universe U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁
open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean
open Langlands.Endoscopy.Classification
open scoped NumberField

set_option maxHeartbeats 5000000 in
theorem criticalProduction :
    CriticalProductionStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} := by
  intro laws hs ha σ F _ _ L 𝒜 spectral N supply H₀ eq P E matched assembled finite tests deg lower
  obtain ⟨Z, Idx, H, D, C', V₀, gv, tv, N₀, a₀, J, e, R₀, gr, ξ, A, regular, singleton, exceptional⟩ :=
    supply H₀ eq P E matched assembled finite tests deg lower
  let facts := laws.family
  by_cases one : (E.regime = .regular ∧ Fintype.card E.index = 1) ∨ E.Single
  · obtain ⟨pres, src⟩ := singleton one
    obtain ⟨T, j, hj, build⟩ := laws.singleton facts laws.double laws.labels laws.doubled hs ha σ
      E assembled deg pres one J e ξ A
    obtain ⟨j', allowed, tested, localData⟩ := src T j hj
    obtain ⟨ker, split, project⟩ := build j' allowed tested
    exact ⟨T.data σ.2.1 j', project (localData ker split)⟩
  by_cases reg : E.regime = .regular
  · have long : 2 ≤ Fintype.card E.index := by
      obtain ⟨pos, le, _⟩ := (laws.labels E.L.signs _ rfl).1 (reg ▸ E.pattern) _ rfl
      have ne : Fintype.card E.index ≠ 1 := fun h => one (.inl ⟨reg, h⟩)
      omega
    obtain ⟨Ac, simple, res, U₀, cov, adm, sym, lift, bounds, trivialX, covers, unitary, src⟩ :=
      regular reg long
    obtain ⟨T, he, j, hj, build⟩ := laws.regular facts laws.spectral laws.labels hs ha σ
      E assembled deg reg long J e ξ A Ac simple res U₀ cov adm sym lift bounds trivialX covers unitary
    obtain ⟨j', allowed, tested, localData⟩ := src T he j hj
    obtain ⟨ker, split, project⟩ := build j' allowed tested
    exact ⟨T.data σ.2.1 j', project (localData ker split)⟩
  · have ns : ¬ E.Single := fun h => one (.inr h)
    obtain ⟨T, j, Ac, res, U₀, cov, adm, sym, lift, bounds, mem, unitary, src⟩ := exceptional reg ns
    let K := facts.probes
    let R := K.supplementary
    obtain ⟨he, π, build⟩ := laws.exceptional K.traces K.family R.leading facts.balance
      laws.expansion laws.levi K.negative laws.rankOne facts.rank K.levels K.projection K.weights
      K.multiplicity R.positive laws.blocks ⟨R.place, R.family, R.single, R.rows, R.leading, R.positive⟩
      K.hilbert σ hs ha E assembled deg reg ns J e ξ A T j Ac res U₀ cov adm sym lift bounds mem unitary
    exact ⟨T.data σ.2.1 j, build (src he π)⟩

end Langlands.Endoscopy.Tempered
