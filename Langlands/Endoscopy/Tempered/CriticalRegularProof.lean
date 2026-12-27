import Langlands.Endoscopy.Tempered.CriticalRegularStatement

/-! # Assembly for regular rows with at least two blocks -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Data MokComponents
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality
open TwistedBalance CriticalBalance EllipticFamilies

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M d₁ a₁ b₁ c₁ y₁ n₁ g₁
set_option maxHeartbeats 4000000 in
theorem criticalRegular :
    CriticalRegularStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,d₁,a₁,b₁,c₁,y₁,n₁,g₁} := by
  intro L spectral labels hs ha σ P E assembled deg reg large Z Idx H D C' V₀ _ _ N a₀ J e
    R₀ _ ξ A Ac simple φ t₀ c₀ res U₀ cov admiss symm lifts bounds trivialX covers unitary
  obtain ⟨center, T, all, _⟩ := L.realization L.kernel L.blocks L.forms L.image L.signs L.finite
    L.infinite L.tests hs ha σ E deg J e ξ A
  let K := L.probes
  obtain ⟨he, π, j, hj, selected⟩ := spectral L.kernel K.traces K.family K.levels K.projection
    K.weights K.multiplicity K.supplementary.leading K.supplementary.positive L.place L.critical
    L.two L.packet K.localize.linear L.components L.signs L.torus K.supplementary.traces
    hs ha E assembled deg A.p A.seed center J e A.places T.τ T.arch res U₀ cov admiss symm lifts bounds
  refine ⟨T, he, j, hj, ?_⟩
  intro j' same hv D₀ ψ q
  obtain ⟨test, applyPlace⟩ := selected j' same hv
  obtain ⟨generic, split, _⟩ := all j'
  refine ⟨test, split, ?_⟩
  intro sources ρ α hρ hα
  obtain ⟨R, src⟩ := sources ρ α hρ hα
  refine ⟨R, ?_⟩
  intro X C barred adjoint roots terms sep products
  obtain ⟨⟨M₀, bal, comp, away⟩, Q, op, endo, localEq, spectrum, relative, ⟨coords⟩,
    inducing, π₀, places⟩ := src X C barred adjoint roots terms sep products
  have realizes : Q.Realizes := by
    intro x
    obtain ⟨oh, oa, eh, ea⟩ := sep x
    exact ⟨op.symm ▸ oh, op.symm ▸ oa, endo.symm ▸ eh, endo.symm ▸ ea, localEq x⟩
  have cofinal := (L.cofinal L.rows hs ha J e t₀ c₀ U₀ cov he X Q trivialX covers π₀).1 places
  have probes := (L.hecke K hs ha J e t₀ c₀ U₀ cov res he X Q admiss symm bounds inducing π₀).1
    cofinal π
  obtain ⟨finite, ⟨rot⟩⟩ := T.regular reg
  obtain ⟨lhs, ε, exp, ready, _⟩ := applyPlace T.det X Q generic terms realizes spectrum relative
    finite rot coords (fun δ _ => probes.isolates δ) probes.interpolation
  have ids := L.balance J φ M₀ hs ha σ e X U₀ he bal lhs
  have pairs := (L.elliptic J φ M₀ hs ha σ e Ac X comp).2 U₀ he (Q.expansion hs ha ε) ids away ready
  obtain ⟨positive, mok, _⟩ := (L.weights L.row L.barred L.coeff L.ker L.kappa L.plane
    L.components L.signs L.torus L.blocks L.mok L.weyl L.rank σ E J e ξ A T Ac simple X.barred ρ hρ).2.2.2.1 reg
  have noSingle : Fintype.card E.index ≠ 1 := by omega
  have noDouble : E.regime ≠ .symplecticDouble := fun h => by cases reg.symm.trans h
  have noTriple : E.regime ≠ .orthogonalTriple := fun h => by cases reg.symm.trans h
  constructor
  · intro _
    refine ⟨?_, fun _ h => (noSingle h).elim, fun h => (noDouble h).elim, ?_⟩
    · intro _ _
      let q₀ := Fintype.card {i // E.L.signs.mult i = 2}
      obtain ⟨hq, le, _⟩ := (labels E.L.signs _ rfl).1 (reg ▸ E.pattern) q₀ rfl
      obtain ⟨b₀, pos, weight⟩ := positive
      obtain ⟨pair, eq, count, card, _⟩ := (pairs q₀ _ hq le large).1 b₀ pos weight
      exact ⟨pair, eq, count, card⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact (noDouble h).elim
      · exact (noTriple h).elim
  · intro series
    obtain ⟨outer, half⟩ := unitary series
    refine ⟨?_, fun _ h => (noSingle h).elim, fun h => (noDouble h).elim,
      fun h => (noDouble h).elim, fun h => (noTriple h).elim⟩
    intro _ k r _ _ pos le long tag order lab loc read
    obtain ⟨weight, ell⟩ := mok outer k r le tag lab order loc read
    obtain ⟨pair, eq, _⟩ := (pairs k r pos le long).2 (fun b => half b.val b.property) weight loc ell
    exact ⟨pair, eq⟩

end Langlands.Endoscopy.Tempered
