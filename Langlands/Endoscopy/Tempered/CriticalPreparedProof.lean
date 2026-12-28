import Langlands.Endoscopy.Tempered.CriticalPreparedStatement
import Langlands.Stabilization.StandardModel.ComponentFormsProof
import Langlands.Stabilization.StandardModel.ParameterImageProof
import Langlands.Stabilization.StandardModel.ComponentSignsProof

/-! # Obtaining the branch comparisons from simultaneous trace data -/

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

private theorem pairSources
  (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (φ : LinearParameters A n)
    (tests : Criteria.{B,V₁} J)
    (e v : J.simple)
    {R : Type V₁} [Group R] {Rv : Type V₁} [Group Rv]
    {ψ : ParameterImage (datumLGroup (J.datum e.val)) R}
    {ψv : ParameterImage (datumLGroup (J.datum v.val)) Rv} {p pv : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) p)
    (Xv : ComponentForms ψv (H.Y v.val).D (J.σ v.val) pv)
    (Q : CriticalPlace.{0,V₁,t,l,z,y} X q)
    (unitary : Prop) {M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ}
    (ready : Ready.{B,V₁,b₂,z₂} J hs ha σ φ M₀ tests)
    (both : CriticalTrace.Pair.{B,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂}
      hs ha J φ tests e v X Xv Q unitary) :
    SingletonSources.{B,0,V₁,t,l,z,y,0,d₁,a₁,b₁,c₁,y₁,n₁,g₁} hs ha σ J φ e v X Xv Q unitary := by
  obtain ⟨spec, labels, Ac, Av, se, sv, ie, iv, rank, conn, ne, ge, gv, other, be, bv,
    U₀, cov, half, rest⟩ := both
  obtain ⟨res, bound⟩ := ready.bounds
  have ieq := (componentForms.{0,V₁,0} parameterImage componentSigns hs ha ψ).2 X
  have iveq := (componentForms.{0,V₁,0} parameterImage componentSigns hs ha ψv).2 Xv
  exact ⟨spec, labels, Ac, Av, se, sv, ie, iv, rank, conn, M₀, ne, ready.balance,
    ready.ordinary e Ac X se ieq ge, ready.ordinary v Av Xv sv iveq gv,
    ready.away _ other, res, U₀, cov, fun hu b hb => ready.weight b (half hu b hb),
    ready.admissible, ready.symmetric, ready.lift e be, ready.lift v bv, bound,
    ready.central, ready.covers, rest⟩

theorem criticalPrepared :
    CriticalPreparedStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂} := by
  intro hs ha σ P E assembled deg Z Idx H D C' V₀ gv tv N a₀ J e R₀ gr ξ A tests M₀ ready branches
  obtain ⟨regular, singleton, exceptional⟩ := branches
  obtain ⟨res, bounds⟩ := ready.bounds
  refine ⟨Z, Idx, H, D, C', V₀, gv, tv, N, a₀, J, e, R₀, gr, ξ, A, ?_, ?_, ?_⟩
  · intro reg large
    obtain ⟨Ac, simple, model, other, U₀, cov, unitary, select⟩ := regular reg large
    refine ⟨Ac, simple, res, U₀, cov, ready.admissible, ready.symmetric, ready.lift e model,
      bounds, ready.central, ready.covers, ?_, ?_⟩
    · intro mok
      exact ⟨(unitary mok).1, fun b hb => ready.weight b ((unitary mok).2 b hb)⟩
    intro T he j hj
    obtain ⟨j', allowed, tested, localData⟩ := select T he j hj
    refine ⟨j', allowed, tested, ?_⟩
    intro D₀ ψ q kernel split ρ α reads proj
    obtain ⟨R, make⟩ := localData kernel split ρ α reads proj
    refine ⟨R, ?_⟩
    intro X C barred adj roots ids sep prod
    obtain ⟨grouped, rest⟩ := make X C barred adj roots ids sep prod
    exact ⟨⟨M₀, ready.balance, ready.ordinary e Ac X simple ids grouped, ready.away _ other⟩, rest⟩
  · intro one
    obtain ⟨pres, select⟩ := singleton one
    refine ⟨pres, ?_⟩
    intro T j hj
    obtain ⟨j', allowed, tested, localData⟩ := select T j hj
    refine ⟨j', allowed, tested, ?_⟩
    intro D₀ ψ q kernel split ρ α reads proj
    obtain ⟨R, make⟩ := localData kernel split ρ α reads proj
    refine ⟨R, ?_⟩
    intro X C barred adj roots ids sep prod
    obtain ⟨plane, companion⟩ := make X C barred adj roots ids sep prod
    constructor
    · intro reg
      obtain ⟨Q, op, endo, atPlace, coords, v, Rv, gv, ψv, pv, Xv, generic, both⟩ := plane reg
      exact ⟨Q, op, endo, atPlace, coords, v, Rv, gv, ψv, pv, Xv, generic,
        pairSources hs ha σ J _ tests e v X Xv Q _ ready both⟩
    · intro single
      obtain ⟨a, Ra, ga, ψa, pa, Xa, qa, Q, J₀, fin, S₀, d₀, i, unique, pat, even,
        blocks, rotations, kernel, realizes, generic, mok, both⟩ := companion single
      exact ⟨a, Ra, ga, ψa, pa, Xa, qa, Q, J₀, fin, S₀, d₀, i, unique, pat, even,
        blocks, rotations, kernel, realizes, generic, mok,
        pairSources hs ha σ J _ tests a e Xa X Q _ ready both⟩
  · intro reg many
    obtain ⟨T, j, Ac, simple, model, other, U₀, cov, mem, unitary, select⟩ := exceptional reg many
    refine ⟨T, j, Ac, res, U₀, cov, ready.admissible, ready.symmetric,
      ready.lift e model, bounds, mem, unitary, ?_⟩
    intro he π ρ α reads proj
    obtain ⟨R, make⟩ := select he π ρ α reads proj
    refine ⟨R, ?_⟩
    intro X C barred adj roots ids sep prod
    obtain ⟨grouped, rank, rest⟩ := make X C barred adj roots ids sep prod
    exact ⟨M₀, ready.balance, ready.ordinary e Ac X simple ids grouped,
      rank, ready.away _ other, rest⟩

end Langlands.Endoscopy.Tempered
