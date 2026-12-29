import Langlands.Endoscopy.Tempered.CriticalChosenStatement

/-! # Proof of the reduction to the selected regroupings -/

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
universe uχ

theorem criticalChosen :
    CriticalChosenStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂,uχ} := by
  intro hs ha σ P E assembled deg Z Idx H D C' V₀ gv tv N a₀ J e R₀ gr ξ A tests Ω χ
    rest multi pair exc branches
  obtain ⟨regular, singleton, exceptional⟩ := branches
  refine ⟨?_, ?_, ?_⟩
  · intro reg large
    obtain ⟨Ac, simple, model, _, U₀, cov, unitary, select⟩ := regular reg large
    refine ⟨Ac, simple, model, multi reg large, U₀, cov, unitary, ?_⟩
    intro T he j hj
    obtain ⟨j', allowed, tested, localData⟩ := select T he j hj
    refine ⟨j', allowed, tested, ?_⟩
    intro D₀ ψ q kernel split ρ α reads proj
    obtain ⟨R, make⟩ := localData kernel split ρ α reads proj
    refine ⟨R, ?_⟩
    intro X C barred adj roots ids sep prod
    obtain ⟨grouped, data⟩ := make X C barred adj roots ids sep prod
    exact ⟨grouped.1, data⟩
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
      obtain ⟨spec, labels, Ac, Av, se, sv, ie, iv, rank, conn, ne, ge, gcomp, _, data⟩ := both
      have hne : v ≠ e := fun he => ne (congrArg Subtype.val he.symm)
      exact ⟨Q, op, endo, atPlace, coords, v, Rv, gv, ψv, pv, Xv, generic,
        spec, labels, Ac, Av, se, sv, ie, iv, rank, conn, ne, ge.1, gcomp.1,
        pair v hne gcomp.2, data⟩
    · intro single
      obtain ⟨a, Ra, ga, ψa, pa, Xa, qa, Q, J₀, fin, S₀, d₀, i, unique, pat, even,
        blocks, rotations, kernel, realizes, generic, mok, both⟩ := companion single
      obtain ⟨spec, labels, Ac, Av, se, sv, ie, iv, rank, conn, ne, gplane, ge, _, data⟩ := both
      have hne : a ≠ e := fun he => ne (congrArg Subtype.val he)
      refine ⟨a, Ra, ga, ψa, pa, Xa, qa, Q, J₀, fin, S₀, d₀, i, unique, pat, even,
        blocks, rotations, kernel, realizes, generic, mok, spec, labels, Ac, Av, se, sv,
        ie, iv, rank, conn, ne, gplane.1, ge.1, ?_, data⟩
      intro j hj
      apply pair a hne gplane.2 j
      rwa [Finset.pair_comm]
  · intro reg many
    obtain ⟨T, j, Ac, simple, model, _, U₀, cov, mem, unitary, select⟩ := exceptional reg many
    refine ⟨T, j, Ac, simple, model, exc reg many, U₀, cov, mem, unitary, ?_⟩
    intro he π ρ α reads proj
    obtain ⟨R, make⟩ := select he π ρ α reads proj
    refine ⟨R, ?_⟩
    intro X C barred adj roots ids sep prod
    obtain ⟨grouped, data⟩ := make X C barred adj roots ids sep prod
    exact ⟨grouped.1, data⟩

end Langlands.Endoscopy.Tempered
