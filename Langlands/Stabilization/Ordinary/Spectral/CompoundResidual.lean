import Langlands.Stabilization.Ordinary.Spectral.CompoundDescent

/-! Stability of the residual from the semi-global transfer on the regular locus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 120000

open Filter Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral.CompoundDescent

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v w k r i a b c d e y n p q t x m l
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{m,l}} {M : S.Levi}
    {σ : Type p} {A : Tests.{u,v}} {R : Set (σ → ℂ)}
    {Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A R}
    (T : CompoundDescent D M Q)

def transfer (j : ↥Q.D.P.S) : L.Tests (T.index Q.g) →ₗ[ℂ] (Q.D.B j).Q :=
  (Q.D.transfer j).comp (Q.tgt.toLinearMap.comp T.input)

def branch (j : ↥Q.D.P.S) (z : σ → ℂ) (f : L.Tests (T.index Q.g)) : ℂ :=
  Q.D.transferred Q.μ (fun h v => (z, Q.height h v)) (Q.tgt (T.input f)) j

theorem branch_zero (j : ↥Q.D.P.S) (z : σ → ℂ) {f : L.Tests (T.index Q.g)}
    (hf : T.transfer j f = 0) : T.branch j z f = 0 := by
  change Q.D.transfer j (Q.tgt (T.input f)) = 0 at hf
  unfold branch PlaceCharacter.transferred PlaceCharacter.stable
  refine sum_eq_zero fun l _ => sum_eq_zero fun s hs => ?_
  have hj := (mem_filter.mp hs).2
  have hz : Q.D.transfer ((Q.D.slice l).parent s) (Q.tgt (T.input f)) = 0 := by
    rw [hj]
    exact hf
  simp [PlaceCharacter.term, hz]

/-- Limits of selected translates on the transferred classes. The
remaining translates are allowed to have only a joint limit. -/
structure Partial where
  known : Finset ↥Q.D.P.S
  stable : ∀ j, (Q.D.B j).Q →ₗ[ℂ] ℂ
  limit : ∀ j ∈ known, ∀ f, Tendsto (fun z => T.branch j z f) (𝓝[R] 0)
    (𝓝 (stable j (T.transfer j f)))

namespace Partial

variable {T} (P : T.Partial)

def proper : L.Tests (T.index Q.g) →ₗ[ℂ] ℂ :=
  ∑ j ∈ P.known, (Q.D.P.G j).weight Q.D.P.M • (P.stable j).comp (T.transfer j)

def residual : L.Tests (T.index Q.g) →ₗ[ℂ] ℂ := T.row Q.g - P.proper

theorem proper_limit (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => ∑ j ∈ P.known, (Q.D.P.G j).weight Q.D.P.M * T.branch j z f)
      (𝓝[R] 0) (𝓝 (P.proper f)) := by
  simp only [proper, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
  exact tendsto_finsetSum _ fun j hj => tendsto_const_nhds.mul (P.limit j hj f)

variable [Fintype σ] (hu : Q.UnitaryCentre)
include hu

theorem residual_limit (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => ∑ j ∈ univ \ P.known, (Q.D.P.G j).weight Q.D.P.M * T.branch j z f)
      (𝓝[R] 0) (𝓝 (P.residual f)) := by
  refine ((T.endoscopic_limit hu f).sub (P.proper_limit f)).congr' ?_
  exact Eventually.of_forall fun z =>
    (sum_sdiff_eq_sub (subset_univ P.known)
      (f := fun j => (Q.D.P.G j).weight Q.D.P.M * T.branch j z f)).symm

theorem principal_limit {j : ↥Q.D.P.S} (hj : univ \ P.known = {j})
    (hw : (Q.D.P.G j).weight Q.D.P.M = 1) (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => T.branch j z f) (𝓝[R] 0) (𝓝 (P.residual f)) := by
  simpa only [hj, sum_singleton, hw, one_mul] using P.residual_limit hu f

variable (hr : (0 : σ → ℂ) ∈ closure R)
include hr

theorem zero_of_transfers {f : L.Tests (T.index Q.g)}
    (hf : ∀ j ∉ P.known, T.transfer j f = 0) : P.residual f = 0 := by
  have : (𝓝[R] (0 : σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  refine tendsto_nhds_unique (P.residual_limit hu f) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun z => Eq.symm ?_)
  refine sum_eq_zero fun j hj => ?_
  rw [T.branch_zero j z (hf j (mem_sdiff.mp hj).2), mul_zero]

theorem zero (hall : P.known = univ) : P.residual = 0 :=
  LinearMap.ext fun _ => P.zero_of_transfers hu hr fun j hj => (hj (hall ▸ mem_univ j)).elim

theorem complete (hall : P.known = univ) : P.proper = T.row Q.g :=
  (sub_eq_zero.mp (P.zero hu hr hall)).symm

theorem kernel (U : Submodule ℂ (L.Tests (T.index Q.g)))
    (hk : ∀ j ∉ P.known, U ≤ LinearMap.ker (T.transfer j)) :
    U ≤ LinearMap.ker P.residual := by
  intro f hf
  exact LinearMap.mem_ker.mpr (P.zero_of_transfers hu hr
    (fun j hj => LinearMap.mem_ker.mp (hk j hj hf)))

theorem principal_kernel {j : ↥Q.D.P.S} (hj : univ \ P.known = {j}) :
    LinearMap.ker (T.transfer j) ≤ LinearMap.ker P.residual := by
  refine P.kernel hu hr _ fun s hs => ?_
  have hm : s ∈ univ \ P.known := mem_sdiff.mpr ⟨mem_univ _,hs⟩
  rw [hj,mem_singleton] at hm
  rw [hm]

end Partial
end Langlands.Stabilization.Ordinary.Spectral.CompoundDescent
