import Langlands.Stabilization.Ordinary.Spectral.CompoundInversion
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalProof
import Langlands.Stabilization.Local.WeightedCharacters.PlaceVanishingProof

/-! # Nonrelevant local factors inside semi-global constant terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 300000
open Filter Finset MeasureTheory Langlands.TraceFormula.Ordinary
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedCharacters
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical Topology TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe u v w k r i a b c d e y n p q t x l m o s

open private Langlands.Stabilization.Local.WeightedCharacters.LocalCharacter.cancel from
  Langlands.Stabilization.Local.WeightedCharacters.PlaceVanishingProof

namespace CompoundBranch

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    (C : CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M)

/-- In one tuple of local Levi subgroups the offending place can depend on
the pure tensor, the regular parameter and the point on the height fibre. -/
def nonrelevantSpan (z : C.σ → ℂ) (h : C.Q.H) (l : ∀ v, C.Q.Λ v) :
    Submodule ℂ (⨂[ℂ] v, (C.Q.D.localAt v (l v)).A.Q) :=
  Submodule.span ℂ {p | ∃ f : ∀ v, (C.Q.D.localAt v (l v)).A.Q,
    p = PiTensorProduct.tprod ℂ f ∧ ∃ v,
      (C.Q.D.localAt v (l v)).NonrelevantInduction.{u,v,w,r,i,max p b,e,y,n}
        (f v) (z, C.Q.height h v)}

theorem span_le_kernel {z : C.σ → ℂ} (he : C.Q.LocalEquality z)
    (h : C.Q.H) (l : ∀ v, C.Q.Λ v) :
    C.nonrelevantSpan z h l ≤
      LinearMap.ker (evaluate (fun v => C.Q.I z v (C.Q.height h v) (l v))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl, v, hv⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, evaluate_pure]
  refine prod_eq_zero (mem_univ v) ?_
  rw [← he v]
  exact Langlands.Stabilization.Local.WeightedCharacters.LocalCharacter.cancel _ _ _ hv

/-- Only tuples with nonzero splitting determinant enter the condition. -/
def LocallyNull (g : C.Q.Γ) (f : L.Tests (C.T.index g)) : Prop :=
  ∀ᶠ z in 𝓝[C.regular] 0, ∀ l, C.Q.P.d g l ≠ 0 → ∀ᵐ h ∂C.Q.μ,
    C.Q.T.orbital g l ((C.Q.B g).classOf (C.T.test g f)) ∈ C.nonrelevantSpan z h l

theorem regular_zero (g : C.Q.Γ) (f : L.Tests (C.T.index g)) (hf : C.LocallyNull g f) :
    ∀ᶠ z in 𝓝[C.regular] 0, C.Q.I₀ z g ((C.Q.B g).classOf (C.T.test g f)) = 0 := by
  filter_upwards [self_mem_nhdsWithin, C.compare, hf] with z hz he hn
  have hs := ((semiGlobal C.Q.P C.Q.T C.Q.C C.Q.L C.Q.split).2.2 C.Q.μ
    (fun h v => C.Q.J z v (C.Q.height h v)) (fun h v => C.Q.I z v (C.Q.height h v))
    (C.Q.J₀ z) (C.Q.I₀ z) (fun h v => C.Q.recLocal z hz v (C.Q.height h v))
    (C.Q.recGlobal z hz) (C.Q.integrable z hz) (C.Q.formula z hz)
    g ((C.Q.B g).classOf (C.T.test g f))).1
  rw [hs]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : C.Q.P.d g l = 0
  · simp [hl]
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [hn l hl] with h hh
  exact LinearMap.mem_ker.mp (C.span_le_kernel he h l hh)

theorem row_zero (g : C.Q.Γ) (f : L.Tests (C.T.index g)) (hf : C.LocallyNull g f) :
    C.T.row g f = 0 := by
  have : (𝓝[C.regular] (0 : C.σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp C.near
  exact tendsto_nhds_unique (C.T.invariant_limit g f)
    (tendsto_const_nhds.congr' ((C.regular_zero g f hf).mono fun _ he => he.symm))

theorem transferred_zero_of_span (f : L.Tests S.ambient)
    (hf : C.LocallyNull C.Q.g (move C.T.ambient f)) : C.transferred f = 0 := by
  rw [transferred, LinearMap.comp_apply, C.full.full_eq C.near C.compare C.full_known]
  exact C.row_zero _ _ hf

/-- At the inducing Levi the same vanishing, on all tests, annihilates the
transfer coefficients individually by ordinary trace interpolation. -/
theorem delta_zero_of_span {ι : Type*} (K : ι → LevelKernel (D.measures M))
    (H : KernelAlgebra (fun i => (K i).kernel))
    (h : ∀ f : L.Tests M, C.LocallyNull C.bottom (move C.bottom_eq f)) :
    C.T.delta = 0 := by
  have : (𝓝[C.regular] (0 : C.σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp C.near
  ext π
  by_cases hπ : π ∈ C.T.delta.support
  · obtain ⟨f,hf⟩ := interpolateLevi D M K H C.T.delta.support (fun ρ => if ρ = π then 1 else 0)
    have he : ∀ᶠ z in 𝓝[C.regular] 0, C.inducing f z = 0 := C.regular_zero _ _ (h f)
    have hz := tendsto_nhds_unique (C.inducing_limit f)
      (tendsto_const_nhds.congr' (he.mono fun _ hh => hh.symm))
    rw [sum_eq_single_of_mem π hπ, hf π hπ, ite_eq_left rfl, mul_one] at hz
    · exact hz
    · intro ρ hρ hn
      rw [hf ρ hρ, ite_eq_right hn, mul_zero]
  · exact Finsupp.notMem_support_iff.mp hπ

end CompoundBranch
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.LocallyNull
