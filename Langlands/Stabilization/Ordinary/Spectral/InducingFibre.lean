import Langlands.Stabilization.Ordinary.Spectral.HeightLimits

/-! # Recovering a compound row on the inducing height fibre -/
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

universe u v w k r i a b c d e y n p q t x l

namespace CompoundBranch

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    (C : CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M)

/-- The tuple of the local inducing Levis in the relative split components.
The global split component is measured from the diagonal. -/
structure InducingFibre extends C.HeightLimit where
  m : ∀ v, C.Q.Λ v
  lift : C.Q.P.lift m = C.bottom
  zero : C.Q.P.V m = ⊥
  unique : ∀ j, C.Q.P.V j = ⊥ → j = m
  weak : toHeightLimit.WeakAt m

namespace InducingFibre

open HeightLimit Langlands.GMFamily

variable {C} (U : C.InducingFibre)

include U in
theorem diagonal : C.Q.P.G C.bottom = C.Q.P.U := by
  have h := C.Q.P.span U.m
  rwa [U.lift, U.zero, sup_bot_eq] at h

theorem coefficient : C.Q.P.d C.bottom U.m = 1 := by
  have hn : C.Q.P.d C.bottom U.m ≠ 0 := by
    rw [PlaceSpaces.d, ite_eq_left U.lift, U.zero, U.diagonal,
      measureFactor_ne_zero_iff le_rfl bot_le]
    simp
  have ha : C.Q.P.above U.m C.bottom U.m = C.Q.P.d C.bottom U.m := by
    simp [PlaceSpaces.above, PlaceSpaces.d, U.lift, U.zero, U.diagonal,
      Submodule.bot_orthogonal_eq_top]
  have hp := C.Q.P.product C.bottom U.m U.m
  rw [U.lift, ha, ite_eq_left le_rfl] at hp
  exact mul_left_cancel₀ hn (hp.trans (mul_one _).symm)

theorem support (j : ∀ v, C.Q.Λ v) (hj : C.Q.P.d C.bottom j ≠ 0) : j = U.m := by
  rw [PlaceSpaces.d] at hj
  split at hj
  · rename_i he
    have hs := C.Q.P.span j
    rw [he, U.diagonal] at hs
    have hle : C.Q.P.V j ≤ C.Q.P.U := sup_eq_left.mp hs.symm
    rw [U.diagonal, measureFactor_ne_zero_iff le_rfl hle] at hj
    exact U.unique j (hj.1.symm.eq_bot_of_le hle)
  · contradiction

def integral (f : L.Tests M) : ℂ := U.value C.bottom (move C.bottom_eq f) U.m

theorem ordinary (f : L.Tests M) (hd : Dominated C C.bottom (move C.bottom_eq f) U.m) :
    ∑ ρ ∈ C.T.delta.support, C.T.delta ρ * D.ordinary M ρ f = U.integral f := by
  have : (𝓝[C.regular] (0 : C.σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp C.near
  have he := tendsto_nhds_unique (C.inducing_limit f)
    (C.T.invariant_limit C.bottom (move C.bottom_eq f))
  have hl : ∀ j, C.Q.P.d C.bottom j ≠ 0 → U.WeakAt j ∧
      Dominated C C.bottom (move C.bottom_eq f) j := by
    intro j hj
    rw [U.support j hj]
    exact ⟨U.weak,hd⟩
  rw [he, U.row_integral _ _ hl, sum_eq_single_of_mem U.m (mem_univ _), U.coefficient,
    Complex.ofReal_one, one_mul]
  · rfl
  · intro j _ hj
    rw [show C.Q.P.d C.bottom j = 0 from Classical.byContradiction (fun h => hj (U.support j h)),
      Complex.ofReal_zero, zero_mul]

theorem integral_pure (f : L.Tests M) (q : ∀ v, (C.Q.D.localAt v (U.m v)).A.Q)
    (hq : orbital C C.bottom (move C.bottom_eq f) U.m = PiTensorProduct.tprod ℂ q) :
    U.integral f = ∫ h, ∏ v, U.form h v (U.m v) (q v) ∂C.Q.μ := by
  simp only [integral, value, hq, evaluate_pure]

theorem normalized (f : L.Tests M) (q : ∀ v, (C.Q.D.localAt v (U.m v)).A.Q)
    (hq : orbital C C.bottom (move C.bottom_eq f) U.m = PiTensorProduct.tprod ℂ q)
    (a : C.Q.H → C.Q.ι → ℂ) (r : C.Q.ι → ℂ)
    (ha : (∫ h, ∏ v, a h v ∂C.Q.μ) = 1)
    (hr : ∀ v, ∀ᵐ h ∂C.Q.μ, U.form h v (U.m v) (q v) = a h v * r v) :
    U.integral f = ∏ v, r v := by
  rw [U.integral_pure f q hq]
  calc
    _ = ∫ h, (∏ v, a h v) * ∏ v, r v ∂C.Q.μ := by
      refine integral_congr_ae ?_
      filter_upwards [eventually_all.mpr hr] with h hh
      rw [← prod_mul_distrib]
      exact prod_congr rfl (fun v _ => hh v)
    _ = _ := by rw [integral_mul_const, ha, one_mul]

variable {ι : Type*} (K : ι → LevelKernel (D.measures M))
    (H : KernelAlgebra (fun i => (K i).kernel))
    (hd : ∀ f : L.Tests M, Dominated C C.bottom (move C.bottom_eq f) U.m)

include H hd in
theorem isolate (π : L.Rep M) :
    ∃ f : L.Tests M, (∀ ρ ∈ C.T.delta.support, D.ordinary M ρ f = if ρ = π then 1 else 0) ∧
      C.T.delta π = U.integral f := by
  obtain ⟨f,hf⟩ := interpolateLevi D M K H C.T.delta.support (fun ρ => if ρ = π then 1 else 0)
  refine ⟨f,hf,?_⟩
  rw [← U.ordinary f (hd f), sum_eq_single π]
  · by_cases hp : π ∈ C.T.delta.support
    · rw [hf π hp, ite_eq_left rfl, mul_one]
    · rw [Finsupp.notMem_support_iff.mp hp, zero_mul]
  · intro ρ hρ hne
    rw [hf ρ hρ, ite_eq_right hne, mul_zero]
  · intro hp
    rw [Finsupp.notMem_support_iff.mp hp, zero_mul]

include H hd in
theorem expansion : ∃ test : L.Rep M → L.Tests M,
    (∀ π, C.T.delta π = U.integral (test π)) ∧
    ∀ f, C.transferred f = ∑ π ∈ C.T.delta.support,
      U.integral (test π) * invariantCharacter D M π f := by
  choose test ht using U.isolate K H hd
  refine ⟨test,fun π => (ht π).2,fun f => ?_⟩
  rw [C.transferred_eq]
  exact sum_congr rfl fun π _ => congrArg (· * invariantCharacter D M π f) (ht π).2

end InducingFibre
end CompoundBranch
end Langlands.Stabilization.Ordinary.Spectral
