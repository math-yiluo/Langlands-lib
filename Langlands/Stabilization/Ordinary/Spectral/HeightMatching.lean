import Langlands.Stabilization.Ordinary.Spectral.InducingFibre

/-! # Finite tensor expansions on a common height space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 120000

open Filter Finset MeasureTheory Langlands.TraceFormula.Ordinary
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedCharacters
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical Topology TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.InducingFibre
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

open HeightLimit

universe u v w k r i a b c d e y n p q t x l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    {C : CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M}
    (U : C.InducingFibre) (f : L.Tests M)

/-- The limiting integrand before integration over the height fibre. -/
def density (h : C.Q.H) : ℂ :=
  evaluate (fun v => U.form h v (U.m v)) (orbital C C.bottom (move C.bottom_eq f) U.m)

theorem integrable (hd : Dominated C C.bottom (move C.bottom_eq f) U.m) :
    Integrable (U.density f) C.Q.μ := by
  have : (𝓝[C.regular] (0 : C.σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp C.near
  obtain ⟨b,hb,he⟩ := hd
  obtain ⟨z,hz,hz'⟩ :=
    exists_seq_forall_of_frequently ((eventually_mem_set.mpr self_mem_nhdsWithin).and he).frequently
  let g := integrand C C.bottom (move C.bottom_eq f) U.m
  have hm (n : ℕ) : AEStronglyMeasurable (g (z n)) C.Q.μ := by
    have hn : C.Q.P.d C.bottom U.m ≠ 0 := by rw [U.coefficient]; exact one_ne_zero
    exact ((C.Q.integrable (z n) (hz' n).1 C.bottom U.m hn).2
      ((C.Q.B C.bottom).classOf (C.T.test C.bottom (move C.bottom_eq f)))).aestronglyMeasurable
  have hl : ∀ᵐ h ∂C.Q.μ, Tendsto (fun n => g (z n) h) atTop (𝓝 (U.density f h)) := by
    filter_upwards [U.tensor_limit U.m U.weak (orbital C C.bottom (move C.bottom_eq f) U.m)]
      with h hh using hh.comp hz
  apply hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
  filter_upwards [hl, ae_all_iff.mpr fun n => (hz' n).2] with h hh hle
  exact le_of_tendsto hh.norm (Eventually.of_forall hle)

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) {N : ℕ}
    (weight : X → Fin N → ℂ) (r : X → Fin N → C.Q.ι → ℂ)

/-- Transfer of each tensor factor at the limiting heights. The scalar
normalizations can vary with the place and the tensor summand. -/
def Expansion : Prop :=
  Dominated C C.bottom (move C.bottom_eq f) U.m ∧
  ∃ (e : X ≃ᵐ C.Q.H) (q : Fin N → ∀ v, (C.Q.D.localAt v (U.m v)).A.Q)
      (a : X → Fin N → C.Q.ι → ℂ),
    MeasurePreserving e ν C.Q.μ ∧
    orbital C C.bottom (move C.bottom_eq f) U.m = ∑ j, PiTensorProduct.tprod ℂ (q j) ∧
    (∀ j, ∀ᵐ x ∂ν, ∏ v, a x j v = weight x j) ∧
    ∀ j v, ∀ᵐ x ∂ν, U.form (e x) v (U.m v) (q j v) = a x j v * r x j v

theorem sum_integral (h : U.Expansion f ν weight r) :
    Integrable (fun x => ∑ j, weight x j * ∏ v, r x j v) ν ∧
    ∑ ρ ∈ C.T.delta.support, C.T.delta ρ * D.ordinary M ρ f =
      ∫ x, ∑ j, weight x j * ∏ v, r x j v ∂ν := by
  obtain ⟨hd,e,q,a,he,hq,ha,hr⟩ := h
  have heq : U.density f ∘ e =ᵐ[ν] fun x => ∑ j, weight x j * ∏ v, r x j v := by
    filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr fun j => ae_all_iff.mpr (hr j)]
      with x hx hx'
    simp only [Function.comp_apply, density, hq, map_sum, evaluate_pure]
    refine sum_congr rfl fun j _ => ?_
    simp only [hx' j, prod_mul_distrib, hx j]
  refine ⟨(he.integrable_comp_of_integrable (U.integrable f hd)).congr heq, ?_⟩
  rw [U.ordinary f hd]
  exact (he.integral_comp' (U.density f)).symm.trans (integral_congr_ae heq)

end Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.InducingFibre

#check Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.InducingFibre.Expansion
