import Langlands.Stabilization.Ordinary.Spectral.CompoundInversion
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalProof

/-! # Weak limits under semi-global height integration -/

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

/-- Candidate limits of the local invariant forms, evaluated on the same
orbital classes as the regular family. No simultaneous conull set of heights
for all local classes is required. -/
structure HeightLimit where
  form : C.Q.H → ∀ v m, (C.Q.D.localAt v m).A.Q →ₗ[ℂ] ℂ

namespace HeightLimit

variable {C} (U : C.HeightLimit)

def WeakAt (m : ∀ v, C.Q.Λ v) : Prop :=
  ∀ v q, ∀ᵐ h ∂C.Q.μ, Tendsto
    (fun z => (C.Q.D.localAt v (m v)).endoscopic q (z, C.Q.height h v))
    (𝓝[C.regular] 0) (𝓝 (U.form h v (m v) q))

def orbital (C : CompoundBranch D M) (g : C.Q.Γ) (f : L.Tests (C.T.index g))
    (m : ∀ v, C.Q.Λ v) :=
  C.Q.T.orbital g m ((C.Q.B g).classOf (C.T.test g f))

def integrand (C : CompoundBranch D M) (g : C.Q.Γ) (f : L.Tests (C.T.index g))
    (m : ∀ v, C.Q.Λ v) (z : C.σ → ℂ) (h : C.Q.H) : ℂ :=
  evaluate (fun v => C.Q.I z v (C.Q.height h v) (m v)) (orbital C g f m)

def Dominated (C : CompoundBranch D M) (g : C.Q.Γ) (f : L.Tests (C.T.index g))
    (m : ∀ v, C.Q.Λ v) : Prop :=
  ∃ b : C.Q.H → ℝ, Integrable b C.Q.μ ∧
    ∀ᶠ z in 𝓝[C.regular] 0, ∀ᵐ h ∂C.Q.μ, ‖integrand C g f m z h‖ ≤ b h

def value (g : C.Q.Γ) (f : L.Tests (C.T.index g)) (m : ∀ v, C.Q.Λ v) : ℂ :=
  ∫ h, evaluate (fun v => U.form h v (m v)) (orbital C g f m) ∂C.Q.μ

theorem tensor_limit (m : ∀ v, C.Q.Λ v) (hw : U.WeakAt m)
    (q : ⨂[ℂ] v, (C.Q.D.localAt v (m v)).A.Q) :
    ∀ᵐ h ∂C.Q.μ, Tendsto (fun z => evaluate (fun v => C.Q.I z v (C.Q.height h v) (m v)) q)
      (𝓝[C.regular] 0) (𝓝 (evaluate (fun v => U.form h v (m v)) q)) := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    filter_upwards [eventually_all.mpr (fun v : C.Q.ι => hw v (f v))] with h hh
    simp only [map_smul, smul_eq_mul, evaluate_pure]
    refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun v _ => (hh v).congr' ?_)
    filter_upwards [C.compare] with z hz
    exact hz v (m v) _ (f v)
  | add q r hq hr =>
    filter_upwards [hq, hr] with h hq' hr'
    simp only [map_add]
    exact hq'.add hr'

theorem integral_limit (g : C.Q.Γ) (f : L.Tests (C.T.index g)) (m : ∀ v, C.Q.Λ v)
    (hm : C.Q.P.d g m ≠ 0) (hw : U.WeakAt m) (hd : Dominated C g f m) :
    Tendsto (fun z => ∫ h, integrand C g f m z h ∂C.Q.μ) (𝓝[C.regular] 0)
      (𝓝 (U.value g f m)) := by
  obtain ⟨b,hi,hb⟩ := hd
  refine tendsto_integral_filter_of_dominated_convergence (F := integrand C g f m)
    b ?_ hb hi (U.tensor_limit m hw (orbital C g f m))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ((C.Q.integrable z hz g m hm).2 ((C.Q.B g).classOf (C.T.test g f))).aestronglyMeasurable

theorem row_integral (g : C.Q.Γ) (f : L.Tests (C.T.index g))
    (h : ∀ m, C.Q.P.d g m ≠ 0 → U.WeakAt m ∧ Dominated C g f m) :
    C.T.row g f = ∑ m, (C.Q.P.d g m : ℂ) * U.value g f m := by
  have : (𝓝[C.regular] (0 : C.σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp C.near
  refine tendsto_nhds_unique (C.T.invariant_limit g f) ?_
  have ht : Tendsto (fun z => ∑ m, (C.Q.P.d g m : ℂ) * ∫ h, integrand C g f m z h ∂C.Q.μ)
      (𝓝[C.regular] 0) (𝓝 (∑ m, (C.Q.P.d g m : ℂ) * U.value g f m)) := by
    refine tendsto_finsetSum _ fun m _ => ?_
    by_cases hm : C.Q.P.d g m = 0
    · simp only [hm, Complex.ofReal_zero, zero_mul]
      exact tendsto_const_nhds
    exact tendsto_const_nhds.mul (U.integral_limit g f m hm (h m hm).1 (h m hm).2)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ((semiGlobal C.Q.P C.Q.T C.Q.C C.Q.L C.Q.split).2.2 C.Q.μ
    (fun h v => C.Q.J z v (C.Q.height h v)) (fun h v => C.Q.I z v (C.Q.height h v))
    (C.Q.J₀ z) (C.Q.I₀ z) (fun h v => C.Q.recLocal z hz v (C.Q.height h v))
    (C.Q.recGlobal z hz) (C.Q.integrable z hz) (C.Q.formula z hz)
    g ((C.Q.B g).classOf (C.T.test g f))).1.symm

end HeightLimit
end CompoundBranch
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.HeightLimit.WeakAt
#check Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.HeightLimit.Dominated
