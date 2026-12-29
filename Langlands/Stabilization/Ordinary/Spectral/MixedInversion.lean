import Langlands.Stabilization.Ordinary.Spectral.FibreInversion
import Langlands.Stabilization.Ordinary.Spectral.HeightMatching
import Langlands.Stabilization.Ordinary.Spectral.MixedKernels

/-! # Inversion from height expansions on mixed pairs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 160000

open Finset MeasureTheory Langlands.TraceFormula.Ordinary Langlands.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.FibreInversion
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    (P : FibreInversion D M) {π : L.Rep.{0} M}

abbrev LocalTests := ∀ v, (P.place v).source.Test

def localRow (j : P.Choices) (g : P.LocalTests) (v : ↥(L.atLevi M).V) : ℂ :=
  (P.place v).row (j v) (g v)

def localTrace (g : P.LocalTests) : ℂ :=
  ∏ v, (P.place v).trace (P.place v).chosen (g v)

theorem local_inverse (g : P.LocalTests) :
    ∑ j : P.Choices, P.coefficient j * ∏ v, P.localRow j g v = P.localTrace g := by
  simp only [localTrace, fun v => ((P.place v).recovers (g v)).symm, Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coefficient, ← prod_mul_distrib]
  rfl

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- The same local tests are used in the ordinary trace and in the local
evaluations of every branch. They may vary with both height and summand. -/
def Integrated (π : L.Rep.{0} M) (f : L.Tests M) : Prop :=
  ∃ (N : ℕ) (w : X → Fin N → ℂ) (g : X → Fin N → P.LocalTests),
    D.ordinary M π f = (∫ x, ∑ t, w x t * P.localTrace (g x t) ∂ν) ∧
    ∀ j : P.Choices, (P.fibre j).Expansion f ν w
      (fun x t => P.localRow j (g x t) ∘ P.loc j)

theorem on_integrated (f : L.Tests M) (h : P.Integrated ν π f) :
    ∑ j : P.Choices, P.coefficient j * P.row j f = D.ordinary M π f := by
  obtain ⟨N,w,g,ht,he⟩ := h
  let b (j : P.Choices) (x : X) := ∑ t, w x t * ∏ v, P.localRow j (g x t) v
  have hb (j : P.Choices) : Integrable (b j) ν ∧ P.row j f = ∫ x, b j x ∂ν := by
    rw [P.row_apply]
    have h' := (P.fibre j).sum_integral f ν w _ (he j)
    simpa only [b, Function.comp_apply,
      fun x t => (P.loc j).prod_comp (P.localRow j (g x t))] using h'
  rw [ht]
  calc
    _ = ∫ x, ∑ j : P.Choices, P.coefficient j * b j x ∂ν := by
      rw [integral_finsetSum univ fun j _ => (hb j).1.const_mul (P.coefficient j)]
      exact sum_congr rfl fun j _ => by rw [integral_const_mul, (hb j).2]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [b, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← P.local_inverse, mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _

open scoped CategoryTheory.MonObj

variable {Q : ∀ v : (L.atLevi M).V, KernelRank.Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : KernelRank.Factors.Realization (D.measures M) Q)
    (h : ∀ i k : KernelRank.Factors.Index Q,
      P.Integrated ν π ((R.level i).test (LevelKernel.middle R.level k)))

include h

/-- The matching hypothesis is confined to the generators. -/
theorem on_mixed (f : L.Tests M) (hf : f ∈ LevelKernel.adjointPairs R.level) :
    ∑ j : P.Choices, P.coefficient j * P.row j f = D.ordinary M π f := by
  let T : L.Tests M →ₗ[ℂ] ℂ := ∑ j : P.Choices, P.coefficient j • P.row j
  have ht (b) : T b = ∑ j : P.Choices, P.coefficient j * P.row j b := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs : LevelKernel.adjointPairs R.level ≤ LinearMap.ker (T - D.ordinary M π) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, sub_eq_zero, ht]
    exact P.on_integrated ν _ (h i k)
  rw [← ht, ← sub_eq_zero, ← LinearMap.sub_apply]
  exact LinearMap.mem_ker.mp (hs hf)

theorem mixed_recover (a : L.Rep M → ℂ) :
    (∑ j : P.Choices, P.coefficient j * ∑ ρ ∈ (P.branch j).T.delta.support,
      (P.branch j).T.delta ρ * a ρ) = a π := by
  let s := insert π (univ.biUnion fun j : P.Choices => (P.branch j).T.delta.support)
  obtain ⟨f,hf,he⟩ := R.interpolate (D.traceable M) s a
  have eq (ρ : L.Rep M) (hρ : ρ ∈ s) : D.ordinary M ρ f = a ρ := he ρ hρ
  refine Eq.trans ?_ ((P.on_mixed ν R h f hf).trans (eq π (mem_insert_self _ _)))
  refine sum_congr rfl fun j _ => congrArg (P.coefficient j * ·) ?_
  rw [P.row_apply]
  exact sum_congr rfl fun ρ hρ => congrArg ((P.branch j).T.delta ρ * ·)
    (eq ρ (mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hρ⟩))).symm

theorem mixed_endoscopic_eq (f : L.Tests S.ambient) :
    P.endoscopic f = invariantCharacter D M π f := by
  simp only [endoscopic, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    CompoundBranch.transferred_eq]
  exact P.mixed_recover ν R h (fun ρ => invariantCharacter D M ρ f)

end Langlands.Stabilization.Ordinary.Spectral.FibreInversion

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.Integrated
#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.mixed_endoscopic_eq
