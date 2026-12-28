import Langlands.Stabilization.Ordinary.Spectral.InducingFibre
import Langlands.Stabilization.Ordinary.Spectral.KernelPairs
import Langlands.Stabilization.Ordinary.Spectral.ProductInversion

/-! # Inversion by height integration on pairs of kernels -/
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

universe u v w k r i a b c d e y n p q t x l z

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    {π : L.Rep.{0} M} {ι : Type*} (K : ι → LevelKernel (D.measures M))

open CompoundBranch CompoundBranch.HeightLimit

/-- A local inverse at each place and an inducing height fibre for each
choice of entries in these inverses. -/
structure FibreInversion (D : L.CharacterData.{0,l}) (M : S.Levi) where
  place : ↥(L.atLevi M).V → PlaceInverse.{z}
  branch : (∀ v, (place v).J) → CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M
  fibre : ∀ j, (branch j).InducingFibre
  loc : ∀ j, (branch j).Q.ι ≃ ↥(L.atLevi M).V

namespace FibreInversion

variable (P : FibreInversion D M)

abbrev Choices := ∀ v, (P.place v).J

def coefficient (j : P.Choices) : ℂ := ∏ v, (P.place v).coeff (j v)

def endoscopic : L.Tests S.ambient →ₗ[ℂ] ℂ :=
  ∑ j : P.Choices, P.coefficient j • (P.branch j).transferred

/-- A pure constant term with normalized local height profiles at the limit.
Only the product of the profiles is required to have integral one. -/
def Profile (j : P.Choices) (f : L.Tests M) (r : ↥(L.atLevi M).V → ℂ) : Prop :=
  let C := P.branch j
  let U := P.fibre j
  Dominated C C.bottom (move C.bottom_eq f) U.m ∧
    ∃ (q : ∀ v, (C.Q.D.localAt v (U.m v)).A.Q) (a : C.Q.H → C.Q.ι → ℂ),
      orbital C C.bottom (move C.bottom_eq f) U.m = PiTensorProduct.tprod ℂ q ∧
      (∫ h, ∏ v, a h v ∂C.Q.μ) = 1 ∧
      ∀ v, ∀ᵐ h ∂C.Q.μ, U.form h v (U.m v) (q v) = a h v * r (P.loc j v)

/-- On each projected pair, use the same local tests for the chosen trace
and all transferred rows. No labelling of the other representations is needed. -/
def Matches (π : L.Rep M) : Prop :=
  ∀ i k : ι, ∃ g : ∀ v, (P.place v).source.Test,
    D.ordinary M π ((K i).test (K k).kernel) = ∏ v, (P.place v).trace (P.place v).chosen (g v) ∧
    ∀ j : P.Choices, P.Profile j ((K i).test (K k).kernel) (fun v => (P.place v).row (j v) (g v))

def row (j : P.Choices) : L.Tests M →ₗ[ℂ] ℂ :=
  ∑ ρ ∈ (P.branch j).T.delta.support, (P.branch j).T.delta ρ • D.ordinary M ρ

theorem row_apply (j : P.Choices) (f : L.Tests M) : P.row j f =
    ∑ ρ ∈ (P.branch j).T.delta.support, (P.branch j).T.delta ρ * D.ordinary M ρ f := by
  simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem row_product (j : P.Choices) (f : L.Tests M) (r : ↥(L.atLevi M).V → ℂ)
    (h : P.Profile j f r) : P.row j f = ∏ v, r v := by
  obtain ⟨hd,q,a,hq,ha,hr⟩ := h
  rw [P.row_apply, (P.fibre j).ordinary f hd]
  exact ((P.fibre j).normalized f q hq a (r ∘ P.loc j) ha hr).trans ((P.loc j).prod_comp r)

variable (hm : P.Matches K π)

include hm in
theorem on_pairs (f : L.Tests M) (hf : f ∈ LevelKernel.pairs K) :
    ∑ j : P.Choices, P.coefficient j * P.row j f = D.ordinary M π f := by
  let R : L.Tests M →ₗ[ℂ] ℂ := ∑ j : P.Choices, P.coefficient j • P.row j
  have he (g) : R g = ∑ j : P.Choices, P.coefficient j * P.row j g := by
    simp only [R, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hl : LevelKernel.pairs K ≤ LinearMap.ker (R - D.ordinary M π) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i,k⟩,rfl⟩
    obtain ⟨g,hg,hj⟩ := hm i k
    change (K i).test (K k).kernel ∈ LinearMap.ker (R - D.ordinary M π)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, he]
    refine Eq.trans ?_ hg.symm
    simp only [fun v => ((P.place v).recovers (g v)).symm, Fintype.prod_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [P.row_product j _ _ (hj j), coefficient, ← prod_mul_distrib]
    rfl
  rw [← he, ← sub_eq_zero, ← LinearMap.sub_apply]
  exact LinearMap.mem_ker.mp (hl hf)

variable (H : KernelAlgebra (fun i => (K i).kernel))
    (ht : KernelAlgebra.Translated (fun i => (K i).kernel))

include hm H ht

theorem recover (a : L.Rep M → ℂ) :
    (∑ j : P.Choices, P.coefficient j * ∑ ρ ∈ (P.branch j).T.delta.support,
      (P.branch j).T.delta ρ * a ρ) = a π := by
  let s := insert π (univ.biUnion fun j : P.Choices => (P.branch j).T.delta.support)
  obtain ⟨f,hf,h⟩ := LevelKernel.interpolate_pairs K H ht (D.traceable M) s a
  have he (ρ : L.Rep M) (hρ : ρ ∈ s) : D.ordinary M ρ f = a ρ := h ρ hρ
  refine Eq.trans ?_ ((P.on_pairs K hm f hf).trans (he π (mem_insert_self _ _)))
  refine sum_congr rfl fun j _ => congrArg (P.coefficient j * ·) ?_
  rw [P.row_apply]
  exact sum_congr rfl fun ρ hρ => congrArg ((P.branch j).T.delta ρ * ·)
    (he ρ (mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hρ⟩))).symm

theorem endoscopic_eq (f : L.Tests S.ambient) :
    P.endoscopic f = invariantCharacter D M π f := by
  simp only [endoscopic, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    CompoundBranch.transferred_eq]
  exact P.recover K hm H ht (fun ρ => invariantCharacter D M ρ f)

end FibreInversion
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.Profile
#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.Matches
