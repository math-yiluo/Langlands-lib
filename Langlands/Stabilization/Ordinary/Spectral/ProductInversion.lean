import Langlands.Stabilization.Ordinary.Spectral.CompoundInversion
import Langlands.Stabilization.Ordinary.Spectral.PadicInversion

/-! # Inverting translated sums by products of local detecting tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 300000

open Filter Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical Topology CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v w k r i a b c d e y n p q t x l z

/-- One local block, with a finite inverse for a distinguished column.
Each stable evaluation uses a transfer on orbital classes. -/
structure PlaceInverse where
  source : Tests.{0,0}
  size : ℕ
  trace : Fin size → source.Test →ₗ[ℂ] ℂ
  isolate : ∀ a, ∃ f, ∀ b, trace b f = if b = a then 1 else 0
  chosen : Fin size
  J : Type z
  [finite : Fintype J]
  target : J → Tests.{0,0}
  matching : ∀ j, Matching source (target j)
  transfer : ∀ j, source.Q →ₗ[ℂ] (target j).Q
  on_tests : ∀ j, (matching j).IsTransfer (transfer j)
  stable : ∀ j, (target j).Q →ₗ[ℂ] ℂ
  coeff : J → ℂ
  recovers : ∀ f, (∑ j, coeff j * stable j (transfer j (source.classOf f))) = trace chosen f

attribute [instance] PlaceInverse.finite

namespace PlaceInverse

def row (P : PlaceInverse) (j : P.J) (f : P.source.Test) : ℂ :=
  P.stable j (P.transfer j (P.source.classOf f))

section Padic
open Langlands.GroupScheme Langlands.Stabilization.Local.Weighted Langlands.HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

/-- The ordinary character is the distribution of an admissible irreducible
representation. Only the support of its local inverse enters the product. -/
def ofPadic {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {M : SourceSpace K} {m : ℕ}
    {P : PadicCharacters.{p} M m} {J : Type z} (A : P.Rows J) {a : Fin m} {c : J →₀ ℂ}
    (h : A.Inverts a c) : PlaceInverse.{z} where
  source := M.tests
  size := m
  trace := P.trace
  isolate a := P.interpolate (fun b => if b = a then 1 else 0)
  chosen := a
  J := ↥c.support
  target j := (A.datum j.val).Y.tests
  matching j := (A.datum j.val).pair.rows
  transfer j := (A.datum j.val).transfer
  on_tests j := (A.datum j.val).matchesTests
  stable j := A.stable j.val
  coeff j := c j.val
  recovers f := (sum_attach c.support (fun j => c j * A.row j f)).trans (h f)

end Padic
end PlaceInverse

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} {π : L.Rep.{0} M}

/-- Ordinary traces on a finite set of classes factor on pure inducing tests.
The translated inducing tests split on the regular set, with local limits
given by the stable evaluations. No product formula on the ambient weighted
characters is assumed. -/
structure ProductInversion (D : L.CharacterData.{0,l}) (M : S.Levi) (π : L.Rep.{0} M) where
  place : ↥(L.atLevi M).V → PlaceInverse.{z}
  pure : (∀ v, (place v).source.Test) → L.Tests M
  reps : Finset (L.Rep.{0} M)
  mem : π ∈ reps
  labels : ↥reps ↪ ∀ v, Fin (place v).size
  at_chosen : labels ⟨π,mem⟩ = fun v => (place v).chosen
  factor : ∀ ρ : ↥reps, ∀ f, D.ordinary M ρ.val (pure f) =
    ∏ v, (place v).trace (labels ρ v) (f v)
  branch : (∀ v, (place v).J) → CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M
  covers : ∀ j, (branch j).T.delta.support ⊆ reps
  split : ∀ j f, ∃ h : ↥(L.atLevi M).V → ((branch j).σ → ℂ) → ℂ,
    (branch j).inducing (pure f) =ᶠ[𝓝[(branch j).regular] 0] (fun z => ∏ v, h v z) ∧
    ∀ v, Tendsto (h v) (𝓝[(branch j).regular] 0) (𝓝 ((place v).row (j v) (f v)))

namespace ProductInversion

variable (T : ProductInversion D M π)

abbrev Choices := ∀ v, (T.place v).J

def coefficient (j : T.Choices) : ℂ := ∏ v, (T.place v).coeff (j v)

def endoscopic : L.Tests S.ambient →ₗ[ℂ] ℂ :=
  ∑ j : T.Choices, T.coefficient j • (T.branch j).transferred

theorem over_reps (j : T.Choices) (a : L.Rep M → ℂ) :
    (∑ ρ ∈ (T.branch j).T.delta.support, (T.branch j).T.delta ρ * a ρ) =
      ∑ ρ : ↥T.reps, (T.branch j).T.delta ρ.val * a ρ.val := by
  refine Eq.trans ?_ (sum_attach T.reps (fun ρ => (T.branch j).T.delta ρ * a ρ)).symm
  refine sum_subset (T.covers j) fun ρ _ hρ => ?_
  rw [Finsupp.notMem_support_iff.mp hρ, zero_mul]

theorem inducing (j : T.Choices) (f : ∀ v, (T.place v).source.Test) :
    (∑ ρ : ↥T.reps, (T.branch j).T.delta ρ.val * D.ordinary M ρ.val (T.pure f)) =
      ∏ v, (T.place v).row (j v) (f v) := by
  have : (𝓝[(T.branch j).regular] (0 : (T.branch j).σ → ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (T.branch j).near
  obtain ⟨h, he, ht⟩ := T.split j f
  rw [← T.over_reps j (fun ρ => D.ordinary M ρ (T.pure f))]
  exact tendsto_nhds_unique ((T.branch j).inducing_limit (T.pure f))
    ((tendsto_finsetProd univ (fun v _ => ht v)).congr' he.symm)

theorem recover_pure (f : ∀ v, (T.place v).source.Test) :
    (∑ j : T.Choices, T.coefficient j *
      ∑ ρ : ↥T.reps, (T.branch j).T.delta ρ.val * D.ordinary M ρ.val (T.pure f)) =
      D.ordinary M π (T.pure f) := by
  rw [T.factor ⟨π,T.mem⟩, T.at_chosen]
  simp only [fun v => ((T.place v).recovers (f v)).symm, Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [T.inducing, coefficient, ← prod_mul_distrib]
  rfl

/-- The tuple of components can be a proper subset of the product of the
local blocks. A product of isolating tests separates every displayed tuple. -/
theorem orthogonality (ρ : ↥T.reps) :
    (∑ j : T.Choices, T.coefficient j * (T.branch j).T.delta ρ.val) =
      if ρ.val = π then 1 else 0 := by
  choose f hf using fun v : ↥(L.atLevi M).V => (T.place v).isolate (T.labels ρ v)
  have ht (τ : ↥T.reps) : D.ordinary M τ.val (T.pure f) = if τ = ρ then 1 else 0 := by
    rw [T.factor]
    by_cases he : τ = ρ
    · simp [he, hf]
    · rw [ite_eq_right he]
      obtain ⟨v,hv⟩ := Function.ne_iff.mp (T.labels.injective.ne he)
      exact prod_eq_zero (mem_univ v) ((hf v _).trans (ite_eq_right hv))
  have ho := T.recover_pure f
  have hp := ht ⟨π,T.mem⟩
  have hsum (j : T.Choices) :
      (∑ τ : ↥T.reps, (T.branch j).T.delta τ.val * D.ordinary M τ.val (T.pure f)) =
        (T.branch j).T.delta ρ.val := by
    rw [sum_eq_single_of_mem ρ (mem_univ _), ht ρ, ite_eq_left rfl, mul_one]
    intro τ _ hτ
    rw [ht τ, ite_eq_right hτ, mul_zero]
  rw [hp] at ho
  simp only [hsum] at ho
  refine ho.trans ?_
  exact if_congr ⟨fun he => (congrArg Subtype.val he).symm, fun he => Subtype.ext he.symm⟩
    rfl rfl

/-- The inverse from the inducing tests also recovers arbitrary values on the
finite block, hence the invariant weighted characters of all ambient tests. -/
theorem recover (a : L.Rep M → ℂ) :
    (∑ j : T.Choices, T.coefficient j *
      ∑ ρ ∈ (T.branch j).T.delta.support, (T.branch j).T.delta ρ * a ρ) = a π := by
  simp only [fun j => T.over_reps j a, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, T.orthogonality]
  rw [sum_eq_single_of_mem (⟨π,T.mem⟩ : ↥T.reps) (mem_univ _)]
  · simp
  · intro ρ _ hρ
    rw [ite_eq_right (show ρ.val ≠ π from fun he => hρ (Subtype.ext he)), zero_mul]

theorem endoscopic_eq (f : L.Tests S.ambient) :
    T.endoscopic f = invariantCharacter D M π f := by
  simp only [endoscopic, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    CompoundBranch.transferred_eq]
  exact T.recover (fun ρ => invariantCharacter D M ρ f)

end ProductInversion

/-- Test any translated sum against the endoscopic coefficients defined from
the local inverses. The inverses may use different local blocks for each
ordinary class in this row. -/
theorem CompoundBranch.product_expansion (C : CompoundBranch D M)
    (U : ∀ ρ : ↥C.T.delta.support, ProductInversion D M ρ.val) (f : L.Tests S.ambient) :
    C.transferred f = ∑ ρ : ↥C.T.delta.support, C.T.delta ρ.val * (U ρ).endoscopic f := by
  rw [C.transferred_eq]
  simp only [ProductInversion.endoscopic_eq]
  exact (sum_attach C.T.delta.support (fun ρ => C.T.delta ρ * invariantCharacter D M ρ f)).symm

end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.ProductInversion
