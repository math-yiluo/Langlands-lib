import Langlands.Stabilization.Ordinary.Spectral.BiFiniteDensity

/-! Detecting ordinary classes by two-sided compact-finite outer indices. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.FiniteVectors
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral

/-- A family of individual kernels with point separation and pointwise operations. -/
structure OuterFamily {G : Type*} [TopologicalSpace G] {I : Type*} (k : I → C_c(G, ℂ)) : Prop where
  isolate : ∀ x y : G, ∃ i, k i x ≠ 0 ∧ (x ≠ y → k i y = 0)
  mul : ∀ i j, ∃ a, ∀ x, k a x = k i x * k j x
  conj : ∀ i, ∃ a, ∀ x, k a x = star (k i x)

namespace OuterFamily

variable {G : Type*} [TopologicalSpace G] {I : Type*} {k : I → C_c(G, ℂ)}

theorem algebra [Group G] (h : OuterFamily k) : KernelAlgebra k where
  at_one := by
    obtain ⟨i,hi,_⟩ := h.isolate 1 1
    exact ⟨k i, Submodule.subset_span ⟨i,rfl⟩, hi⟩
  separate x y hxy := by
    obtain ⟨i,hi,hy⟩ := h.isolate x y
    exact ⟨k i, Submodule.subset_span ⟨i,rfl⟩, by rwa [hy hxy]⟩
  mul f hf g hg := by
    induction hf using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨i,rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨j,rfl⟩ := hg
        obtain ⟨a,ha⟩ := h.mul i j
        exact Submodule.subset_span ⟨a,CompactlySupportedContinuousMap.ext ha⟩
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul _ _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁
  conj f hf := by
    induction hf using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨i,rfl⟩ := hf
      obtain ⟨a,ha⟩ := h.conj i
      exact Submodule.subset_span ⟨a,CompactlySupportedContinuousMap.ext ha⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [star_add]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h₁ => rw [star_smul]; exact Submodule.smul_mem _ _ h₁

/-- Restrict products along an injection, with no translation assumption. -/
theorem products {V : Type*} [Fintype V] {Y : V → Type*} [∀ v, TopologicalSpace (Y v)]
    {J : V → Type*} (l : ∀ v, J v → C_c(Y v, ℂ)) (h : ∀ v, OuterFamily (l v))
    (p : G → ∀ v, Y v) (hp : Function.Injective p) (b : (∀ v, J v) → C_c(G, ℂ))
    (hb : ∀ i x, b i x = ∏ v, l v (i v) (p x v)) : OuterFamily b where
  isolate x y := by
    choose i hi hz using fun v => (h v).isolate (p x v) (p y v)
    refine ⟨i,?_,fun hxy => ?_⟩
    · rw [hb]; exact Finset.prod_ne_zero_iff.mpr fun v _ => hi v
    obtain ⟨v,hv⟩ := Function.ne_iff.mp (hp.ne hxy)
    rw [hb]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (hz v hv)
  mul i j := by
    choose a ha using fun v => (h v).mul (i v) (j v)
    exact ⟨a,fun x => by simp only [hb,ha,Finset.prod_mul_distrib]⟩
  conj i := by
    choose a ha using fun v => (h v).conj (i v)
    exact ⟨a,fun x => by simp only [hb,ha,star_prod]⟩

end OuterFamily

namespace KernelRank.Factors

open CentralDatum.Level
attribute [local instance] Measures.haar secondCountableDomain

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Q : Factors G)

abbrev Outer := {i : Q.Test // IsFiniteVector (left Q.H) (Q.kernel i : G → ℂ)}

def restricted (i : Q.Outer) := Q.kernel i.val

section Level

variable {F : Type} [Field F] [NumberField F] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom] {A : CentralDatum F B} {L : A.Level}
    {m : L.Measures} {P : ∀ v : L.V, Factors (PlaceGroupPoints F B v.val)}
    (R : Realization m P)

abbrev OuterIndex (P : ∀ v : L.V, Factors (PlaceGroupPoints F B v.val)) := ∀ v, (P v).Outer

def forget (i : OuterIndex P) : Index P := fun v => (i v).val

theorem Realization.outer_algebra (h : ∀ v, OuterFamily (P v).restricted) :
    KernelAlgebra (fun i : OuterIndex P => LevelKernel.middle R.level (forget i)) := by
  apply OuterFamily.algebra
  exact OuterFamily.products (fun v => (P v).restricted) h (fun g : L.Domain => g.val)
    Subtype.val_injective _ (fun i => R.middle_apply (forget i))

theorem Realization.detects (h : ∀ v, OuterFamily (P v).restricted) (π : L.Unitary.{0}) :
    ∃ i : Index P, BiFinite i ∧ π.val.integratedLinear m.dg (R.level i).kernel ≠ 0 := by
  obtain ⟨i,hi⟩ := LevelKernel.detects_outer (fun i : OuterIndex P => R.level (forget i))
    (R.outer_algebra h) π
  exact ⟨forget i,fun v => (i v).property,hi⟩

end Level
end KernelRank.Factors
end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.OuterFamily
