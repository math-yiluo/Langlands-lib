import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversions
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAlignment
import Langlands.Representation.RealReductive.AdjointCoefficientAlgebra
import Langlands.Representation.RealReductive.IwasawaOppositeCell
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

/-! # Translated chambers and successive Weyl lifts -/

noncomputable section
set_option autoImplicit false

open Filter Langlands.LinearLieGroup Langlands.RealReductive Langlands.Shimura
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace Langlands.RealReductive.ParabolicPair

variable (P : ParabolicPair R)

theorem continuous_complexDual_eval (H : P.splitPart) :
    Continuous (fun ν : P.ComplexDual => ν H) := by
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let L : P.ComplexDual →ₗ[ℂ] ℂ := ⟨⟨fun ν => ν H, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact L.continuous_of_finiteDimensional

/-- Every translated chamber contains a tail of the ray trace-dual to the
regular element, including when the set of positive roots is empty. -/
theorem eventually_mem_positiveConeTranslate (c : ℝ) :
    ∀ᶠ t : ℝ in atTop, ComplexDual.ofReal P (t • P.splitTraceForm P.regularElement) ∈
      P.positiveConeTranslate c := by
  unfold positiveConeTranslate
  simp only [Set.mem_ofPred_eq]
  apply (eventually_all_finite P.positiveRoots_finite).mpr
  intro α hα
  have h : Tendsto (fun t : ℝ => t * α P.regularElement) atTop atTop :=
    tendsto_id.atTop_mul_const hα.2
  filter_upwards [h.eventually (eventually_gt_atTop c)] with t ht H hH
  change c < ((↑(t * traceForm (P.regularElement : 𝔸) (H : 𝔸)) : ℂ)).re
  rw [Complex.ofReal_re, traceForm_comm, hH]
  exact ht

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open private map_rootSpace from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

variable {P Q S : ParabolicPair R} (a : WeylLift P Q)

/-- Precomposition by the inverse split action, as a change of complex coordinates. -/
def parameterEquiv : P.ComplexDual ≃L[ℂ] Q.ComplexDual := by
  letI : FiniteDimensional ℂ P.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates P).symm.finiteDimensional
  letI : FiniteDimensional ℂ Q.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates Q).symm.finiteDimensional
  let e : P.ComplexDual ≃ₗ[ℂ] Q.ComplexDual :=
    { toFun := a.parameter
      invFun := fun η => (show Q.splitPart →ₗ[ℝ] ℂ from η).comp a.split.symm.toLinearMap
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
      left_inv := fun ν => by
        apply DFunLike.ext
        intro H
        change ν (a.split (a.split.symm H)) = ν H
        rw [LinearEquiv.apply_symm_apply]
      right_inv := fun η => by
        apply DFunLike.ext
        intro H
        change η (a.split.symm (a.split H)) = η H
        rw [LinearEquiv.symm_apply_apply] }
  exact e.toContinuousLinearEquiv

theorem parameterEquiv_apply (ν : P.ComplexDual) : a.parameterEquiv ν = a.parameter ν := rfl

/-- Differentiate the one-parameter conjugation identity of the lift. -/
theorem split_eq_ad (X : Q.splitPart) : (a.split X : 𝔸) = R.ad a.rep⁻¹ X := by
  have he (t : ℝ) := a.conjA (t • X)
  have e : (fun t : ℝ => NormedSpace.exp (t • (a.split X : 𝔸))) =
      fun t : ℝ => ((R.toUnits a.rep⁻¹ : 𝔸ˣ) : 𝔸) * NormedSpace.exp (t • (X : 𝔸)) *
        ((R.toUnits a.rep : 𝔸ˣ) : 𝔸) := by
    funext t
    have h := he t
    rw [map_smul, P.coverA_id, Q.coverA_id, ← P.coe_splitPartExp, ← Q.coe_splitPartExp] at h
    have hu := congrArg (fun g => ((R.toUnits g : 𝔸ˣ) : 𝔸)) h
    simpa only [map_mul, Units.val_mul, P.toUnits_splitPartExp, Q.toUnits_splitPartExp,
      coe_expUnit, Submodule.coe_smul] using hu
  have h₁ := hasDerivAt_exp_smul_const (a.split X : 𝔸) (0 : ℝ)
  have h₂ := ((hasDerivAt_exp_smul_const (X : 𝔸) (0 : ℝ)).const_mul
    ((R.toUnits a.rep⁻¹ : 𝔸ˣ) : 𝔸)).mul_const ((R.toUnits a.rep : 𝔸ˣ) : 𝔸)
  rw [e] at h₁
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, R.ad_apply, map_inv,
    inv_inv] using h₁.unique h₂

theorem split_symm_eq_ad (X : P.splitPart) : (a.split.symm X : 𝔸) = R.ad a.rep X := by
  have h := a.split_eq_ad (a.split.symm X)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, ← R.ad_mul, mul_inv_cancel, R.ad_one]

theorem traceDual_split {β : Module.Dual ℝ Q.splitPart} {H : Q.splitPart}
    (hH : Q.IsTraceDual β H) : P.IsTraceDual (a.split.symm.dualMap β) (a.split H) := by
  intro X
  rw [a.split_eq_ad, R.traceForm_ad, inv_inv, ← a.split_symm_eq_ad, hH]
  rfl

theorem isRoot_split {β : Module.Dual ℝ Q.splitPart} (hβ : Q.IsRoot β) :
    P.IsRoot (a.split.symm.dualMap β) := by
  have h : Q.splitPart.map (R.ad a.rep⁻¹) = P.splitPart := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      rw [← show (a.split ⟨X,hX⟩ : 𝔸) = R.ad a.rep⁻¹ X from a.split_eq_ad _]
      exact (a.split _).property
    · intro X hX
      refine ⟨_, (a.split.symm ⟨X,hX⟩).property, ?_⟩
      rw [← a.split_eq_ad, LinearEquiv.apply_symm_apply]
  have he : a.split = ParabolicPair.conjugateSplitEquiv Q h := by
    apply LinearEquiv.ext
    intro X
    exact Subtype.ext (a.split_eq_ad X)
  refine ⟨fun e => hβ.1 (a.split.symm.dualMap.injective (e.trans (map_zero _).symm)), ?_⟩
  rw [he, ← map_rootSpace h]
  intro hz
  apply hβ.2
  apply eq_bot_iff.mpr
  intro X hX
  have hx : R.ad a.rep⁻¹ X ∈ (Q.rootSpace β).map (R.ad a.rep⁻¹) := ⟨X, hX, rfl⟩
  rw [hz, Submodule.mem_bot] at hx
  rw [Submodule.mem_bot, ← R.ad_one X, ← mul_inv_cancel a.rep, R.ad_mul, hx, map_zero]

variable (b : WeylLift Q S)

/-- The second lift inverts only roots that were positive at the source. -/
def NoCancellation : Prop :=
  ∀ β ∈ b.inversions, 0 < β (a.split.symm P.regularElement)

theorem positive_of_noCancellation (h : a.NoCancellation b)
    {β : Module.Dual ℝ Q.splitPart} (hβ : β ∈ b.inversions) :
    a.split.symm.dualMap β ∈ P.positiveRoots :=
  ⟨a.isRoot_split hβ.1.1, h β hβ⟩

theorem parameter_gt_of_noCancellation (h : a.NoCancellation b)
    {c : ℝ} {ν : P.ComplexDual} (hν : ν ∈ P.positiveConeTranslate c)
    {β : Module.Dual ℝ Q.splitPart} (hβ : β ∈ b.inversions)
    {H : Q.splitPart} (hH : Q.IsTraceDual β H) : c < (a.parameter ν H).re :=
  hν _ (a.positive_of_noCancellation b h hβ) _ (a.traceDual_split hH)

variable {a b} {w : WeylLift P S} (p : Product a b w)

include p in
/-- The no-cancellation condition means exactly that all roots reversed at
the second step, pulled back to the source, are reversed by the product. -/
theorem Product.noCancellation_iff :
    a.NoCancellation b ↔ a.split.symm.dualMap '' b.inversions ⊆ w.inversions := by
  constructor
  · rintro h _ ⟨β, hβ, rfl⟩
    refine ⟨a.positive_of_noCancellation b h hβ, ?_⟩
    change β (a.split.symm (w.split S.regularElement)) < 0
    rw [p.split_eq, LinearEquiv.symm_apply_apply]
    exact hβ.2
  · intro h β hβ
    exact (h (Set.mem_image_of_mem _ hβ)).1.2

theorem disjoint_inversions :
    Disjoint a.inversions (a.split.symm.dualMap '' b.inversions) := by
  rw [Set.disjoint_left]
  rintro _ h ⟨β,hβ,rfl⟩
  have hn : β (a.split.symm (a.split Q.regularElement)) < 0 := h.2
  rw [LinearEquiv.symm_apply_apply] at hn
  exact (not_lt_of_ge hβ.1.2.le) hn

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
