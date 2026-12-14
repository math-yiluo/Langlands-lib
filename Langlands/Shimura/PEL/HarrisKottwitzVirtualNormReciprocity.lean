import Langlands.Shimura.PEL.HarrisKottwitzVirtualFiniteParity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalization

/-! # A rational norm comparison implies finite parity -/

noncomputable section

open NumberField Langlands.Global Langlands.CentralSimple
open Langlands.ClassFieldTheory.Global GlobalClassFieldTheory.Reciprocity
open scoped TensorProduct NumberField Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDifferences

variable (L : Type) [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℚ L]

/-- The number contributed by a rational unit to the local failure count. -/
def normFailure (d : ℚˣ) (v : Place ℚ) : ℕ :=
  if IsRationalTensorNorm L (placeCompletion ℚ v) d.val then 0 else 1

private local instance : IsAbelianGalois ℚ L where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := L ≃ₐ[ℚ] L)).mul_comm x y⟩

/-- The number of non-norm places of a rational unit is even when counted
on any finite set containing all of them. -/
theorem even_normFailure (d : ℚˣ) (H : Finset (Place ℚ))
    (hH : ∀ v, v ∉ H → IsRationalTensorNorm L (placeCompletion ℚ v) d.val) :
    Even (∑ v ∈ H, normFailure L d v) := by
  let x (v : Place ℚ) := Units.map (algebraMap ℚ (placeCompletion ℚ v)).toMonoidHom d
  let a := ∏ v ∈ H, injectPlace v (x v)
  let b := IdeleGroup.principalIdele ℚ d
  have hb (v : Place ℚ) : projectPlace v b = x v := by
    apply Units.ext
    cases v with
    | inl v => exact IdeleGroup.infiniteComponent_principalIdele d v
    | inr v => exact IdeleGroup.finiteComponent_principalIdele d v
  have ha (v : Place ℚ) : projectPlace v a = if v ∈ H then x v else 1 := by
    unfold a
    rw [map_prod]
    by_cases h : v ∈ H
    · rw [ite_eq_left h, Finset.prod_eq_single_of_mem v h, project_inject_place]
      exact fun w _ hw => project_inject_other v w _ (Ne.symm hw)
    · rw [ite_eq_right h]
      exact Finset.prod_eq_one fun w hw => project_inject_other v w _ (by rintro rfl; exact h hw)
  have he (v : Place ℚ) : ∃ z : (placeCompletion ℚ v ⊗[ℚ] L)ˣ,
      Algebra.norm (placeCompletion ℚ v) z.val = (projectPlace v (b / a)).val := by
    rw [map_div, ha, hb]
    split
    · exact ⟨1, by simp⟩
    · rename_i h
      rw [div_one]
      exact hH v h
  have hn : b / a ∈ (RelativeIdeleGroup.norm ℚ L).range := by
    rw [mem_relativeIdeleNorm_range_iff_localTensorNorms]
    constructor
    · intro w
      obtain ⟨z, hz⟩ := he (.inl w)
      exact ⟨z, Units.ext hz⟩
    · intro w
      obtain ⟨z, hz⟩ := he (.inr w)
      exact ⟨z, Units.ext hz⟩
  obtain ⟨y, hy⟩ := hn
  let e := relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := L)
  have hobs : quadraticIdeleNormObstruction ℚ L a = 1 := by
    apply (quadraticIdeleNormObstruction_eq_one_iff ℚ L a).mpr
    refine ⟨d, (e y)⁻¹, ?_⟩
    rw [map_inv, IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hy]
    change a = b * (b / a)⁻¹
    rw [inv_div, mul_comm, div_mul_cancel]
  have hsign : quadraticIdeleNormSign ℚ L a = 1 := by
    change (if quadraticIdeleNormObstruction ℚ L a = 1 then (1 : ℂ) else -1) = 1
    exact ite_eq_left hobs
  rw [← neg_one_pow_eq_one_iff_even (show (-1 : ℂ) ≠ 1 by norm_num),
    ← Finset.prod_pow_eq_pow_sum]
  refine Eq.trans ?_ hsign
  unfold a
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  change (-1 : ℂ) ^ normFailure L d v =
    if quadraticIdeleNormObstruction ℚ L (injectPlace v (x v)) = 1 then 1 else -1
  simp only [quadratic_place_kernel L v (x v)]
  change (-1 : ℂ) ^ normFailure L d v =
    if IsRationalTensorNorm L (placeCompletion ℚ v) d.val then 1 else -1
  unfold normFailure
  split <;> simp

open Langlands.GroupScheme.SU3Root Langlands.GroupScheme.Quaternionic
open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes} {p : ℕ} [Fact p.Prime]

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

/-- Compare the away tests with one rational number. At the distinguished prime
its norm sign must be multiplied by the real norm sign. -/
theorem finiteParity_of_normComparison (hD : D.IsDivision)
    (β : VirtualDifferences (D := D) γ p) (d : ℚˣ)
    (ha : ∀ w, (β.away w).EvenAt L (FiniteCompletion ℚ w.1) 1 ↔
      IsRationalTensorNorm L (FiniteCompletion ℚ w.1) d.val)
    (hp : β.atP.EvenAt L ℚ_[p] 1 ↔
      (IsRationalTensorNorm L ℚ_[p] d.val ↔ IsRationalTensorNorm L ℝ d.val)) :
    β.FiniteParity L := by
  let s := β.finite.toFinset
  have hs (w) (hw : w ∉ s) : β.away w = 1 := by simpa [s] using hw
  refine ⟨s, hs, ?_⟩
  let wReal := (default : NumberField.InfinitePlace ℚ)
  let vr : Place ℚ := .inl wReal
  let vp : Place ℚ := .inr (rationalPrimePlace p)
  let c : PrimeToFinitePlace p → Place ℚ := fun w => .inr w.val
  let H := insert vr (insert vp (s.image c))
  have tw (w : PrimeToFinitePlace p) : IsRationalTensorNorm L (placeCompletion ℚ (c w)) d.val ↔
      (β.away w).EvenAt L (FiniteCompletion ℚ w.1) 1 := by
    rw [ha]
    let i : placeCompletion ℚ (c w) ≃ₐ[ℚ] FiniteCompletion ℚ w.val :=
      (RingEquiv.refl (FiniteCompletion ℚ w.val)).toRatAlgEquiv
    exact ⟨IsRationalTensorNorm.map L i.toAlgHom, IsRationalTensorNorm.map L i.symm.toAlgHom⟩
  have hH (v) (hv : v ∉ H) : IsRationalTensorNorm L (placeCompletion ℚ v) d.val := by
    rcases v with w | w
    · exact (hv (Finset.mem_insert.mpr (.inl (congrArg Sum.inl (Subsingleton.elim w wReal))))).elim
    · by_cases hw : (p : 𝓞 ℚ) ∉ w.asIdeal
      · let w' : PrimeToFinitePlace p := ⟨w, hw⟩
        have hws : w' ∉ s := fun h => hv (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c h)))
        apply (tw w').mpr
        rw [hs w' hws]
        exact VirtualChange.evenAt_one hD L _
      · have he := eq_rationalPrimePlace p (not_not.mp hw)
        exact (hv (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl
          (congrArg Sum.inr he))))).elim
  let ep : placeCompletion ℚ vp ≃ₐ[ℚ] ℚ_[p] :=
    (rationalPlaceCompletionEquiv p).toAlgEquiv.toRingEquiv.toRatAlgEquiv
  let er : placeCompletion ℚ vr ≃ₐ[ℚ] ℝ :=
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      (IsTotallyReal.isReal wReal)).toRatAlgEquiv
  have tp : IsRationalTensorNorm L (placeCompletion ℚ vp) d.val ↔ IsRationalTensorNorm L ℚ_[p] d.val :=
    ⟨IsRationalTensorNorm.map L ep.toAlgHom, IsRationalTensorNorm.map L ep.symm.toAlgHom⟩
  have tr : IsRationalTensorNorm L (placeCompletion ℚ vr) d.val ↔ IsRationalTensorNorm L ℝ d.val :=
    ⟨IsRationalTensorNorm.map L er.toAlgHom, IsRationalTensorNorm.map L er.symm.toAlgHom⟩
  have hinj : Function.Injective c := fun _ _ h => Subtype.ext (Sum.inr.inj h)
  have hnp : vp ∉ s.image c := by
    intro hm
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
    exact w.property ((Sum.inr.inj hw).symm ▸ natCast_mem_rationalPrimePlace p)
  have hnr : vr ∉ insert vp (s.image c) := by simp [vr, vp, c]
  have he := even_normFailure L d H hH
  unfold H at he
  rw [Finset.sum_insert hnr, Finset.sum_insert hnp, Finset.sum_image hinj.injOn] at he
  simp only [normFailure, tp, tr, tw, Nat.even_add] at he
  by_cases h₁ : IsRationalTensorNorm L ℚ_[p] d.val <;>
    by_cases h₂ : IsRationalTensorNorm L ℝ d.val <;>
    simpa [hp, h₁, h₂, Nat.even_add] using he

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDifferences
