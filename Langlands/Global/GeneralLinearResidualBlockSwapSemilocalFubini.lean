import Langlands.Global.GeneralLinearResidualBlockSwapPlaceFubini

/-! # Fubini at a finite set of finite places for the adelic rectangular matrices

For a finite set `S` of finite places, the integral of a function over the adelic
`(t + 1) × (r + 1)` matrices integral outside `S` is the integral, over the matrices integral at
every finite place, of the integral over the families of local matrices at the places of `S` of
the translates by the sum of their embeddings. The local measures are the measures
`localBlockSwapMeasure r t v`, which give the integral local matrices volume one, and the
families carry their product. -/

noncomputable section

open MeasureTheory NumberField
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein (integralOutside)
open CuspidalPairEisenstein.OpenCellExhaustion

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "Integers" v:max =>
  Shahidi.integralMatrices (CompletionPadic.padicField v) (t + 1) (r + 1)

private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : SecondCountableTopology Mat :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → Adeles F))
private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : LocallyCompactSpace (LocalMat v) :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

variable (r t) in
/-- The sum of the embeddings `localMatrix v` of a family of local matrices at the places
`v ∈ S`, as an additive homomorphism. -/
def localMatricesHom (S : Finset (FinitePlace F)) : (Π v : S, LocalMat v.1) →+ Mat where
  toFun X := ∑ v : S, localMatrix v.1 (X v)
  map_zero' := Finset.sum_eq_zero fun v _ => map_zero (localMatrixHom r t v.1)
  map_add' X X' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => localMatrix_add v.1 (X v) (X' v)

theorem continuous_localMatricesHom (S : Finset (FinitePlace F)) :
    Continuous (localMatricesHom r t S) := by
  show Continuous fun X : (Π v : S, LocalMat v.1) => ∑ v : S, localMatrix v.1 (X v)
  exact continuous_finsetSum _ fun v _ => (continuous_localMatrix v.1).comp (continuous_apply v)

open scoped Classical in
/-- The component at a finite place `w` of the sum of local matrices at the places of `S` is
the local matrix at `w` if `w ∈ S`, and `0` otherwise. -/
theorem matrixComponent_localMatricesHom (S : Finset (FinitePlace F))
    (X : Π v : S, LocalMat v.1) (w : FinitePlace F) :
    matrixComponent w (localMatricesHom r t S X) =
      if h : w ∈ S then (X ⟨w, h⟩ : LocalMat w) else 0 := by
  change matrixComponent w (∑ v : S, localMatrix v.1 (X v)) = _
  have hmap := map_sum (AddMonoidHom.mk' (matrixComponent (a := t + 1) (b := r + 1) w)
    (matrixComponent_add w)) (fun v : S => localMatrix v.1 (X v)) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hmap
  rw [hmap]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨w, h⟩]
    · exact matrixComponent_localMatrix w (X ⟨w, h⟩)
    · intro u _ hu
      exact matrixComponent_localMatrix_of_ne (fun e => hu (Subtype.ext e.symm)) _
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · exact Finset.sum_eq_zero fun u _ =>
      matrixComponent_localMatrix_of_ne (fun e => h (by rw [e]; exact u.2)) _

/-- The families `X` of local matrices at the places of `S` with `Y - localMatricesHom r t S X`
integral at every finite place have product volume one when `Y` is integral outside `S`, and
form the empty set otherwise. -/
theorem pi_localBlockSwapMeasure_fiber (S : Finset (FinitePlace F)) (Y : Mat) :
    Measure.pi (fun v : S => localBlockSwapMeasure r t v.1)
        {X | Y - localMatricesHom r t S X ∈ integralOutside F r t ∅} =
      (integralOutside F r t S).indicator 1 Y := by
  classical
  by_cases hY : Y ∈ integralOutside F r t S
  · rw [Set.indicator_of_mem hY, Pi.one_apply]
    rw [mem_integralOutside_iff] at hY
    have hset : {X | Y - localMatricesHom r t S X ∈ integralOutside F r t ∅} =
        Set.univ.pi fun v : S =>
          (fun X => -matrixComponent v.1 Y + X) ⁻¹' (Integers v.1 : Set (LocalMat v.1)) := by
      ext X
      change Y - localMatricesHom r t S X ∈ integralOutside F r t ∅ ↔ X ∈ Set.univ.pi _
      rw [mem_integralOutside_iff, Set.mem_univ_pi]
      constructor
      · intro h v
        rw [Set.mem_preimage, SetLike.mem_coe, mem_integralMatrices_iff]
        intro i j
        have hij := h v.1 (Finset.notMem_empty _) i j
        rw [matrixComponent_sub, matrixComponent_localMatricesHom, dite_eq_left v.2] at hij
        rw [show (-matrixComponent v.1 Y + X v) i j = -((matrixComponent v.1 Y - X v) i j) by
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]; abel]
        exact neg_mem hij
      · intro h w _ i j
        rw [matrixComponent_sub, matrixComponent_localMatricesHom]
        split_ifs with hw
        · have hX := h ⟨w, hw⟩
          rw [Set.mem_preimage, SetLike.mem_coe, mem_integralMatrices_iff] at hX
          rw [show (matrixComponent w Y - X ⟨w, hw⟩) i j =
              -((-matrixComponent w Y + X ⟨w, hw⟩) i j) by
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]; abel]
          exact neg_mem (hX i j)
        · rw [sub_zero]
          exact hY w hw i j
    rw [hset, Measure.pi_pi]
    refine Finset.prod_eq_one fun v _ => ?_
    rw [measure_preimage_add, localBlockSwapMeasure_integralMatrices]
  · rw [Set.indicator_of_notMem hY]
    have hempty : {X | Y - localMatricesHom r t S X ∈ integralOutside F r t ∅} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun X h => hY ?_
      change Y - localMatricesHom r t S X ∈ integralOutside F r t ∅ at h
      rw [mem_integralOutside_iff] at h ⊢
      intro w hw i j
      have hij := h w (Finset.notMem_empty _) i j
      rwa [matrixComponent_sub, matrixComponent_localMatricesHom, dite_eq_right hw, sub_zero] at hij
    rw [hempty, measure_empty]

/-- Fubini at the places of `S`: the integral over the matrices integral outside `S` is the
integral, over the matrices integral at every finite place, of the integral over the families of
local matrices at the places of `S`, and the inner integrands are integrable almost
everywhere. -/
theorem setIntegral_integralOutside_eq_setIntegral_localMatrices
    (haar : Measure Mat) [haar.IsAddLeftInvariant] [SFinite haar]
    (S : Finset (FinitePlace F)) {f : Mat → ℂ} (hfm : Measurable f)
    (hf : IntegrableOn f (integralOutside F r t S) haar) :
    (∀ᵐ Z ∂haar.restrict (integralOutside F r t ∅),
        Integrable (fun X => f (localMatricesHom r t S X + Z))
          (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) ∧
      ∫ Y in integralOutside F r t S, f Y ∂haar =
        ∫ Z in integralOutside F r t ∅,
          (∫ X, f (localMatricesHom r t S X + Z)
            ∂Measure.pi fun v : S => localBlockSwapMeasure r t v.1) ∂haar := by
  obtain ⟨hΦ, heq⟩ := integral_setIntegral_add_hom haar
    (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)
    (localMatricesHom r t S) (continuous_localMatricesHom S).measurable
    (measurableSet_integralOutside ∅) (measurableSet_integralOutside S)
    (pi_localBlockSwapMeasure_fiber S) hfm hf
  refine ⟨?_, heq.symm⟩
  rw [ae_restrict_iff' (measurableSet_integralOutside ∅)]
  filter_upwards [hΦ.prod_right_ae] with Z hZ hZU
  refine hZ.congr (Filter.Eventually.of_forall fun X => ?_)
  simp only [Set.indicator_of_mem hZU]

end Langlands.Global.GeneralLinearResidual
