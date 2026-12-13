import Langlands.KTheory.NumberFieldHilbertSteinberg
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace

/-! # Idèles in the completions of the local Hilbert symbols -/

noncomputable section

namespace Langlands.KTheory

open NumberField IsDedekindDomain Filter GlobalClassFieldTheory.Reciprocity
open scoped NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The component of an idèle in the completion used by the local Hilbert symbol. -/
def idelePlaceComponent : ∀ v : NumberFieldPlace K, IdeleGroup K →* (placeCompletion K v)ˣ
  | .inl v => (finitePlaceLocalArtinInputMonoidHom v).comp (IdeleGroup.finiteComponent v)
  | .inr w => IdeleGroup.infiniteComponent w

/-- The comparison of finite-place completions carries integral units to local units. -/
theorem localArtinInput_mem_finitePlaceUnits (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) (hx : x ∈ (v.adicCompletionIntegers K).units) :
    finitePlaceLocalArtinInputMonoidHom v x ∈ finitePlaceUnits v := by
  rw [mem_finitePlaceUnits_iff]
  let e := finitePlaceCompletionUnitsContinuousMulEquiv v
  have he (y : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
      ‖((e y : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
        ‖(y : (HeightOneSpectrum.adicAbv K v).Completion)‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) y
  have hx₁ := norm_le_one_of_mem_adicCompletionIntegers v hx.1
  have hx₂ := norm_le_one_of_mem_adicCompletionIntegers v hx.2
  change ‖((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ ≤ 1 at hx₂
  rw [Units.val_inv_eq_inv_val, norm_inv] at hx₂
  have hxnorm : ‖(x : v.adicCompletion K)‖ = 1 :=
    le_antisymm hx₁ ((inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)).mp hx₂)
  change ‖((e.symm x : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    (HeightOneSpectrum.adicAbv K v).Completion)‖ = 1
  rw [← he, e.apply_symm_apply, hxnorm]

/-- At almost all places the component of an idèle is a local unit. -/
theorem eventually_idelePlaceComponent_mem_placeUnits (a : IdeleGroup K) :
    ∀ᶠ v : NumberFieldPlace K in cofinite, idelePlaceComponent v a ∈ placeUnits K v := by
  rw [eventually_cofinite]
  refine ((eventually_cofinite.mp (FiniteIdeleGroup.eventually_mem_localUnits a.2)).image
    Sum.inl).subset ?_
  rintro (v | w) hv
  · exact ⟨v, fun h => hv (localArtinInput_mem_finitePlaceUnits v (a.2 v) h), rfl⟩
  · exact (hv (Subgroup.mem_top _)).elim

/-- The components of a principal idèle are the images of its defining unit. -/
@[simp] theorem idelePlaceComponent_principalIdele (v : NumberFieldPlace K) (a : Kˣ) :
    idelePlaceComponent v (IdeleGroup.principalIdele K a) =
      Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a := by
  rcases v with v | w
  · change finitePlaceLocalArtinInput v
      (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K a)) =
      Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a
    rw [← finitePlaceLocalArtinInput_units_map_algebraMap v a]
    congr 1
  · apply Units.ext
    exact IdeleGroup.infiniteComponent_principalIdele a w

/-- Insert an element of `Kᵥˣ` at its place and use one at every other place. -/
def singlePlaceIdele : ∀ v : NumberFieldPlace K, (placeCompletion K v)ˣ →* IdeleGroup K
  | .inl v => (IdeleGroup.finitePlaceIdele v).comp
      (finitePlaceCompletionUnitsContinuousMulEquiv v).toMonoidHom
  | .inr w => IdeleGroup.infinitePlaceIdele w

@[simp] theorem idelePlaceComponent_singlePlaceIdele_same (v : NumberFieldPlace K)
    (x : (placeCompletion K v)ˣ) :
    idelePlaceComponent v (singlePlaceIdele v x) = x := by
  rcases v with v | w
  · change finitePlaceLocalArtinInputMonoidHom v
      (IdeleGroup.finiteComponent v
        (IdeleGroup.finitePlaceIdele v (finitePlaceCompletionUnitsContinuousMulEquiv v x))) = x
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
    exact (finitePlaceCompletionUnitsContinuousMulEquiv v).symm_apply_apply x
  · exact IdeleGroup.infinitePlaceIdele_infiniteComponent_same w x

theorem idelePlaceComponent_singlePlaceIdele_of_ne {v w : NumberFieldPlace K} (h : w ≠ v)
    (x : (placeCompletion K v)ˣ) :
    idelePlaceComponent w (singlePlaceIdele v x) = 1 := by
  rcases v with v | v <;> rcases w with w | w
  · have hw : w ≠ v := fun h' => h (congrArg Sum.inl h')
    change finitePlaceLocalArtinInputMonoidHom w
      (IdeleGroup.finiteComponent w
        (IdeleGroup.finitePlaceIdele v (finitePlaceCompletionUnitsContinuousMulEquiv v x))) = 1
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ hw, map_one]
  · exact IdeleGroup.finitePlaceIdele_infiniteComponent v w _
  · change v.Completionˣ at x
    change finitePlaceLocalArtinInputMonoidHom w
      (IdeleGroup.finiteComponent w (IdeleGroup.infinitePlaceIdele v x)) = 1
    rw [IdeleGroup.infinitePlaceIdele_finiteComponent v w x, map_one]
  · exact IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne v w x
      (fun h' => h (congrArg Sum.inr h'))

end Langlands.KTheory
