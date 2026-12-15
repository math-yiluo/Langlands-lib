import Langlands.Covering.KazhdanPatterson.KPTameHilbertWeight
import Langlands.Covering.KazhdanPatterson.KPUnramifiedWeightShift
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.ClassFieldTheory.Local.NormExistenceUniversalLift

/-! # Cyclic induction data from the radical field -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange KTheory ClassFieldTheory.Local ClassFieldTheory.Local.KummerNorm LocalClassField
open ValuativeRel _root_.Polynomial
open GeneralLinear.Iwasawa (IsUniformizingElement)
open private circle_model from Langlands.Covering.KazhdanPatterson.KPUnramifiedWeightShift
open private kp_norm_index from Langlands.Covering.KazhdanPatterson.KPTameHilbertWeight

private theorem cyclic_generator (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] :
    ∃ σ : E ≃ₐ[F] E, IsCyclicAlgebra σ (Module.finrank F E) := by
  obtain ⟨σ, hgen⟩ := IsCyclic.exists_monoid_generator (α := E ≃ₐ[F] E)
  refine ⟨σ, inferInstance, rfl, inferInstance, ?_, ?_⟩
  · exact (orderOf_eq_card_of_forall_mem_powers hgen).trans (IsGalois.card_aut_eq_finrank F E)
  · intro x hx
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed x).mpr
    intro g
    obtain ⟨i, rfl⟩ := hgen g
    change (σ ^ i) x = x
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]

/-- The extension and norm character from the torsion coordinates give a cyclic
algebra generator, a circle character and a unit sign eigenvector. -/
def KPTameTransferData (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] (n : ℕ) [NeZero n] : Prop :=
  (primitiveRoots n F).Nonempty → ∀ (x : Fˣ) (y : E), y ^ n = algebraMap F E x →
    Nonempty (radicalField F n (x : F) ≃ₐ[F] E) →
    (∃ π : Fˣ, IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom π)) →
    ∀ χ : Fˣ →* ℂˣ, χ.ker = normSubgroup F (radicalField F n (x : F)) →
    let d := Module.finrank F E
    χ.ker = normSubgroup F E ∧ χ.ker.index = d ∧
      ∃ (κ : Fˣ →* Circle) (σ : E ≃ₐ[F] E), (∀ t, (χ t : ℂ) = (κ t : ℂ)) ∧
        κ.ker = normSubgroup F E ∧ IsCyclicAlgebra σ d ∧
        ∀ m : ℕ, ∃ e₀ : E, valuation E e₀ = 1 ∧ σ e₀ = (-1) ^ (m * (d - 1)) * e₀

set_option maxHeartbeats 900000 in
theorem kpTameTransferData {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel E] {n : ℕ} [NeZero n] : KPTameTransferData F E n := by
  rintro hζ x y hy ⟨e⟩ ⟨π, hπ⟩ χ hχ d
  let R := radicalField F n (x : F)
  let : IsAbelianGalois F R := isAbelianGalois_radicalField hζ x
  let : IsGalois F E := IsGalois.of_algEquiv e
  let : IsSplittingField F E (X ^ n - C (x : F)) :=
    IsSplittingField.of_algEquiv _ _ e
  let : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_injective (kummerCharacter hζ hy)
    (kummerCharacter_injective hζ hy)
  obtain ⟨σ, hσ⟩ := cyclic_generator F E
  let : IsAbelianGalois F E := hσ.isAbelianGalois
  have hk := hχ.trans (normSubgroup_eq_of_algEquiv F R E e)
  have hi : χ.ker.index = d := by rw [hk, kp_norm_index F E]
  let : χ.ker.FiniteIndex := ⟨hi.symm ▸ Module.finrank_pos.ne'⟩
  obtain ⟨κ, hker, hval⟩ := circle_model χ
  refine ⟨hk, hi, κ, σ, fun t => (hval t).symm, hker.trans hk, hσ, ?_⟩
  intro m
  obtain ⟨w, hw, hwσ⟩ := exists_ne_zero_sign_eigenvector hσ m
  obtain ⟨j, hj⟩ := hπ.2 w hw
  let t := algebraMap F E (π : F)
  change valuation E w = valuation E t ^ j at hj
  refine ⟨w / t ^ j, ?_, ?_⟩
  · rw [map_div₀, map_zpow₀, ← hj, div_self ((_root_.map_ne_zero _).mpr hw)]
  · rw [map_div₀, map_zpow₀, show σ t = t from σ.commutes _, hwσ, mul_div_assoc]

end Langlands.KazhdanPatterson
