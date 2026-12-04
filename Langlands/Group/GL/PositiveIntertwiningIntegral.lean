import Langlands.Group.GL.IwasawaSphericalFunction
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.BaseChange.WeylHaarScaling
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof

/-! # Positive intertwining integrals of spherical functions -/

noncomputable section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace Langlands.GeneralLinear.PositiveSpherical

open Iwasawa

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

/-! ### The Weyl action on exponent characters -/

section Characters

/-- Precomposition of exponents with a permutation, `λ ↦ λ ∘ w`. -/
def permuteExponent (w : Equiv.Perm (Fin (m + 1))) :
    Multiplicative (Fin (m + 1) → ℤ) →* Multiplicative (Fin (m + 1) → ℤ) where
  toFun lam := Multiplicative.ofAdd fun i => Multiplicative.toAdd lam (w i)
  map_one' := rfl
  map_mul' _ _ := rfl

variable (F) in
/-- The residue cardinality `q` as a positive real unit. -/
def residueUnit : ℝ≥0ˣ :=
  Units.mk0 (LocalField.residueCardinality F : ℝ≥0)
    (Nat.cast_ne_zero.mpr (by have := LocalField.residueCardinality_gt_one F; omega))

@[simp]
theorem residueUnit_val : (residueUnit F : ℝ≥0) = (LocalField.residueCardinality F : ℝ≥0) :=
  rfl

variable (F) in
/-- The character `λ ↦ ∏ q ^ (λ j - λ i)` over the roots `(i, j)` of `U ∩ w U⁻ w⁻¹`. -/
def inversionModulus (w : Equiv.Perm (Fin (m + 1))) : ExponentCharacter m where
  toFun lam := ∏ c : InversionRoot w,
    residueUnit F ^ (Multiplicative.toAdd lam c.val.2 - Multiplicative.toAdd lam c.val.1)
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← zpow_add]
    congr 1
    simp only [toAdd_mul, Pi.add_apply]
    ring

variable (F) in
/-- The Weyl action `(w • χ)(λ) = χ(λ ∘ w) ∏ q ^ (λ j - λ i)`, the product over the roots
`(i, j)` of `U ∩ w U⁻ w⁻¹`. -/
def weylAction (w : Equiv.Perm (Fin (m + 1))) (χ : ExponentCharacter m) : ExponentCharacter m :=
  χ.comp (permuteExponent w) * inversionModulus F w

theorem weylAction_apply (w : Equiv.Perm (Fin (m + 1))) (χ : ExponentCharacter m)
    (lam : Multiplicative (Fin (m + 1) → ℤ)) :
    weylAction F w χ lam = χ (permuteExponent w lam) * inversionModulus F w lam :=
  rfl

instance isEmpty_inversionRoot_one : IsEmpty (InversionRoot (1 : Equiv.Perm (Fin (m + 1)))) :=
  ⟨fun c => lt_asymm c.2.1 c.2.2⟩

theorem weylAction_one (χ : ExponentCharacter m) : weylAction F 1 χ = χ := by
  refine MonoidHom.ext fun lam => ?_
  rw [weylAction_apply]
  have h : inversionModulus F (1 : Equiv.Perm (Fin (m + 1))) lam = 1 := Fintype.prod_empty _
  rw [h, mul_one]
  rfl

/-- The Weyl action is multiplicative along length-additive products. -/
theorem weylAction_mul {w₁ w₂ : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    (χ : ExponentCharacter m) :
    weylAction F (w₁ * w₂) χ = weylAction F w₁ (weylAction F w₂ χ) := by
  refine MonoidHom.ext fun lam => ?_
  simp only [weylAction_apply]
  have hD : inversionModulus F (w₁ * w₂) lam =
      inversionModulus F w₂ (permuteExponent w₁ lam) * inversionModulus F w₁ lam := by
    change (∏ c : InversionRoot (w₁ * w₂), _) = (∏ d : InversionRoot w₂, _) * ∏ d : InversionRoot w₁, _
    refine (Fintype.prod_equiv (inversionRootSumEquiv h) _ (Sum.elim
      (fun d : InversionRoot w₂ => residueUnit F ^
        (Multiplicative.toAdd (permuteExponent w₁ lam) d.val.2 -
          Multiplicative.toAdd (permuteExponent w₁ lam) d.val.1))
      (fun d : InversionRoot w₁ => residueUnit F ^
        (Multiplicative.toAdd lam d.val.2 - Multiplicative.toAdd lam d.val.1))) fun c => ?_).trans
      (Fintype.prod_sum_type _)
    obtain ⟨x, rfl⟩ := (inversionRootSumEquiv h).symm.surjective c
    rw [Equiv.apply_symm_apply]
    rcases x with d | d
    · rw [Sum.elim_inl, inversionRootSumEquiv_symm_inl]
      rfl
    · rw [Sum.elim_inr, inversionRootSumEquiv_symm_inr]
  rw [hD, ← mul_assoc]
  rfl

end Characters

/-! ### The positive intertwining integral -/

section Integral

variable [MeasurableSpace F] [BorelSpace F]

/-- The positive intertwining integral `y ↦ ∫ Φ(w⁻¹ a y) da` over `U ∩ w U⁻ w⁻¹`, in the
inversion coordinates with the product of the additive measure `μF`. -/
def intertwining (μF : Measure F) (w : Equiv.Perm (Fin (m + 1)))
    (Φ : GeneralLinear (m + 1) F → ℝ≥0∞) (y : GeneralLinear (m + 1) F) : ℝ≥0∞ :=
  ∫⁻ X, Φ ((permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val * y)
    ∂Measure.pi fun _ : InversionRoot w => μF

omit [MeasurableSpace F] [BorelSpace F] in
theorem continuous_intertwining_integrand {w : Equiv.Perm (Fin (m + 1))}
    {Φ : GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : Continuous Φ) (y : GeneralLinear (m + 1) F) :
    Continuous fun X : InversionRoot w → F =>
      Φ ((permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val * y) :=
  hΦ.comp ((continuous_const.mul
    (continuous_subtype_val.comp (inversionCoordinates w).symm.continuous)).mul continuous_const)

theorem intertwining_const_mul (μF : Measure F) (w : Equiv.Perm (Fin (m + 1))) (a : ℝ≥0∞)
    {Φ : GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : Continuous Φ) (y : GeneralLinear (m + 1) F) :
    intertwining μF w (fun g => a * Φ g) y = a * intertwining μF w Φ y :=
  lintegral_const_mul a (continuous_intertwining_integrand hΦ y).measurable

/-- For a length-additive product the positive intertwining integrals compose. -/
theorem intertwining_mul (μF : Measure F) [SigmaFinite μF] [μF.IsAddLeftInvariant]
    {w₁ w₂ : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    {Φ : GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : Continuous Φ) (y : GeneralLinear (m + 1) F) :
    intertwining μF (w₁ * w₂) Φ y = intertwining μF w₁ (intertwining μF w₂ Φ) y := by
  have hp := inversionProduct_measurePreserving (F := F) h μF
  have hG := (continuous_intertwining_integrand (w := w₁ * w₂) hΦ y).measurable
  rw [intertwining, ← hp.lintegral_comp hG, lintegral_prod_symm]
  swap
  · exact (hG.comp hp.measurable).aemeasurable
  refine lintegral_congr fun X₁ => ?_
  rw [intertwining]
  refine lintegral_congr fun X₂ => ?_
  congr 1
  simp only [Homeomorph.symm_apply_apply, inversionProduct_val, map_mul]
  group

omit [MeasurableSpace F] [BorelSpace F] in
theorem inversionCoordinates_symm_one (X : InversionRoot (1 : Equiv.Perm (Fin (m + 1))) → F) :
    ((inversionCoordinates (F := F) 1).symm X).val = 1 := by
  apply Units.ext
  ext i j
  rw [inversionCoordinates_symm_entry, dite_eq_right (fun h => lt_asymm h.1 h.2)]
  rfl

theorem intertwining_one (μF : Measure F) [SigmaFinite μF] (Φ : GeneralLinear (m + 1) F → ℝ≥0∞)
    (y : GeneralLinear (m + 1) F) : intertwining μF 1 Φ y = Φ y := by
  rw [intertwining, Measure.pi_of_empty (x := isEmptyElim), lintegral_dirac,
    inversionCoordinates_symm_one, map_one, inv_one, one_mul, one_mul]

end Integral

/-! ### Simple reflections -/

section Simple

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
theorem lt_of_succ : k < k' := by
  rw [Fin.lt_def]
  omega

include hk in
theorem isInversionRoot_simpleReflection_iff {i j : Fin (m + 1)} :
    IsInversionRoot (simpleReflection k k') (i, j) ↔ i = k ∧ j = k' := by
  rw [isInversionRoot_iff_mem_reversedPairs, simpleReflection, Equiv.swap_inv, ← simpleReflection,
    mem_reversedPairs_simpleReflection hk]
  have hkk := lt_of_succ hk
  constructor
  · rintro ⟨hij, (h | ⟨rfl, rfl⟩)⟩
    · exact h
    · exact absurd hij (lt_asymm hkk)
  · rintro ⟨rfl, rfl⟩
    exact ⟨hkk, Or.inl ⟨rfl, rfl⟩⟩

/-- The single root of a simple reflection. -/
@[instance_reducible]
def simpleRootUnique : Unique (InversionRoot (simpleReflection k k')) where
  default := ⟨(k, k'), (isInversionRoot_simpleReflection_iff hk).mpr ⟨rfl, rfl⟩⟩
  uniq c := Subtype.ext (by
    obtain ⟨h1, h2⟩ := (isInversionRoot_simpleReflection_iff hk).mp c.2
    exact Prod.ext h1 h2)

include hk in
theorem inversionModulus_simpleReflection (lam : Multiplicative (Fin (m + 1) → ℤ)) :
    inversionModulus F (simpleReflection k k') lam =
      residueUnit F ^ (Multiplicative.toAdd lam k' - Multiplicative.toAdd lam k) := by
  let _ := simpleRootUnique hk
  exact Fintype.prod_unique _

include hk in
theorem ne_of_succ : k ≠ k' := (lt_of_succ hk).ne

/-- The elementary matrix `1 + c E_{i j}` as an invertible matrix. -/
def transvectionUnit (i j : Fin (m + 1)) (hij : i ≠ j) (c : F) : GeneralLinear (m + 1) F :=
  ⟨transvection i j c, transvection i j (-c),
    by rw [transvection_mul_transvection_same i j hij, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j hij, neg_add_cancel, transvection_zero]⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transvectionUnit_val (i j : Fin (m + 1)) (hij : i ≠ j) (c : F) :
    (transvectionUnit i j hij c).val = transvection i j c :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transvectionUnit_mul (i j : Fin (m + 1)) (hij : i ≠ j) (c d : F) :
    transvectionUnit i j hij c * transvectionUnit i j hij d = transvectionUnit i j hij (c + d) :=
  Units.ext (transvection_mul_transvection_same i j hij c d)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transvectionUnit_inv (i j : Fin (m + 1)) (hij : i ≠ j) (c : F) :
    (transvectionUnit i j hij c)⁻¹ = transvectionUnit i j hij (-c) :=
  Units.ext rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transvectionUnit_mem_upperUnipotent {i j : Fin (m + 1)} (hij : i < j) (c : F) :
    transvectionUnit i j hij.ne c ∈ upperUnipotent (m + 1) F := by
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · have hba' : b < a := hba
    change transvection i j c a b = 0
    rw [transvection, Matrix.add_apply, one_apply_ne hba'.ne', single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hba
  · change transvection i j c a a = 1
    rw [transvection, Matrix.add_apply, one_apply_eq, single_apply_of_ne, add_zero]
    rintro ⟨rfl, h⟩
    exact hij.ne h.symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem transvectionUnit_mem_maximalCompact (i j : Fin (m + 1)) (hij : i ≠ j) {c : F}
    (hc : c ∈ (ValuativeRel.valuation F).integer) :
    transvectionUnit i j hij c ∈ maximalCompact F m := by
  rw [maximalCompact, Conductor.mem_integralSubgroup]
  refine ⟨fun a b => transvection_mem _ i j hc a b, fun a b => ?_⟩
  rw [transvectionUnit_inv]
  exact transvection_mem _ i j (neg_mem hc) a b

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem permutation_mem_maximalCompact (w : Equiv.Perm (Fin (m + 1))) :
    permutation (m + 1) F w ∈ maximalCompact F m := by
  rw [maximalCompact, Conductor.mem_integralSubgroup]
  have h01 : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ i j,
      permutation (m + 1) F σ i j ∈ (ValuativeRel.valuation F).integer := by
    intro σ i j
    rw [permutation_entry]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  refine ⟨h01 w, fun i j => ?_⟩
  rw [permutation_inv]
  exact h01 w⁻¹ i j

/-- The coordinate matrix of a simple reflection's group is the elementary matrix. -/
theorem inversionCoordinates_symm_simpleReflection (X : InversionRoot (simpleReflection k k') → F) :
    ((inversionCoordinates (F := F) (simpleReflection k k')).symm X).val =
      transvectionUnit k k' (ne_of_succ hk) (X (simpleRootUnique hk).default) := by
  apply Units.ext
  ext i j
  rw [inversionCoordinates_symm_entry, transvectionUnit_val, transvection, Matrix.add_apply, single_apply]
  by_cases h : IsInversionRoot (simpleReflection k k') (i, j)
  · obtain ⟨rfl, rfl⟩ := (isInversionRoot_simpleReflection_iff hk).mp h
    rw [dite_eq_left h, one_apply_ne (ne_of_succ hk), zero_add, ite_eq_left (And.intro rfl rfl)]
    rfl
  · have hn : ¬(k = i ∧ k' = j) := fun h' =>
      h ((isInversionRoot_simpleReflection_iff hk).mpr ⟨h'.1.symm, h'.2.symm⟩)
    rw [dite_eq_right h, ite_eq_right hn, add_zero, Matrix.one_apply]

/-- For a simple reflection the integral is a single additive integral. -/
theorem intertwining_simpleReflection [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    (Φ : GeneralLinear (m + 1) F → ℝ≥0∞) (y : GeneralLinear (m + 1) F) :
    intertwining μF (simpleReflection k k') Φ y =
      ∫⁻ c, Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        transvectionUnit k k' (ne_of_succ hk) c * y) ∂μF := by
  have hp : MeasurePreserving (@MeasurableEquiv.funUnique _ F (simpleRootUnique hk) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection k k') => μF) μF := by
    let _ := simpleRootUnique hk
    convert measurePreserving_funUnique μF (InversionRoot (simpleReflection k k'))
  rw [intertwining, ← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun X => ?_
  rw [inversionCoordinates_symm_simpleReflection hk]
  rfl

end Simple

end Langlands.GeneralLinear.PositiveSpherical
