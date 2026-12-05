import Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements
import Langlands.Covering.KazhdanPatterson.KPOppositeQuotientDetection
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Representation.Induction.ClosedSemidirectLaurentTwist
import Langlands.LocalField.ResidueNormalization

/-! # Specialization of intertwiners on fixed vectors for inductions on covers of `GL_r`

The block determinant twist `x ↦ ∏ᵢ |det xᵢ|^(s aᵢ)` of a genuine representation of a covered
Levi equals `(q^s)^(ν x)` with `q` the residue cardinality and `ν x = ∑ᵢ aᵢ vᵢ(x)` the weighted
sum of the valuations of the block determinants. Hence the two families of normalized inductions,
along the opposite and the standard parabolic, are unramified families in the parameter `q^s`,
and the specialization theorem for such families gives the statement
`KPOppositeHeckeSpecializationStatement`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (Triple Character trivialRadicalCharacter)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u

section Exponent

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The exponent `e(x)` of the normalized valuation on `Fˣ`, so that `|x| = q ^ e(x)`. -/
def valuationExponent : Fˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (WithZero.log (FML.normalizedMultiplicativeValuation F (x : F)))
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
      ((Valuation.ne_zero_iff _).mpr y.ne_zero), ofAdd_add]

theorem residueNormalizedAbsoluteValue_units (x : Fˣ) :
    LocalField.residueNormalizedAbsoluteValue F (x : F) =
      (LocalField.residueCardinality F : ℝ) ^ Multiplicative.toAdd (valuationExponent F x) :=
  LocalField.residueNormalizedAbsoluteValue_of_ne_zero F x.ne_zero

theorem one_lt_residueCardinality_real : (1 : ℝ) < LocalField.residueCardinality F := by
  exact_mod_cast LocalField.residueCardinality_gt_one F

/-- The real power `q ^ s` of the residue cardinality as a complex unit. -/
def residuePowerUnit (s : ℝ) : ℂˣ :=
  Units.mk0 (((LocalField.residueCardinality F : ℝ) ^ s : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_residueCardinality_real F)) s).ne')

theorem residuePowerUnit_injective : Function.Injective (residuePowerUnit F) := by
  intro s t h
  have h' : (LocalField.residueCardinality F : ℝ) ^ s = (LocalField.residueCardinality F : ℝ) ^ t :=
    Complex.ofReal_injective (congrArg Units.val h)
  have hq := one_lt_residueCardinality_real F
  exact le_antisymm ((Real.rpow_le_rpow_left_iff hq).mp h'.le)
    ((Real.rpow_le_rpow_left_iff hq).mp h'.ge)

theorem residuePowerUnit_zpow (s : ℝ) (k : ℤ) :
    residuePowerUnit F s ^ k = residuePowerUnit F (s * k) := by
  have hq : (0 : ℝ) ≤ LocalField.residueCardinality F := Nat.cast_nonneg _
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  change (((LocalField.residueCardinality F : ℝ) ^ s : ℝ) : ℂ) ^ k =
    (((LocalField.residueCardinality F : ℝ) ^ (s * k) : ℝ) : ℂ)
  rw [← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_mul hq]

theorem residuePowerUnit_zero : residuePowerUnit F 0 = 1 := by
  apply Units.ext
  change (((LocalField.residueCardinality F : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) = 1
  rw [Real.rpow_zero, Complex.ofReal_one]

end Exponent

section Level

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (B : BlockShape r) (a : Fin B.length → ℤ)

/-- The weighted sum `∑ᵢ aᵢ e(det xᵢ)` of the valuation exponents of the block determinants of
the image of `x` in the Levi subgroup. -/
def blockValuationLevel : leviPreimage B σ →* Multiplicative ℤ where
  toFun m := Multiplicative.ofAdd (∑ i, a i * Multiplicative.toAdd
    (valuationExponent F (determinant (coveredLeviBlockProjection B σ m i))))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Pi.mul_apply, toAdd_mul, mul_add, Finset.sum_add_distrib, ofAdd_add]

theorem coveredLeviBlockRealPowerCharacter_zero_mul :
    coveredLeviBlockRealPowerCharacter B σ (fun i => 0 * (a i : ℝ)) = 1 := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  rw [coe_coveredLeviBlockRealPowerCharacter]
  simp

/-- The block determinant twist with exponents `s aᵢ` is `(q^s)^ν` times the one with
exponents `0`. -/
theorem coe_coveredLeviBlockRealPowerCharacter_mul (s : ℝ) (m : leviPreimage B σ) :
    (coveredLeviBlockRealPowerCharacter B σ (fun i => s * (a i : ℝ)) m : ℂ) =
      ((residuePowerUnit F s ^ Multiplicative.toAdd (blockValuationLevel σ B a m) : ℂˣ) : ℂ) *
        coveredLeviBlockRealPowerCharacter B σ (fun i => 0 * (a i : ℝ)) m := by
  have hq : (0 : ℝ) < LocalField.residueCardinality F :=
    zero_lt_one.trans (one_lt_residueCardinality_real F)
  rw [coveredLeviBlockRealPowerCharacter_zero_mul, MonoidHom.one_apply, Units.val_one, mul_one,
    residuePowerUnit_zpow, coe_coveredLeviBlockRealPowerCharacter]
  change _ = ((((LocalField.residueCardinality F : ℝ) ^ (s * _ : ℝ) : ℝ)) : ℂ)
  congr 1
  have hfactor : ∀ i : Fin B.length,
      LocalField.residueNormalizedAbsoluteValue F
          (determinant (coveredLeviBlockProjection B σ m i) : F) ^ (s * (a i : ℝ)) =
        (LocalField.residueCardinality F : ℝ) ^ (((Multiplicative.toAdd
          (valuationExponent F (determinant (coveredLeviBlockProjection B σ m i))) : ℤ) : ℝ) *
            (s * (a i : ℝ))) := by
    intro i
    rw [residueNormalizedAbsoluteValue_units, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  rw [Finset.prod_congr rfl (fun i _ => hfactor i), ← Real.rpow_sum_of_pos hq]
  congr 1
  change _ = s * ((∑ i, a i * Multiplicative.toAdd
    (valuationExponent F (determinant (coveredLeviBlockProjection B σ m i))) : ℤ) : ℝ)
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isOpen_ker_blockValuationLevel (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen ((blockValuationLevel σ B a).ker : Set (leviPreimage B σ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine Subgroup.isOpen_mono (H₁ := (coveredLeviBlockRealPowerCharacter B σ
    (fun i => 1 * (a i : ℝ))).ker) ?_ (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D _)
  intro m hm
  rw [MonoidHom.mem_ker] at hm ⊢
  have h := coe_coveredLeviBlockRealPowerCharacter_mul σ B a 1 m
  rw [hm, coveredLeviBlockRealPowerCharacter_zero_mul, MonoidHom.one_apply, Units.val_one,
    mul_one, residuePowerUnit_zpow] at h
  have hk := residuePowerUnit_injective F ((residuePowerUnit_zero F).trans (Units.ext (u := 1) h))
  rw [one_mul, eq_comm, Int.cast_eq_zero] at hk
  exact toAdd_eq_zero.mp hk

end Level

/-- The quotient by the covered opposite parabolic is compact. -/
theorem kpOppositeParabolic_compactSpace {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r) :
    letI := D.topology
    CompactSpace (Induction.LeftQuotient (kpOppositeParabolicTriple σ D hn B).P) := by
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : CompactSpace (Induction.LeftQuotient (kpParabolicTriple σ D hn B.reverse).P) :=
    kpParabolic_compactSpace σ D hn B.reverse
  let g : σ.Extension := ⟨1, B.reverseMatrix F⟩
  exact (Aubert.General.conjugationLeftQuotientHomeomorph g
    (kpReverse_conj_mem_oppositeParabolic_iff σ D hn B g rfl)).symm.compactSpace

/-- Proof of `KPOppositeHeckeSpecializationStatement`. -/
theorem kpOppositeHeckeSpecialization : KPOppositeHeckeSpecializationStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε B τ a
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K hK hadm hinf s
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T₁ := kpOppositeParabolicTriple σ D hn B
  let T₂ := kpParabolicTriple σ D hn B
  let : CompactSpace (Induction.LeftQuotient T₁.P) := kpOppositeParabolic_compactSpace σ D hn B
  let : CompactSpace (Induction.LeftQuotient T₂.P) := kpParabolic_compactSpace σ D hn B
  have hT₁ : Continuous T₁.projection := by
    have h := kpOpposite_projection_continuous σ D hn B
    rwa [Triple.isSemidirectDecomposition_projection] at h
  have hT₂ : Continuous T₂.projection := continuous_kpParabolicTriple_projection σ D hn B
  let ψ : ℝ → leviPreimage B σ →* ℂˣ :=
    fun s => coveredLeviBlockRealPowerCharacter B σ (fun i => s * (a i : ℝ))
  have hψo : ∀ s, IsOpen ((ψ s).ker : Set (leviPreimage B σ)) :=
    fun s => isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D _
  let ν := blockValuationLevel σ B a
  have hψ : ∀ s m, (ψ s m : ℂ) =
      ((residuePowerUnit F s ^ Multiplicative.toAdd (ν m) : ℂˣ) : ℂ) * ψ 0 m :=
    fun s m => coe_coveredLeviBlockRealPowerCharacter_mul σ B a s m
  have hνo : IsOpen (ν.ker : Set (leviPreimage B σ)) := isOpen_ker_blockValuationLevel σ B a D
  have hν₁ : ∀ (x : σ.Extension) (p : T₁.P), x⁻¹ * (p : σ.Extension) * x ∈ K.toSubgroup →
      ν (T₁.projection p) = 1 := fun x p hp =>
    ClosedSemidirect.LaurentTwist.map_eq_one_of_conj_mem T₁.closed_P hK (ν.comp T₁.projection)
      (hT₁.isOpen_preimage _ hνo) x p hp
  have hν₂ : ∀ (x : σ.Extension) (p : T₂.P), x⁻¹ * (p : σ.Extension) * x ∈ K.toSubgroup →
      ν (T₂.projection p) = 1 := fun x p hp =>
    ClosedSemidirect.LaurentTwist.map_eq_one_of_conj_mem T₂.closed_P hK (ν.comp T₂.projection)
      (hT₂.isOpen_preimage _ hνo) x p hp
  have hA : (τ.obj.twist (ψ 0) (hψo 0)).IsAdmissible :=
    (SmoothRep.isAdmissible_twist_iff _ _ _).mpr hadm
  have : FiniteDimensional ℂ (fixedVectors ((trivialRadicalCharacter T₁).normalizedInductionFunctor.obj
      (τ.obj.twist (ψ 0) (hψo 0))).representation K.toSubgroup) :=
    (ClosedSemidirect.LaurentTwist.isAdmissible_normalizedInduction hT₁
      (trivialRadicalCharacter T₁) (fun _ => rfl) _ hA).2 K
  have : FiniteDimensional ℂ (fixedVectors ((trivialRadicalCharacter T₂).normalizedInductionFunctor.obj
      (τ.obj.twist (ψ 0) (hψo 0))).representation K.toSubgroup) :=
    (ClosedSemidirect.LaurentTwist.isAdmissible_normalizedInduction hT₂
      (trivialRadicalCharacter T₂) (fun _ => rfl) _ hA).2 K
  exact ClosedSemidirect.LaurentTwist.exists_ne_zero_commuting_of_infinite
    (trivialRadicalCharacter T₁) (trivialRadicalCharacter T₂) τ.obj τ.obj ν ν K hK hν₁ hν₂
    (ψ 0) (hψo 0) (ψ 0) (hψo 0) (residuePowerUnit F) (residuePowerUnit_injective F)
    ψ hψo hψ ψ hψo hψ hinf s

end Langlands.KazhdanPatterson
