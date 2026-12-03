import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.DeterminantWindow
import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.BaseChange.SigmaLiftCharacterIdentity.NormDeterminantCutoff
import Langlands.BaseChange.TwistedLocalDescent.Windows
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.WeylDiscriminantTopology

/-! # The induction transfer factor on the regular restriction locus -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands
open _root_.Polynomial Set _root_.Topology

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {d m : ℕ} {σ : E ≃ₐ[F] E}

/-- The extension elements whose restricted matrices are regular semisimple. -/
def regularRestrictionLocus (b : Module.Basis (Fin d) F E) : Set (GeneralLinear m E) :=
  {γ | IsRegularSemisimple (restrictionEmbedding b m γ)}

private def upperProduct {A C : Type*} [CommMonoid C] {n : ℕ}
    (r : A → A → C) (a : Fin n → A) : C :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j then r (a i) (a j) else 1

private theorem upperProduct_rotate {A C : Type*} [CommMonoid C] {n : ℕ}
    (r : A → A → C) (a : Fin (n + 1) → A) (s : C)
    (hs : ∀ i : Fin n, r (a i.succ) (a 0) = s * r (a 0) (a i.succ)) :
    upperProduct r (a ∘ finRotate (n + 1)) = s ^ n * upperProduct r a := by
  have hfront : upperProduct r a = (∏ j : Fin n, r (a 0) (a j.succ)) *
      upperProduct r (fun i : Fin n => a i.succ) := by
    simp only [upperProduct, Fin.prod_univ_succ (n := n), ite_false, Fin.succ_pos,
      ite_true, Fin.not_lt_zero, Fin.succ_lt_succ_iff, one_mul]
  have hrot (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have hlast (i : Fin (n + 1)) : ¬ Fin.last n < i := not_lt_of_ge (Fin.le_last i)
  have hback : upperProduct r (a ∘ finRotate (n + 1)) =
      upperProduct r (fun i : Fin n => a i.succ) * (∏ i : Fin n, r (a i.succ) (a 0)) := by
    simp only [upperProduct, Fin.prod_univ_castSucc (n := n), Function.comp_apply, hrot,
      finRotate_last, hlast, Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff,
      ite_true, ite_false, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  rw [hfront, hback]
  simp_rw [hs]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ac_rfl

private def conjugateCharpoly (σ : E ≃ₐ[F] E) (γ : GeneralLinear m E) (i : ℕ) : E[X] :=
  (entrywiseAut (σ ^ i) m γ).val.charpoly

private theorem conjugateCharpoly_eq (σ : E ≃ₐ[F] E) (γ : GeneralLinear m E) (i : ℕ) :
    conjugateCharpoly σ γ i = γ.val.charpoly.map ((σ ^ i : E ≃ₐ[F] E) : E →+* E) :=
  Matrix.charpoly_map _ _

private theorem conjugateCharpoly_natDegree (σ : E ≃ₐ[F] E) (γ : GeneralLinear m E) (i : ℕ) :
    (conjugateCharpoly σ γ i).natDegree = m := by
  simp [conjugateCharpoly, Matrix.charpoly_natDegree_eq_dim]

private theorem cyclicResultantProduct_eq_upperProduct (σ : E ≃ₐ[F] E) (γ : GeneralLinear m E) :
    cyclicResultantProduct σ d γ =
      upperProduct (fun p q : E[X] => resultant p q m m)
        (fun i : Fin d => conjugateCharpoly σ γ i) := by
  unfold cyclicResultantProduct upperProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  apply Finset.prod_congr (by ext j; simp)
  intro j _
  change resultant (conjugateCharpoly σ γ i) (conjugateCharpoly σ γ j)
    (conjugateCharpoly σ γ i).natDegree (conjugateCharpoly σ γ j).natDegree = _
  rw [conjugateCharpoly_natDegree, conjugateCharpoly_natDegree]

private theorem map_conjugateCharpoly_rotate (hσ : IsCyclicAlgebra σ (d + 1))
    (γ : GeneralLinear m E) (i : Fin (d + 1)) :
    (conjugateCharpoly σ γ i).map (σ : E →+* E) =
      conjugateCharpoly σ γ (finRotate (d + 1) i) := by
  have hp (z : E) : σ ((σ ^ (i : ℕ)) z) = (σ ^ ((finRotate (d + 1) i : Fin (d + 1)) : ℕ)) z := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last, Fin.val_last]
      change σ ((σ ^ d) z) = (σ ^ 0) z
      rw [← AlgEquiv.mul_apply, ← pow_succ', hσ.pow_eq_one, pow_zero]
    · rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j), pow_succ', AlgEquiv.mul_apply]
  simp only [conjugateCharpoly_eq]
  ext k
  simp only [Polynomial.coeff_map]
  exact hp _

private theorem neg_one_pow_square_exponent (m : ℕ) : (-1 : E) ^ (m * m) = (-1) ^ m := by
  rw [neg_one_pow_eq_pow_mod_two (m * m), neg_one_pow_eq_pow_mod_two m, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]

/-- The cyclic generator rotates the resultants and contributes the sign
from moving the first degree-`m` characteristic polynomial to the end. -/
theorem cyclicResultantProduct_sigma (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E) :
    σ (cyclicResultantProduct σ d γ) = (-1) ^ (m * (d - 1)) * cyclicResultantProduct σ d γ := by
  cases d with
  | zero => exact (Nat.not_lt_zero _ hσ.pos).elim
  | succ d =>
    rw [cyclicResultantProduct_eq_upperProduct]
    let r : E[X] → E[X] → E := fun p q => resultant p q m m
    let a : Fin (d + 1) → E[X] := fun i => conjugateCharpoly σ γ i
    have hmap : σ (upperProduct r a) = upperProduct r (a ∘ finRotate (d + 1)) := by
      unfold upperProduct
      simp only [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [hij, ite_true, r, Function.comp_apply]
        calc
          σ (resultant (a i) (a j) m m) =
              resultant ((a i).map (σ : E →+* E)) ((a j).map (σ : E →+* E)) m m :=
            (resultant_map_map (a i) (a j) m m (σ : E →+* E)).symm
          _ = _ := congrArg₂ (fun p q : E[X] => resultant p q m m)
            (map_conjugateCharpoly_rotate hσ γ i) (map_conjugateCharpoly_rotate hσ γ j)
      · simp [hij]
    have hs (i : Fin d) : r (a i.succ) (a 0) = (-1 : E) ^ m * r (a 0) (a i.succ) := by
      simp only [r]
      rw [resultant_comm, neg_one_pow_square_exponent]
    change σ (upperProduct r a) = (-1) ^ (m * d) * upperProduct r a
    rw [hmap, upperProduct_rotate r a _ hs, ← pow_mul]

/-- The resultant product is nonzero at a regular restricted matrix. -/
theorem cyclicResultantProduct_ne_zero (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (γ : regularRestrictionLocus (m := m) b) :
    cyclicResultantProduct σ d γ.val ≠ 0 := by
  let p : Fin d → E[X] := fun i => conjugateCharpoly σ γ.val i
  have hsep : ((restrictionMatrixAlgHom b m γ.val.val).charpoly.map (algebraMap F E)).Separable :=
    (show (restrictionMatrixAlgHom b m γ.val.val).charpoly.Separable from γ.property).map
  rw [charpoly_restrictionMatrixAlgHom hσ] at hsep
  change (∏ i, p i).Separable at hsep
  have hcop {i j : Fin d} (hij : i ≠ j) : IsCoprime (p i) (p j) := by
    have hd := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ p (Finset.subset_univ _)
    rw [Finset.prod_pair hij] at hd
    exact (hsep.of_dvd hd).isCoprime
  rw [cyclicResultantProduct]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact resultant_ne_zero (p i) (p j) (hcop (ne_of_lt (Finset.mem_Ioi.mp hj)))

private theorem exists_transferFactorUnit (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E)
    {e₀ : E} (he : e₀ ≠ 0) (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (γ : regularRestrictionLocus (m := m) b) :
    ∃ t : Fˣ, algebraMap F E (t : F) = e₀ * cyclicResultantProduct σ d γ.val := by
  let r := cyclicResultantProduct σ d γ.val
  have hr : r ≠ 0 := cyclicResultantProduct_ne_zero hσ b γ
  have hsq : ((-1 : E) ^ (m * (d - 1))) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  have hfixed : σ (e₀ * r) = e₀ * r := by
    rw [map_mul, hfix, show σ r = (-1) ^ (m * (d - 1)) * r from cyclicResultantProduct_sigma hσ γ.val]
    calc
      _ = ((-1 : E) ^ (m * (d - 1))) ^ 2 * (e₀ * r) := by ring
      _ = _ := by rw [hsq, one_mul]
  obtain ⟨a, ha⟩ := hσ.2.2.2.2 _ hfixed
  have ha₀ : a ≠ 0 := fun h => (mul_ne_zero he hr) (by simpa [h] using ha.symm)
  exact ⟨Units.mk0 a ha₀, ha⟩

/-- The base-field unit whose character value is the second transfer factor. -/
def regularInductionFactorUnit (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E)
    {e₀ : E} (he : e₀ ≠ 0) (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (γ : regularRestrictionLocus (m := m) b) : Fˣ :=
  (exists_transferFactorUnit hσ b he hfix γ).choose

@[simp]
theorem algebraMap_regularInductionFactorUnit (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) (γ : regularRestrictionLocus (m := m) b) :
    algebraMap F E (regularInductionFactorUnit hσ b he hfix γ : F) =
      e₀ * cyclicResultantProduct σ d γ.val :=
  (exists_transferFactorUnit hσ b he hfix γ).choose_spec

private theorem inductionTransferFactorTwo_eq (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) (γ : regularRestrictionLocus (m := m) b) :
    inductionTransferFactorTwo κ σ d e₀ γ.val = (κ (regularInductionFactorUnit hσ b he hfix γ) : ℂ) := by
  rw [inductionTransferFactorTwo, dite_eq_left (exists_transferFactorUnit hσ b he hfix γ)]
  rfl

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [FiniteDimensional F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem continuous_cyclicResultantProduct (σ : E ≃ₐ[F] E) :
    Continuous (cyclicResultantProduct (m := m) σ d) := by
  rw [show cyclicResultantProduct (m := m) σ d = fun γ =>
      upperProduct (fun p q : E[X] => resultant p q m m)
        (fun i : Fin d => conjugateCharpoly σ γ i) from
      funext (cyclicResultantProduct_eq_upperProduct σ)]
  unfold upperProduct
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  by_cases hij : i < j
  · simp only [hij, ite_true]
    apply TwistedLocalDescent.continuous_resultant
    · intro k
      exact (TwistedLocalDescent.continuous_charpoly_coeff (E := E) m k).comp
        (continuous_entrywiseAut (σ ^ (i : ℕ)) m)
    · intro k
      exact (TwistedLocalDescent.continuous_charpoly_coeff (E := E) m k).comp
        (continuous_entrywiseAut (σ ^ (j : ℕ)) m)
  · simpa only [ite_eq_right hij] using
      (continuous_const : Continuous (fun _ : GeneralLinear m E => (1 : E)))

/-- The descended unit varies continuously on the regular restriction locus. -/
theorem continuous_regularInductionFactorUnit (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    Continuous (regularInductionFactorUnit hσ b he hfix) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := (finiteAlgebraTopology F E).1
  let f := Algebra.linearMap F E
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have hleft : Function.LeftInverse g f := LinearMap.congr_fun hg
  have hEmb : IsEmbedding (fun t : Fˣ => algebraMap F E (t : F)) :=
    (hleft.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap g)
      (IsModuleTopology.continuous_of_linearMap f)).isEmbedding.comp Units.isEmbedding_val₀
  apply hEmb.continuous_iff.mpr
  change Continuous (fun γ : regularRestrictionLocus (m := m) b =>
    algebraMap F E (regularInductionFactorUnit hσ b he hfix γ : F))
  simp only [algebraMap_regularInductionFactorUnit]
  exact continuous_const.mul (continuous_cyclicResultantProduct σ |>.comp continuous_subtype_val)

omit [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
/-- The character of the norm quotient is locally constant on the base units. -/
theorem locallyConstant_cyclicInductionCharacter [CharZero F] (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) :
    IsLocallyConstant (fun x => (κ x : ℂ)) := by
  let χ := Circle.toUnits.comp κ
  have hker : χ.ker = κ.ker := by
    ext x
    change Circle.toUnits (κ x) = 1 ↔ κ x = 1
    constructor
    · intro h
      exact Circle.coe_injective (congrArg Units.val h)
    · intro h
      rw [h, map_one]
  apply ParabolicConstantTerm.isLocallyConstant_of_isOpen_ker χ
  rw [hker, hκ]
  exact isOpen_normUnitsRange (Module.finrank_pos (R := F) (M := E)).ne'

open scoped WithZeroTopology in
private theorem locallyConstant_abs_comp {X : Type*} [TopologicalSpace X] {g : X → F}
    (hg : Continuous g) (hne : ∀ x, g x ≠ 0) :
    IsLocallyConstant (fun x => LocalField.residueNormalizedAbsoluteValue F (g x)) := by
  let v := ValuativeRel.valuation F
  have hv : Continuous (fun x => v (g x)) := IsValuativeTopology.continuous_valuation.comp hg
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hv₀ : v (g x) ≠ 0 := v.ne_zero_iff.mpr (hne x)
  filter_upwards [(hv.tendsto x).eventually
    (WithZeroTopology.singleton_mem_nhds_of_ne_zero hv₀)] with y hy
  have hval : FML.normalizedMultiplicativeValuation F (g y) =
      FML.normalizedMultiplicativeValuation F (g x) :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) hy
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F (hne y),
    LocalField.residueNormalizedAbsoluteValue_of_ne_zero F (hne x), hval]

private theorem weylDiscriminant_ne_zero_of_regular {K : Type*} [Field K] {n : ℕ}
    {z : GeneralLinear n K} (hz : IsRegularSemisimple z) : weylDiscriminant z ≠ 0 := by
  have h := det_ordinaryWeylDifferential z hz
  exact h.2 ▸ h.1.ne_zero

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
private theorem norm_weylDiscriminant_ne_zero (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (γ : regularRestrictionLocus (m := m) b) :
    Algebra.norm F (weylDiscriminant γ.val) ≠ 0 :=
  Algebra.norm_ne_zero_iff.mpr (weylDiscriminant_ne_zero_of_regular
    (isRegularSemisimple_of_restrictionEmbedding hσ b γ.property))

/-- Both factors are locally constant on the regular restriction locus. -/
theorem locallyConstant_inductionTransferFactor [CharZero F] (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    IsLocallyConstant (fun γ : regularRestrictionLocus (m := m) b =>
      inductionTransferFactor b κ σ e₀ γ.val) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := (finiteAlgebraTopology F E).1
  have hF : IsLocallyConstant (fun γ : regularRestrictionLocus (m := m) b =>
      LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (restrictionEmbedding b m γ.val))) :=
    locallyConstant_abs_comp (continuous_weylDiscriminant.comp
      ((isClosedEmbedding_restrictionEmbedding b).continuous.comp continuous_subtype_val))
      (fun γ => weylDiscriminant_ne_zero_of_regular γ.property)
  have hE : IsLocallyConstant (fun γ : regularRestrictionLocus (m := m) b =>
      LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F (weylDiscriminant γ.val))) :=
    locallyConstant_abs_comp (continuous_algebraNorm_of_isModuleTopology.comp
      (continuous_weylDiscriminant.comp continuous_subtype_val))
      (norm_weylDiscriminant_ne_zero hσ b)
  have h1 : IsLocallyConstant (fun γ : regularRestrictionLocus (m := m) b =>
      (inductionTransferFactorOne b γ.val : ℂ)) :=
    (hF.comp₂ hE (fun x y => Real.sqrt x / Real.sqrt y)).comp Complex.ofReal
  have h2 : IsLocallyConstant (fun γ : regularRestrictionLocus (m := m) b =>
      inductionTransferFactorTwo κ σ d e₀ γ.val) := by
    simp_rw [inductionTransferFactorTwo_eq hσ b κ he hfix]
    exact (locallyConstant_cyclicInductionCharacter κ hκ).comp_continuous
      (continuous_regularInductionFactorUnit hσ b he hfix)
  exact h1.mul h2

omit [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
/-- The transfer factor is nonzero throughout the regular restriction locus. -/
theorem inductionTransferFactor_ne_zero (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) {e₀ : E} (he : e₀ ≠ 0)
    (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) (γ : regularRestrictionLocus (m := m) b) :
    inductionTransferFactor b κ σ e₀ γ.val ≠ 0 := by
  rw [inductionTransferFactor, inductionTransferFactorTwo_eq hσ b κ he hfix]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (Circle.coe_ne_zero _)
  apply div_ne_zero
  · exact (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
      (weylDiscriminant_ne_zero_of_regular γ.property))).ne'
  · exact (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
      (norm_weylDiscriminant_ne_zero hσ b γ))).ne'

private theorem weylDiscriminant_inv_conj {K : Type*} [Field K] {n : ℕ}
    (a z : GeneralLinear n K) :
    weylDiscriminant (a⁻¹ * z * a) = weylDiscriminant z := by
  simpa only [inv_inv] using weylDiscriminant_conj a⁻¹ z

omit [FiniteDimensional F E] [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
/-- The transfer factor is invariant under conjugation in the extension group. -/
theorem inductionTransferFactor_conj (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (σ : E ≃ₐ[F] E) (e₀ : E) (γ x : GeneralLinear m E) :
    inductionTransferFactor b κ σ e₀ (x⁻¹ * γ * x) = inductionTransferFactor b κ σ e₀ γ := by
  have hpoly (i : ℕ) :
      conjugateCharpoly σ (x⁻¹ * γ * x) i = conjugateCharpoly σ γ i := by
    rw [conjugateCharpoly_eq, conjugateCharpoly_eq]
    congr 1
    simpa only [Units.val_mul, Matrix.coe_units_inv] using Matrix.charpoly_units_conj' x γ.val
  have hprod : cyclicResultantProduct σ d (x⁻¹ * γ * x) = cyclicResultantProduct σ d γ := by
    rw [cyclicResultantProduct_eq_upperProduct σ (x⁻¹ * γ * x),
      cyclicResultantProduct_eq_upperProduct σ γ]
    exact congrArg (upperProduct (fun p q : E[X] => resultant p q m m))
      (funext fun i : Fin d => hpoly i)
  have htwo : inductionTransferFactorTwo κ σ d e₀ (x⁻¹ * γ * x) =
      inductionTransferFactorTwo κ σ d e₀ γ := by
    classical
    let c (y : E) : ℂ :=
      if h : ∃ t : Fˣ, algebraMap F E (t : F) = e₀ * y then (κ h.choose : ℂ) else 0
    exact congrArg c hprod
  simp only [inductionTransferFactor, inductionTransferFactorOne, htwo,
    map_mul, map_inv, weylDiscriminant_inv_conj]

end Topology

end Langlands.BaseChange
