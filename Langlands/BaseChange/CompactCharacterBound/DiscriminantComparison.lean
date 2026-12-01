import Langlands.BaseChange.CompactCharacterBound.CentralizerRank
import Langlands.BaseChange.CompactCharacterBound.DeterminantBound
import Langlands.BaseChange.CompactCharacterBound.ExponentialFactorization
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability

/-! # The Weyl discriminant near a semisimple element -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open _root_.Polynomial Module HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

section Algebra

variable (F : Type*) {A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The endomorphism `Y ↦ g Y g⁻¹ - Y` of `A`, for a unit `g`. -/
def conjugationSubOne (g : Aˣ) : Module.End F A :=
  (LinearMap.mulLeft F (g : A)).comp (LinearMap.mulRight F ((g⁻¹ : Aˣ) : A)) - LinearMap.id

@[simp]
theorem conjugationSubOne_apply (g : Aˣ) (Y : A) :
    conjugationSubOne F g Y = g * Y * ((g⁻¹ : Aˣ) : A) - Y := by
  simp [conjugationSubOne, mul_assoc]

variable {F}

/-- In a degree `k` not exceeding the multiplicity of the root `0` of `P`, the coefficient of
`P Q` is the coefficient of `P` times the constant term of `Q`. -/
theorem coeff_mul_of_le_natTrailingDegree {K : Type*} [Semiring K] {P Q : K[X]} {k : ℕ}
    (h : k ≤ P.natTrailingDegree) : (P * Q).coeff k = P.coeff k * Q.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (k, 0)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext (by simpa using hij) rfl)
    rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega : i < P.natTrailingDegree), zero_mul]
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) h'

variable [FiniteDimensional F A]

/-- **The discriminant of `Ad(v s) - 1`, algebraic form.** Let `α` be conjugation by a unit
`s`, semisimple, and let `v ∈ A^α` be a unit of `A^α` with inverse `w`. For `g = v s`, the
coefficient of `t^ℓ` (`ℓ` the rank of `A`) in `det(t - (Ad g - 1))` is the coefficient of `t^ℓ`
in `det(t - ad(v - 1))` on `A^α`, times the determinant of right multiplication by `w` on an
invariant subspace of `A^α`, times the constant term of the characteristic polynomial of
`Ad g - 1` on the complement `(1 - α) A`. -/
theorem conjugationSubOne_charpoly_coeff [Infinite F] (s : Aˣ) (α : A ≃ₐ[F] A)
    (hα : ∀ X, α X = (s : A) * X * ((s⁻¹ : Aˣ) : A))
    (hss : Module.End.IsSemisimple α.toLinearMap) (v w : adjointFixedAlgebra α)
    (hvw : v * w = 1) (hwv : w * v = 1) (g : Aˣ) (hg : (g : A) = v * s) :
    ∃ (R : Submodule F (adjointFixedAlgebra α))
      (hR : ∀ Y ∈ R, LinearMap.mulRight F w Y ∈ R)
      (hq : ∀ Y ∈ LinearMap.range (LinearMap.id - α.toLinearMap),
        conjugationSubOne F g Y ∈ LinearMap.range (LinearMap.id - α.toLinearMap)),
      (conjugationSubOne F g).charpoly.coeff (lieAlgebraRank F A) =
        (adjointEndomorphism F (v - 1)).charpoly.coeff (lieAlgebraRank F A) *
          LinearMap.det ((LinearMap.mulRight F w).restrict hR) *
            ((conjugationSubOne F g).restrict hq).charpoly.coeff 0 := by
  have hc := isCompl_adjointFixedAlgebra_range α hss
  have hvw' : (v : A) * w = 1 := congrArg Subtype.val hvw
  have hwv' : (w : A) * v = 1 := congrArg Subtype.val hwv
  have hv : α v = v := v.prop
  have hw : α w = w := w.prop
  have hginv : ((g⁻¹ : Aˣ) : A) = ((s⁻¹ : Aˣ) : A) * w := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hg, mul_assoc, ← mul_assoc (s : A), Units.mul_inv, one_mul, hvw']
  have hT (Y : A) : conjugationSubOne F g Y = v * α Y * w - Y := by
    rw [conjugationSubOne_apply, hginv, hg, hα]
    simp only [mul_assoc]
  have hTα (Y : A) : α (conjugationSubOne F g Y) = conjugationSubOne F g (α Y) := by
    rw [hT, hT, map_sub, map_mul, map_mul, hv, hw]
  have hTm : ∀ Y ∈ (adjointFixedAlgebra α).toSubmodule,
      conjugationSubOne F g Y ∈ (adjointFixedAlgebra α).toSubmodule := by
    intro Y hY
    change α Y = Y at hY
    change α (conjugationSubOne F g Y) = conjugationSubOne F g Y
    rw [hTα, hY]
  have hq : ∀ Y ∈ LinearMap.range (LinearMap.id - α.toLinearMap),
      conjugationSubOne F g Y ∈ LinearMap.range (LinearMap.id - α.toLinearMap) := by
    rintro Y ⟨W, rfl⟩
    refine ⟨conjugationSubOne F g W, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply, map_sub, hTα]
  have hsplit := charpoly_eq_mul_restrict hc (conjugationSubOne F g) hTm hq
  let a : Module.End F (adjointFixedAlgebra α) := adjointEndomorphism F (v - 1)
  let Φ : Module.End F (adjointFixedAlgebra α) := LinearMap.mulRight F w
  have hcomm : Commute a Φ := by
    show a * Φ = Φ * a
    refine LinearMap.ext fun Y => Subtype.ext ?_
    have h1 : (Y : A) * w * v = Y := by rw [mul_assoc, hwv', mul_one]
    have h2 : (Y : A) * v * w = Y := by rw [mul_assoc, hvw', mul_one]
    change ((v - 1 : adjointFixedAlgebra α) : A) * (Y * w) - Y * w * ((v - 1 : adjointFixedAlgebra α) : A) =
      (((v - 1 : adjointFixedAlgebra α) : A) * Y - Y * ((v - 1 : adjointFixedAlgebra α) : A)) * w
    push_cast
    simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, h1, h2]
  have hres : (conjugationSubOne F g).restrict hTm = a * Φ := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    have hY : α Y = Y := Y.prop
    have h1 : (Y : A) * w * v = Y := by rw [mul_assoc, hwv', mul_one]
    change conjugationSubOne F g Y = ((v - 1 : adjointFixedAlgebra α) : A) * (Y * w) -
      Y * w * ((v - 1 : adjointFixedAlgebra α) : A)
    rw [hT, hY]
    push_cast
    rw [sub_mul, mul_sub, one_mul, mul_one, h1, ← mul_assoc]
    abel
  obtain ⟨R, hR, htr, hcoeff⟩ := charpoly_mul_coeff_of_commute a Φ hcomm
  refine ⟨R, hR, hq, ?_⟩
  have hk : lieAlgebraRank F A ≤ a.charpoly.natTrailingDegree :=
    lieAlgebraRank_le_natTrailingDegree_charpoly_fixed s α hα hss (v - 1)
  rw [hsplit, hres, coeff_mul_of_le_natTrailingDegree (hk.trans htr), hcoeff _ hk]

end Algebra

section Normed

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The discriminant of `Ad(v s) - 1`, bound.** In the situation of
`conjugationSubOne_charpoly_coeff`, for `v` and its inverse `w` of norm at most `K`, the
normalized absolute value of the coefficient of `t^ℓ` in `det(t - (Ad(v s) - 1))` is at most a
constant (depending on `K` and `s`) times that of the coefficient of `t^ℓ` in
`det(t - ad(v - 1))` on `A^α`. -/
theorem exists_conjugationSubOne_coeff_le [Infinite F] :
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ {A : Type*} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] (s : Aˣ)
      (α : A ≃ₐ[F] A), (∀ X, α X = (s : A) * X * ((s⁻¹ : Aˣ) : A)) →
      Module.End.IsSemisimple α.toLinearMap → ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ v w : adjointFixedAlgebra α, v * w = 1 → w * v = 1 → ‖v‖ ≤ K → ‖w‖ ≤ K →
          ∀ g : Aˣ, (g : A) = v * s →
            LocalField.residueNormalizedAbsoluteValue F
                ((conjugationSubOne F g).charpoly.coeff (lieAlgebraRank F A)) ≤
              C * LocalField.residueNormalizedAbsoluteValue F
                ((adjointEndomorphism F (v - 1)).charpoly.coeff (lieAlgebraRank F A)) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro A _ _ _ s α hα hss K
  let ab := LocalField.residueNormalizedAbsoluteValue F
  obtain ⟨c₁, hc₁⟩ := NormedField.exists_lt_norm F (max K 0)
  obtain ⟨c₂, hc₂⟩ := NormedField.exists_lt_norm F
    (max K 0 * max K 0 * ‖(s : A)‖ * ‖((s⁻¹ : Aˣ) : A)‖ + 1)
  have hc₁0 : c₁ ≠ 0 := norm_pos_iff.mp ((le_max_right K 0).trans_lt hc₁)
  have hc₂0 : c₂ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hc₂)
  let D := finrank F A
  let M₁ := max 1 (ab c₁) ^ D
  let M₂ := max 1 (ab c₂) ^ D
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, ?_⟩
  intro v w hvw hwv hv hw g hg
  obtain ⟨R, hR, hq, heq⟩ := conjugationSubOne_charpoly_coeff s α hα hss v w hvw hwv g hg
  have hvw' : (v : A) * w = 1 := congrArg Subtype.val hvw
  have hginv : ((g⁻¹ : Aˣ) : A) = ((s⁻¹ : Aˣ) : A) * w := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hg, mul_assoc, ← mul_assoc (s : A), Units.mul_inv, one_mul, hvw']
  have hK : 0 ≤ max K 0 := le_max_right _ _
  have hv' : ‖(v : A)‖ ≤ max K 0 := hv.trans (le_max_left _ _)
  have hw' : ‖(w : A)‖ ≤ max K 0 := hw.trans (le_max_left _ _)
  have hSA : finrank F (adjointFixedAlgebra α) ≤ D :=
    Submodule.finrank_le (adjointFixedAlgebra α).toSubmodule
  have h1 : ab (LinearMap.det ((LinearMap.mulRight F w).restrict hR)) ≤ M₁ := by
    refine residueNormalizedAbsoluteValue_det_le_max (F := F) _ c₁ D hc₁0
      ((Submodule.finrank_le R).trans hSA) ?_
    intro Y
    change ‖((Y : adjointFixedAlgebra α) : A) * w‖ ≤ ‖c₁‖ * ‖((Y : adjointFixedAlgebra α) : A)‖
    calc ‖((Y : adjointFixedAlgebra α) : A) * w‖
        ≤ ‖((Y : adjointFixedAlgebra α) : A)‖ * ‖(w : A)‖ := norm_mul_le _ _
      _ ≤ ‖((Y : adjointFixedAlgebra α) : A)‖ * ‖c₁‖ := by
          gcongr
          exact hw'.trans hc₁.le
      _ = _ := mul_comm _ _
  have h2 : ab (((conjugationSubOne F g).restrict hq).charpoly.coeff 0) ≤ M₂ := by
    rw [charpoly_coeff_zero_eq_sign_det, map_mul, map_pow, AbsoluteValue.map_neg,
      AbsoluteValue.map_one, one_pow, one_mul]
    refine residueNormalizedAbsoluteValue_det_le_max (F := F) _ c₂ D hc₂0
      (Submodule.finrank_le _) ?_
    intro Y
    change ‖conjugationSubOne F g (Y : A)‖ ≤ ‖c₂‖ * ‖(Y : A)‖
    rw [conjugationSubOne_apply, hginv, hg]
    calc ‖(v : A) * s * Y * (((s⁻¹ : Aˣ) : A) * w) - Y‖
        ≤ ‖(v : A) * s * Y * (((s⁻¹ : Aˣ) : A) * w)‖ + ‖(Y : A)‖ := norm_sub_le _ _
      _ ≤ ‖(v : A)‖ * ‖(s : A)‖ * ‖(Y : A)‖ * (‖((s⁻¹ : Aˣ) : A)‖ * ‖(w : A)‖) + ‖(Y : A)‖ := by
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          · refine (norm_mul_le _ _).trans ?_
            gcongr
            exact norm_mul_le _ _
          · exact norm_mul_le _ _
      _ ≤ max K 0 * ‖(s : A)‖ * ‖(Y : A)‖ * (‖((s⁻¹ : Aˣ) : A)‖ * max K 0) + ‖(Y : A)‖ := by
          gcongr
      _ = (max K 0 * max K 0 * ‖(s : A)‖ * ‖((s⁻¹ : Aˣ) : A)‖ + 1) * ‖(Y : A)‖ := by ring
      _ ≤ ‖c₂‖ * ‖(Y : A)‖ := by gcongr
  rw [heq, map_mul, map_mul]
  have ha0 := ab.nonneg ((adjointEndomorphism F (v - 1)).charpoly.coeff (lieAlgebraRank F A))
  calc ab ((adjointEndomorphism F (v - 1)).charpoly.coeff (lieAlgebraRank F A)) *
        ab (LinearMap.det ((LinearMap.mulRight F w).restrict hR)) *
        ab (((conjugationSubOne F g).restrict hq).charpoly.coeff 0)
      ≤ ab ((adjointEndomorphism F (v - 1)).charpoly.coeff (lieAlgebraRank F A)) * M₁ * M₂ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 ha0) h2 (ab.nonneg _) (mul_nonneg ha0 hM₁)
    _ = M₁ * M₂ * ab ((adjointEndomorphism F (v - 1)).charpoly.coeff (lieAlgebraRank F A)) := by
        ring

end Normed

section GeneralLinear

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- `ad (X - 1) = ad X`. -/
theorem adjointEndomorphism_sub_one {A : Type*} [Ring A] [Algebra F A] (X : A) :
    adjointEndomorphism F (X - 1) = adjointEndomorphism F X := by
  ext Y
  simp [sub_mul, mul_sub]

/-- **Discriminant comparison near a semisimple element of `GL_n`.** Let `s ∈ GL_n(F)` with
semisimple conjugation action `α`, and let `S = M_n(F)^α` be the centralizer of `s`. There are a
neighbourhood `V` of `0` in `S` and a constant `C` such that every `g = exp(Z) s` with `Z ∈ V`
satisfies `|D(g)|_F ≤ C |η_S(Z)|_F`, where `D` is the Weyl discriminant of `GL_n` and `η_S` is
Harish-Chandra's discriminant of the Lie algebra `S`. -/
theorem exists_weylDiscriminant_exp_le (s : GeneralLinear n F)
    (α : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (hα : ∀ X, α X = s.val * X * s⁻¹.val) (hss : Module.End.IsSemisimple α.toLinearMap) :
    haveI : IsTopologicalRing (adjointFixedAlgebra α) :=
      IsTopologicalSemiring.toIsTopologicalRing inferInstance
    ∃ V ∈ 𝓝 (0 : adjointFixedAlgebra α), ∃ C : ℝ, ∀ Z ∈ V, ∀ g : GeneralLinear n F,
      g.val = (NormedSpace.exp Z : adjointFixedAlgebra α).val * s.val →
        LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g) ≤
          C * LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : NormedRing (Matrix (Fin n) (Fin n) F) := finiteAlgebraNormedRing F _
  let : NormedAlgebra F (Matrix (Fin n) (Fin n) F) := finiteAlgebraNormedAlgebra F _
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) := finiteAlgebraNormedRing_ultrametric F _
  let : CompleteSpace (Matrix (Fin n) (Fin n) F) := FiniteDimensional.complete F _
  let : IsUltrametricDist (adjointFixedAlgebra α) :=
    IsUltrametricDist.subtype (fun x : Matrix (Fin n) (Fin n) F => x ∈ adjointFixedAlgebra α)
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : ProperSpace (adjointFixedAlgebra α) := FiniteDimensional.proper F _
  let ab := LocalField.residueNormalizedAbsoluteValue F
  obtain ⟨ε₁, hε₁, c, hc, hfac⟩ :=
    exists_adjointEndomorphism_exp_factorization (F := F) (adjointFixedAlgebra α)
  obtain ⟨ε₂, hε₂, hexp⟩ := exists_norm_exp_le (F := F) (adjointFixedAlgebra α)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_conjugationSubOne_coeff_le (F := F) s α hα hss
    (max ‖(1 : adjointFixedAlgebra α)‖ 1)
  let M := max 1 (ab c) ^ finrank F (adjointFixedAlgebra α)
  refine ⟨Metric.ball 0 (min ε₁ ε₂), Metric.ball_mem_nhds _ (lt_min hε₁ hε₂), C₁ * M, ?_⟩
  intro Z hZ g hg
  rw [Metric.mem_ball, dist_zero_right] at hZ
  have hZ1 : ‖Z‖ < ε₁ := hZ.trans_le (min_le_left _ _)
  have hZ2 : ‖Z‖ < ε₂ := hZ.trans_le (min_le_right _ _)
  have hZ2' : ‖-Z‖ < ε₂ := by rwa [norm_neg]
  obtain ⟨hmem, hv⟩ := hexp Z hZ2
  obtain ⟨hmem', hw⟩ := hexp (-Z) hZ2'
  have hvw : NormedSpace.exp Z * NormedSpace.exp (-Z) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := F)
      (Commute.neg_right (Commute.refl Z)) hmem hmem', add_neg_cancel, NormedSpace.exp_zero]
  have hwv : NormedSpace.exp (-Z) * NormedSpace.exp Z = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := F)
      (Commute.neg_left (Commute.refl Z)) hmem' hmem, neg_add_cancel, NormedSpace.exp_zero]
  have h1 := hC₁ _ _ hvw hwv hv hw g hg
  have hD : weylDiscriminant g = (conjugationSubOne F g).charpoly.coeff
      (lieAlgebraRank F (Matrix (Fin n) (Fin n) F)) := by
    rw [lieAlgebraRank_generalLinear]
    rfl
  have h2 : ab ((adjointEndomorphism F (NormedSpace.exp Z - 1)).charpoly.coeff
      (lieAlgebraRank F (Matrix (Fin n) (Fin n) F))) ≤
        ab (adjointEta F (NormedSpace.exp Z - 1)) := by
    rcases charpoly_coeff_fixed_eq_adjointEta_or_eq_zero s α hα hss
        (NormedSpace.exp Z - 1) with h | h
    · rw [h]
    · rw [h, map_zero]
      exact ab.nonneg _
  obtain ⟨Φ, hcomm, hΦ, had⟩ := hfac Z hZ1
  obtain ⟨R, hR, -, hcoeff⟩ := charpoly_mul_coeff_of_commute (adjointEndomorphism F Z) Φ hcomm
  have h3 : adjointEta F (NormedSpace.exp Z - 1) =
      adjointEta F Z * LinearMap.det (Φ.restrict hR) := by
    rw [adjointEta, adjointEndomorphism_sub_one, had, hcoeff _ (lieAlgebraRank_le F Z)]
    rfl
  have h4 : ab (LinearMap.det (Φ.restrict hR)) ≤ M :=
    residueNormalizedAbsoluteValue_det_le_max (F := F) _ c _ hc (Submodule.finrank_le R)
      (fun Y => hΦ Y)
  rw [hD]
  calc ab ((conjugationSubOne F g).charpoly.coeff (lieAlgebraRank F (Matrix (Fin n) (Fin n) F)))
      ≤ C₁ * ab ((adjointEndomorphism F (NormedSpace.exp Z - 1)).charpoly.coeff
          (lieAlgebraRank F (Matrix (Fin n) (Fin n) F))) := h1
    _ ≤ C₁ * ab (adjointEta F (NormedSpace.exp Z - 1)) := mul_le_mul_of_nonneg_left h2 hC₁0
    _ = C₁ * (ab (adjointEta F Z) * ab (LinearMap.det (Φ.restrict hR))) := by rw [h3, map_mul]
    _ ≤ C₁ * (ab (adjointEta F Z) * M) := by
        gcongr
    _ = C₁ * M * ab (adjointEta F Z) := by ring

end GeneralLinear

end Langlands.BaseChange.CompactCharacterBound

namespace Langlands.BaseChange

open HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

universe u

/-- **Discriminant comparison near a semisimple element of `GL_n(F)`.** Let `F` be a
nonarchimedean local field of characteristic zero, `s ∈ GL_n(F)` an element whose conjugation
action `α = Ad(s)` on `M_n(F)` is semisimple, and `S = M_n(F)^α` the centralizer of `s` in
`M_n(F)` (a subalgebra, with the subspace topology). There are a neighbourhood `V` of `0` in `S`
and a real `C` such that `|D(g)|_F ≤ C |η_S(Z)|_F` whenever `Z ∈ V` and `g = exp(Z) s`. Here `D`
is the Weyl discriminant of `GL_n` (the coefficient of `t^n` in `det(t - Ad g + 1)`), `η_S` is
Harish-Chandra's discriminant of the Lie algebra `S` (the coefficient of `t^ℓ` in
`det(t - ad Z)`, `ℓ` the rank of `S`), and `|·|_F` is the normalized absolute value of `F`. -/
def WeylDiscriminantExpComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (s : GeneralLinear n F)
    (α : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F),
    (∀ X, α X = s.val * X * s⁻¹.val) → Module.End.IsSemisimple α.toLinearMap →
    haveI : IsTopologicalRing (adjointFixedAlgebra α) :=
      IsTopologicalSemiring.toIsTopologicalRing inferInstance
    ∃ V ∈ 𝓝 (0 : adjointFixedAlgebra α), ∃ C : ℝ, ∀ Z ∈ V, ∀ g : GeneralLinear n F,
      g.val = (NormedSpace.exp Z : adjointFixedAlgebra α).val * s.val →
        LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g) ≤
          C * LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)

/-- The discriminant comparison `WeylDiscriminantExpComparisonStatement` holds. -/
theorem weylDiscriminantExpComparison : WeylDiscriminantExpComparisonStatement.{u} :=
  fun F _ _ _ _ _ _ s α hα hss =>
    CompactCharacterBound.exists_weylDiscriminant_exp_le F s α hα hss

end Langlands.BaseChange
