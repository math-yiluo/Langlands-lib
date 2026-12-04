import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceStatement

/-! # Convergence of the standard genuine intertwining integrals -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection permutationInversionCount)
open GeneralLinear.Iwasawa (torus diagonalUnits)
open GeneralLinear.PositiveSpherical (rootValue lt_of_succ)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal coroot of the root `(i, j)` at `π` is the diagonal power of `π` with exponent
`e_i - e_j`. -/
theorem kpRootDiagonal_eq_zpow {i j : Fin (m + 1)} (hij : i ≠ j) (π : Fˣ) :
    kpRootDiagonal i j π = fun a => π ^ (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ) a := by
  funext a
  rw [kpRootDiagonal_apply hij]
  by_cases hi : a = i
  · subst hi
    simp [hij]
  · by_cases hj : a = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The convergence condition in terms of the `n`-th power absolute value: for every root `(i, j)`
inverted by `w`, the `n`-th power absolute value at a lift of the diagonal coroot at `π` is
below one. -/
def PowerRootCondition (π : Fˣ) (w : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∀ i j : Fin (m + 1), i < j → w j < w i →
    P.powerAbs hn (torusLift σ π (Pi.single i 1 - Pi.single j 1)) < 1

/-- The norm of the root power character of Kazhdan–Patterson is the `n`-th power of the `n`-th
power absolute value at a lift of the diagonal coroot. -/
theorem norm_kpRootPowerCharacter (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {i j : Fin (m + 1)} (hij : i ≠ j) (π : Fˣ) :
    ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j π : ℂ)‖₊ =
      (P.powerAbs hn (torusLift σ π (Pi.single i 1 - Pi.single j 1)) : ℝ≥0) ^ n := by
  let l := torusLift σ π (Pi.single i 1 - Pi.single j 1)
  let s := kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i j π)
  let s' : P.subgroup := ⟨s.val, P.maximal.center_le s.property⟩
  have hproj : projection σ (P.torusPow l : leviPreimage (BlockShape.singletons (m + 1)) σ).val =
      projection σ ((s' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) := by
    change projection σ (l.val ^ n) = projection σ (sectionMap σ (diagonalUnits (kpRootDiagonal i j π ^ n)))
    rw [map_pow, NormalizedTwoCocycle.Extension.projection_sectionMap, projection_torusLift,
      kpRootDiagonal_eq_zpow hij, map_pow]
    rfl
  let c' : P.subgroup := (P.torusPow l)⁻¹ * s'
  have hc' : (c' : leviPreimage (BlockShape.singletons (m + 1)) σ).val ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker]
    change projection σ ((P.torusPow l : leviPreimage (BlockShape.singletons (m + 1)) σ).val⁻¹ *
      ((s' : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension)) = 1
    rw [map_mul, map_inv, hproj, inv_mul_cancel]
  have hs : s' = P.torusPow l * c' := (mul_inv_cancel_left _ _).symm
  have hω : (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j π : ℂ) =
      (P.character s' : ℂ) := rfl
  rw [hω, hs, map_mul, Units.val_mul, nnnorm_mul, P.nnnorm_character_of_mem_ker hn c' hc', mul_one,
    powerAbs_val, ← NNReal.rpow_natCast, ← NNReal.rpow_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_zero_of_cast_ne_zero hn)), NNReal.rpow_one]

/-- The root condition of Kazhdan–Patterson for `w` implies the power root condition. -/
theorem powerRootCondition_of_norm (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {π : Fˣ} {w : Equiv.Perm (Fin (m + 1))}
    (h : ∀ i j : Fin (m + 1), i < j → w j < w i →
      ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j π : ℂ)‖ < 1) :
    P.PowerRootCondition hn π w := by
  intro i j hij hwij
  have h1 := h i j hij hwij
  rw [← coe_nnnorm, P.norm_kpRootPowerCharacter hn H c hA hσ hij.ne π] at h1
  have h2 : (P.powerAbs hn (torusLift σ π (Pi.single i 1 - Pi.single j 1)) : ℝ≥0) < 1 :=
    (pow_lt_one_iff_of_nonneg zero_le (ne_zero_of_cast_ne_zero hn)).mp
      (by exact_mod_cast h1)
  exact Units.val_lt_val.mp (by rwa [Units.val_one])

/-- The power root condition passes from `w s` to `w` for the Weyl pullback by a lift of the
simple reflection `s`, when `s` is a descent of `w s`. -/
theorem powerRootCondition_weylTwist {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)
    {w : Equiv.Perm (Fin (m + 1))}
    (hdesc : (w * simpleReflection k k') k' < (w * simpleReflection k k') k) {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) {π : Fˣ}
    (hP : P.PowerRootCondition hn π (w * simpleReflection k k')) :
    (P.weylTwist hg).PowerRootCondition hn π w := by
  intro i j hij hwij
  have hne : ¬(i = k ∧ j = k') := by
    rintro ⟨rfl, rfl⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at hdesc
    exact lt_asymm hdesc hwij
  have hproj : projection σ (torusPermutationConj σ hg
      (torusLift σ π (Pi.single i 1 - Pi.single j 1))).val =
      projection σ (torusLift σ π (Pi.single (simpleReflection k k' i) 1 -
        Pi.single (simpleReflection k k' j) 1)).val := by
    change projection σ (g⁻¹ * (torusLift σ π (Pi.single i 1 - Pi.single j 1)).val * g) = _
    rw [map_mul, map_mul, map_inv, hg, projection_torusLift, projection_torusLift,
      GeneralLinear.PositiveSpherical.permutation_inv_conj_torus,
      single_sub_single_comp_simpleReflection]
  rw [P.powerAbs_weylTwist hn hg, P.powerAbs_eq_of_projection_eq hn hproj]
  have hss : ∀ a, simpleReflection k k' (simpleReflection k k' a) = a := fun a =>
    Equiv.swap_apply_self k k' a
  refine hP _ _ (GeneralLinear.PositiveSpherical.lt_of_simpleReflection_lt hk hij hne) ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hss, hss]
  exact hwij

end KPPrincipalSeriesCharacter

include hn in
/-- The coordinate measure is a Haar measure with the specified mass on the integral points. -/
theorem isKPIntertwiningHaarMeasure_kpInversionMeasure {w : Equiv.Perm (Fin (m + 1))}
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F w)
    (μF : @Measure F (borel F)) (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure) :
    IsKPIntertwiningHaarMeasure σ D hn μF w g (kpInversionMeasure D hn hg μF) := by
  let : MeasurableSpace F := borel F
  let : μF.IsAddHaarMeasure := hF
  obtain ⟨μ, hμ⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hF w g
  rw [← eq_kpInversionMeasure hg μF μ hμ]
  exact hμ

/-- Under the power root condition, the standard integral with the coordinate measure converges
absolutely and is realized by an intertwiner. The proof is by induction on the length: a descent
`w = (w s) s` splits the integral into the integral of a simple reflection and that of `w s`,
which compose by length additivity. -/
theorem exists_hasKPIntertwiningIntegral_coordinate (μF : @Measure F (borel F))
    (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure) {π : Fˣ}
    (hπ : FML.ord F (π : F) = 1) :
    ∀ (N : ℕ) (w : Equiv.Perm (Fin (m + 1))), permutationInversionCount (m + 1) w = N →
      ∀ (P : KPPrincipalSeriesCharacter σ D ε) (g : σ.Extension)
        (hg : projection σ g = permutation (m + 1) F w),
        P.PowerRootCondition hn π w →
          ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
            HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro w hN P g hg hP
    by_cases hw : w = 1
    · subst hw
      exact P.exists_hasKPIntertwiningIntegral_one hn hg μF
    · obtain ⟨k, k', hk, hdesc⟩ := GeneralLinear.PositiveSpherical.exists_descent hw
      obtain ⟨w₁, rfl⟩ : ∃ w₁, w = w₁ * simpleReflection k k' :=
        ⟨w * simpleReflection k k', by
          rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one]⟩
      have h1 := GeneralLinear.permutationInversionCount_mul_simpleReflection hk hdesc
      rw [mul_assoc, GeneralLinear.PositiveSpherical.simpleReflection_mul_self, mul_one] at h1
      have hlt : permutationInversionCount (m + 1) w₁ < N := by omega
      have hlen : permutationInversionCount (m + 1) (w₁ * simpleReflection k k') =
          permutationInversionCount (m + 1) w₁ +
            permutationInversionCount (m + 1) (simpleReflection k k') := by
        rw [GeneralLinear.permutationInversionCount_simpleReflection hk]
        omega
      obtain ⟨g₂, h₂⟩ := projection_surjective σ (permutation (m + 1) F (simpleReflection k k'))
      obtain ⟨g₁, rfl⟩ : ∃ g₁, g = g₁ * g₂ := ⟨g * g₂⁻¹, by group⟩
      have h₁ : projection σ g₁ = permutation (m + 1) F w₁ := by
        have he : projection σ g₁ = projection σ (g₁ * g₂) * (projection σ g₂)⁻¹ := by
          rw [map_mul, mul_inv_cancel_right]
        rw [he, hg, h₂, map_mul, mul_inv_cancel_right]
      have hroot : rootValue F (P.exponentCharacter hn π) k k' < 1 := by
        rw [P.rootValue_exponentCharacter_simple hn hk hπ]
        exact hP k k' (lt_of_succ hk) hdesc
      obtain ⟨I₂, H₂⟩ := P.exists_hasKPIntertwiningIntegral_simple hn hk h₂ μF hF hπ hroot
      obtain ⟨I₁, H₁⟩ := ih _ hlt w₁ rfl (P.weylTwist h₂) g₁ h₁
        (P.powerRootCondition_weylTwist hn hk hdesc h₂ hP)
      exact ⟨_, hasKPIntertwiningIntegral_comp_succ hn P h₁ h₂ hg hlen μF hF
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₁ μF hF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₂ μF hF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF hF) I₂ I₁ H₂ H₁⟩

end Local

/-- Convergence and realization of the standard integrals on covers of `GL_{m+1}` with the
specified torus formula, for every Haar measure. -/
theorem kpIntertwiningConvergenceAtCover {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) :
    KPIntertwiningConvergenceAtCover σ H c hn hA hσ := by
  intro D ε P w g hg π hπ hroot U μ hμ
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hF : (Measure.addHaar : Measure F).IsAddHaarMeasure := inferInstance
  have hP := P.powerRootCondition_of_norm hn H c hA hσ hroot
  obtain ⟨I, HI⟩ := exists_hasKPIntertwiningIntegral_coordinate hn Measure.addHaar hF hπ _ w rfl
    P g hg hP
  obtain ⟨c', -, hc', rfl⟩ := exists_eq_smul_kpInversionMeasure hg Measure.addHaar μ hμ
  exact P.exists_hasKPIntertwiningIntegral_smul hn HI hc'

/-- Kazhdan–Patterson, Proposition I.2.3(b), first sentence: under the root condition, the
standard intertwining integral converges absolutely on every vector and realizes an intertwiner
into the principal series of the Weyl pullback, for every Haar measure. -/
theorem kpIntertwiningConvergence : KPIntertwiningConvergenceStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H _ c hc ψ _ hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  intro hA σ hσ
  exact kpIntertwiningConvergenceAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
