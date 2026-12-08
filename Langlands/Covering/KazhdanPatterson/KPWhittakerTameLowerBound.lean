import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameRows
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof

/-! # The all-swaps path of a standard intertwiner on tame classes -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutationInversionCount simpleReflection)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniformizer `ϖ` as a unit. -/
local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

variable {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

section RootCondition

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [NeZero n] in
variable (σ) in
/-- The root condition for a permutation `w` and a central character: for every root `(a, b)`
with `a < b` inverted by `w`, the root power character is trivial on the integral units and has
absolute value `< 1` at the uniformizer. -/
def KPTameRootCondition (ω : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σ) →* ℂˣ)
    (w : Equiv.Perm (Fin (r + 1))) : Prop :=
  ∀ a b : Fin (r + 1), a < b → w b < w a →
    (∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ ω a b y : ℂ) = 1) ∧
    ‖(kpRootPowerCharacter σ H c n hA hσ ω a b ϖ₀ : ℂ)‖ < 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
/-- The root power character of the reversed root is the inverse character. -/
theorem kpRootPowerCharacter_swap_apply
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σ) →* ℂˣ)
    (a b : Fin (r + 1)) (y : Fˣ) :
    kpRootPowerCharacter σ H c n hA hσ ω b a y = (kpRootPowerCharacter σ H c n hA hσ ω a b y)⁻¹ := by
  change ω (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal b a y)) =
    (ω (kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal a b y)))⁻¹
  rw [kpRootDiagonal_swap a b, MonoidHom.inv_apply, map_inv, map_inv]

omit [NeZero n] in
/-- The root condition passes from `w s` to `w` for the Weyl pullback by a lift of the simple
reflection `s`, when `s` is a descent of `w s`. -/
theorem KPTameRootCondition.weylTwist {k k' : Fin (r + 1)} (hk : k.val + 1 = k'.val)
    {w : Equiv.Perm (Fin (r + 1))}
    (hdesc : (w * simpleReflection k k') k' < (w * simpleReflection k k') k) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleReflection k k'))
    {ω : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σ) →* ℂˣ}
    (h : KPTameRootCondition σ H c hA hσ ω (w * simpleReflection k k')) :
    KPTameRootCondition σ H c hA hσ (kpWeylTwist σ hg ω) w := by
  intro a b hab hwab
  have hne : ¬(a = k ∧ b = k') := by
    rintro ⟨rfl, rfl⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at hdesc
    exact lt_asymm hdesc hwab
  have hss : ∀ x, simpleReflection k k' (simpleReflection k k' x) = x := fun x =>
    Equiv.swap_apply_self k k' x
  have hsymm : (simpleReflection k k').symm = simpleReflection k k' := Equiv.symm_swap _ _
  have h1 := h _ _ (GeneralLinear.PositiveSpherical.lt_of_simpleReflection_lt hk hab hne)
    (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hss, hss]; exact hwab)
  rw [kpRootPowerCharacter_weylTwist σ H c n hA hσ hg, hsymm]
  exact h1

end RootCondition

omit [NeZero n] in
/-- Transport of an intertwiner along an equality of its target does not change the range of its
transpose. -/
theorem range_kpWhittakerTranspose_ndrec (hn : (n : F) ≠ 0) (ψ : UnitaryAdditiveCharacter F)
    {Q R R' : KPPrincipalSeriesCharacter σ D ε} [FiniteDimensional ℂ Q.torusRepresentation.obj.obj]
    (h : R = R') (I : KPPrincipalSeriesIntertwiner hn Q R) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsFiniteMeasureOnCompacts μ]
      [IsMulRightInvariant μ] [μ.IsOpenPosMeasure],
      LinearMap.range (kpWhittakerTranspose hn ψ
          (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn Q) I h) μ) =
        LinearMap.range (kpWhittakerTranspose hn ψ I μ) := by
  subst h
  intros
  rfl

section Path

variable (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 16000000 in
include hH in
/-- **The all-swaps path.** Let `w ≠ 1` and let `P` be a tame, unit-symmetric inducing datum
satisfying `KPTameRootCondition` for `w`. For every class `m` with trivial stabilizer, the range
of the transpose of the standard intertwiner for `w` contains a functional supported at `m` along
`w` (`KPTameSupportedAt`). The proof is by induction on the length, splitting off a descent
`w = w₁ s` as in `exists_hasKPIntertwiningIntegral_coordinate`: the standard intertwiner for `w` is
the composite of the simple one for `s` and the one for `w₁` from the Weyl twist
(`hasKPIntertwiningIntegral_comp_succ`), and `KPTameSupportedAt.simpleStep` adds the step. -/
theorem exists_kpTameSupportedAt_range {D₀ : LocalSplitData (projection σ)}
    (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn) [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
      (N : ℕ) (w : Equiv.Perm (Fin (r + 1))), permutationInversionCount (r + 1) w = N → w ≠ 1 →
      ∀ (P : KPPrincipalSeriesCharacter σ D ε), P.IsTameUnitSymmetric c →
        KPTameRootCondition σ H c hA hσ P.centralCharacter w →
        ∀ (g : σ.Extension) (hg : projection σ g = permutation (r + 1) F w)
          (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)),
          HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I →
          ∀ m : KPWhittakerLatticeQuotient (r + 1) n c,
            (∀ v : Equiv.Perm (Fin (r + 1)), v • m = m → v = 1) →
            haveI := P.finiteDimensional_torusRepresentation hn
            ∃ ℓ ∈ LinearMap.range (kpWhittakerTranspose hn ψ I μ),
              KPTameSupportedAt hn P c ℓ m w := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _ N
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  refine Nat.strong_induction_on N ?_
  intro N ih
  · intro w hN hw1 P hP hroot g hg I hI m hm
    have : FiniteDimensional ℂ P.torusRepresentation.obj.obj :=
      P.finiteDimensional_torusRepresentation hn
    obtain ⟨k, k', hk, hdesc⟩ := GeneralLinear.PositiveSpherical.exists_descent hw1
    have hkr : k.val < r := by have := k'.isLt; omega
    obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin r, k = i.castSucc ∧ k' = i.succ :=
      ⟨⟨k.val, hkr⟩, Fin.ext rfl, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hsr : simpleReflection i.castSucc i.succ = simpleSwap i := rfl
    have hT := hP.1
    -- the conditions for the simple step at `P`
    have hinv := hroot i.castSucc i.succ Fin.castSucc_lt_succ hdesc
    have hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
        (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1 := by
      intro y hy1
      rw [kpRootPowerCharacter_swap_apply H c hA hσ, Units.val_inv_eq_inv_val, hinv.1 y hy1,
        inv_one]
    have hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc ϖ₀⁻¹ :
        ℂ)‖ < 1 := by
      rw [kpRootPowerCharacter_swap_apply H c hA hσ, map_inv, inv_inv]
      exact hinv.2
    -- the standard simple intertwiner at `P`
    obtain ⟨g₂, h₂⟩ := projection_surjective σ (permutation (r + 1) F (simpleSwap i))
    have hJ := hP.kpSimpleUnitsCompatible hD₀ i h₂
    have hPow : P.PowerRootCondition hn ϖ₀ w :=
      P.powerRootCondition_of_norm hn H c hA hσ fun a b hab hwab => (hroot a b hab hwab).2
    have hrv : GeneralLinear.PositiveSpherical.rootValue F (P.exponentCharacter hn ϖ₀)
        i.castSucc i.succ < 1 := by
      rw [P.rootValue_exponentCharacter_simple hn (k := i.castSucc) (k' := i.succ) (by simp) hπ]
      exact hPow i.castSucc i.succ Fin.castSucc_lt_succ hdesc
    obtain ⟨I₂, H₂⟩ := P.exists_hasKPIntertwiningIntegral_simple hn (k := i.castSucc)
      (k' := i.succ) (by simp) h₂ μF hμF hπ hrv
    obtain ⟨b, hb⟩ := kpTameClass_surjective (σ := σ) c m
    by_cases hw₁ : w * simpleSwap i = 1
    · -- `w` is the simple reflection
      have hws : w = simpleSwap i := by
        have := congrArg (· * simpleSwap i) hw₁
        simpa [simpleSwap, mul_assoc] using this
      subst hws
      have hb₀ := kpTameSupportedAt_torusEvaluationDual hn (P.weylTwist hg) c (by
        change P.subgroup.comap (torusPermutationConj σ hg).toMonoidHom = _
        rw [hT, kpTameInducingSubgroup_comap_torusPermutationConj]) b
      rw [hb] at hb₀
      have hlen : permutationInversionCount (r + 1) (1 * simpleSwap i) =
          permutationInversionCount (r + 1) 1 + 1 := by
        rw [one_mul, GeneralLinear.permutationInversionCount_one, zero_add]
        exact GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc)
          (k' := i.succ) (by simp)
      have hstep := KPTameSupportedAt.simpleStep hn P i hg hζ hH ψ μF hμF hnull I hI c hA hσ hn1
        hχ1 hχπ (hP.kpSimpleUnitsCompatible hD₀ i hg) hψ0 hy hψy hT hm hlen μ _ hb₀
      rw [one_mul] at hstep
      exact ⟨_, LinearMap.mem_range_self _ _, hstep⟩
    · obtain ⟨w₁, rfl⟩ : ∃ w₁, w = w₁ * simpleSwap i :=
        ⟨w * simpleSwap i, by simp [simpleSwap, mul_assoc]⟩
      have h1 := GeneralLinear.permutationInversionCount_mul_simpleReflection (k := i.castSucc)
        (k' := i.succ) (by simp) hdesc
      have hss : w₁ * simpleSwap i * simpleReflection i.castSucc i.succ = w₁ := by
        rw [hsr, mul_assoc, simpleSwap, Equiv.swap_mul_self, mul_one]
      rw [hss] at h1
      have hw₁' : w₁ ≠ 1 := by
        intro h
        apply hw₁
        rw [h, one_mul, simpleSwap, Equiv.swap_mul_self]
      have hlt : permutationInversionCount (r + 1) w₁ < N := by omega
      have hs1 : permutationInversionCount (r + 1) (simpleSwap i) = 1 :=
        GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc) (k' := i.succ)
          (by simp)
      have hlen : permutationInversionCount (r + 1) (w₁ * simpleSwap i) =
          permutationInversionCount (r + 1) w₁ +
            permutationInversionCount (r + 1) (simpleSwap i) := by
        rw [hs1]; omega
      have hlen' : permutationInversionCount (r + 1) (w₁ * simpleSwap i) =
          permutationInversionCount (r + 1) w₁ + 1 := by omega
      obtain ⟨g₁, rfl⟩ : ∃ g₁, g = g₁ * g₂ := ⟨g * g₂⁻¹, by group⟩
      have h₁ : projection σ g₁ = permutation (r + 1) F w₁ := by
        have he : projection σ g₁ = projection σ (g₁ * g₂) * (projection σ g₂)⁻¹ := by
          rw [map_mul, mul_inv_cancel_right]
        rw [he, hg, h₂, map_mul, mul_inv_cancel_right]
      have hroot₁ : KPTameRootCondition σ H c hA hσ (P.weylTwist h₂).centralCharacter w₁ := by
        rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist]
        exact KPTameRootCondition.weylTwist H c hA hσ (k := i.castSucc) (k' := i.succ) (by simp)
          hdesc h₂ hroot
      have hPow₁ : (P.weylTwist h₂).PowerRootCondition hn ϖ₀ w₁ :=
        (P.weylTwist h₂).powerRootCondition_of_norm hn H c hA hσ fun a b hab hwab =>
          (hroot₁ a b hab hwab).2
      obtain ⟨I₁, H₁⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF hμF hπ _ w₁ rfl
        (P.weylTwist h₂) g₁ h₁ hPow₁
      have Hc := hasKPIntertwiningIntegral_comp_succ hn P h₁ h₂ hg hlen μF hμF
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₁ μF hμF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₂ μF hμF)
        (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF hμF) I₂ I₁ H₂ H₁
      have hIeq := HasKPIntertwiningIntegral.unique hn hI Hc
      have : FiniteDimensional ℂ (P.weylTwist h₂).torusRepresentation.obj.obj :=
        (P.weylTwist h₂).finiteDimensional_torusRepresentation hn
      obtain ⟨ℓ₁, hℓ₁, hsupp₁⟩ := ih _ hlt w₁ rfl hw₁' (P.weylTwist h₂) (hP.weylTwist hD₀ h₂)
        hroot₁ g₁ h₁ I₁ H₁ m hm
      have hTQ : (P.weylTwist h₂).subgroup = kpTameInducingSubgroup σ c :=
        (hP.weylTwist hD₀ h₂).1
      have hstep := KPTameSupportedAt.simpleStep hn P i h₂ hζ hH ψ μF hμF hnull I₂ H₂ c hA hσ hn1
        hχ1 hχπ hJ hψ0 hy hψy hT hm hlen' μ ℓ₁ hsupp₁
      refine ⟨_, ?_, hstep⟩
      rw [hIeq, kpWhittakerTranspose_comp hn ψ (P := P) (Q := P.weylTwist h₂) I₂ _ μ,
        LinearMap.range_comp]
      apply Submodule.mem_map_of_mem
      rw [range_kpWhittakerTranspose_ndrec hn ψ (P.weylTwist_mul h₁ h₂ hg) I₁ μ]
      exact hℓ₁

end Path

end Langlands.KazhdanPatterson
