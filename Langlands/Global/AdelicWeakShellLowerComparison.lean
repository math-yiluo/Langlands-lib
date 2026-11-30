import Langlands.Global.AdelicCharacteristicCorootShellIntegral
import Langlands.Global.AdelicIntrinsicLeviTruncationSector
import Langlands.Global.AdelicIntrinsicLeviIwasawaHeight

/-! # The uniform Levi bound on a proper shell from lower truncation comparisons

On the shell of a standard index `J` with `J` nonempty, the inner Levi integral of a normalized
product is an integral over the characteristic region of the Levi quotient of `M_J`. This
module identifies that region with the characteristic region of the intrinsic standard family
of `M_J` at the projected cutoffs, and proves that the lower regularized pairings do not change
under this projection. If the normalized product is a finite combination of lower truncated
pairing integrands with polynomially bounded coefficients, and each lower truncated pairing is
close to a lower regularized pairing with exponential decay in the lower cutoff, then the inner
Levi integral is close to the same combination of lower regularized pairings at the ambient
cutoff, with exponential decay in the ambient cutoff, uniformly on the split shell.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

private local instance lowerComparisonAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance lowerComparisonAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance lowerComparisonFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "M" => fam.M J
local notation "T" => fam.T
local notation "D" => fam.coroots
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "low" => fam.intrinsicStandardFamily J
set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M J) (low).i (low).ν
local notation "C" => fam.relativeSimpleRoots J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Y" => LeftCosetSpace Γ
local notation "dM" => normOneRationalQuotientHaarMeasure F M
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "Lreg[" T₀ "," Tp "]" => fam.characteristicLeviHeightRegion J hK T₀ Tp
local notation "Xshell[" Tp "," S "]" => fam.characteristicCorootSplitShell J Tp S
local notation "cutoff" => fam.intrinsicLeviTruncationParameter J
local notation "πJ" => levelProjection fam.connectedReductive fam.maximalSplit fam.ν D J.val
local notation "w" => weight fam.connectedReductive fam.maximalSplit fam.ν D Δ

/-! ### Lower weights and regularized pairings at the projected cutoff -/

omit [NumberField F] in
/-- The weight coordinates of the intrinsic family of `M_J` do not see the projection onto the
split space of `J`. -/
theorem intrinsic_weightCoordinate_cutoff (L : IdxL) (x : V T) :
    (low).weightCoordinate L (cutoff x) = (low).weightCoordinate L x := by
  funext α
  have hS : (simpleFinset (low).ν (low).connectedReductive (low).maximalSplit :
      Set (characterLattice (low).T)) = J.val := by
    rw [← (fam.intrinsicStandardRootData J).2.2.1]
    exact Set.ext fun _ => mem_simpleFinset _ _
  have hπ : πJ x ∈ rootAnnihilator T J.val :=
    levelProjection_mem_rootAnnihilator fam.connectedReductive fam.maximalSplit D fam.generic
      J.property x
  unfold weightCoordinate
  rw [hS]
  change weight (low).connectedReductive (low).maximalSplit (low).ν (low).coroots J.val α.val
      (x - πJ x) = _
  rw [map_sub, weight_eq_zero_of_mem_rootAnnihilator (low).connectedReductive (low).maximalSplit
    (low).ν (low).coroots J.val α.val hπ, sub_zero]

omit [NumberField F] in
/-- The lower regularized pairing at the projected cutoff equals the lower regularized pairing at
the ambient cutoff. -/
theorem intrinsic_regularizedPairing_cutoff (volM : IdxL → ℝ)
    (E : ∀ L : IdxL, (low).UnitaryPairingExpansion L) (x : V T) :
    (low).regularizedPairing volM E (cutoff x) = (low).regularizedPairing volM E x := by
  unfold regularizedPairing UnitaryPairingExpansion.regularizedConeIntegral
  simp only [fam.intrinsic_weightCoordinate_cutoff J]

/-! ### The Levi region -/

/-- The characteristic region of the Levi quotient of `M_J` is the characteristic region of the
intrinsic family of `M_J` at the projected cutoffs, for any rational covering compact factors. -/
theorem characteristicLeviHeightRegion_eq_intrinsic
    (hKM : IsIwasawaCompact ((low).p (low).bot) KM) (hmax : IsMaximalCompactSubgroup F M KM)
    (CM : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
      (Standard.leviScheme (low).i (low).ν ∅))
    (hCM : IsRationalCovering CM) (T₀ Tp : V T) :
    Lreg[T₀, Tp] = (low).truncationRegion hKM CM (cutoff T₀) (cutoff Tp) := by
  obtain ⟨hiL, hKL, hρ, h⟩ := fam.intrinsicLeviCharacteristicRegion J hK hmax
  exact h (low).coroots CM hCM T₀ Tp

/-! ### The split shell lies in a box -/

omit [NumberField F] in
private theorem relativeRoots_mem (α : C) : α.val ∈ Δ \ J.val := by
  have ha := Finset.mem_filter.mp α.property
  exact ⟨(mem_simpleFinset fam.connectedReductive fam.maximalSplit).mp ha.1, ha.2⟩

omit [NumberField F] in
private theorem weightCoordinate_eq_apply (x : V T) (α : C) :
    fam.weightCoordinate J x α = w α.val x := by
  have he : (simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
      Set (characterLattice T)) = Δ := Set.ext fun _ => mem_simpleFinset _ _
  unfold weightCoordinate
  rw [he]

omit [NumberField F] in
private theorem weight_projectedHeight (α : C) (x : V T) : w α.val (πJ x) = w α.val x := by
  have hα := fam.relativeRoots_mem J α
  have hspan : corootSubspace D J.val ≤ LinearMap.ker (w α.val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨β, hβ, rfl⟩
    have hne : α.val ≠ β.val := fun he => hα.2 (he.symm ▸ hβ)
    change w α.val ((D).realCoroot β) = 0
    rw [weight_coroot fam.connectedReductive fam.maximalSplit D fam.generic subset_rfl hα.1 β
      (J.property hβ), ite_eq_right hne]
  have h := LinearMap.mem_ker.mp (hspan (sub_levelProjection_mem_span fam.connectedReductive
    fam.maximalSplit (ν := fam.ν) D J.val x))
  rwa [map_sub, sub_eq_zero, eq_comm] at h

omit [NumberField F] in
private theorem weight_nonneg_of_root_nonneg {x : V T} (hx : ∀ α ∈ Δ, 0 ≤ eval T α x)
    (α : C) : 0 ≤ w α.val x := by
  let := finite_indivisibleRoots fam.connectedReductive fam.maximalSplit
  let a : RelativeRoot.indivisibleRoots fam.i := ⟨α.val,
    simpleRelativeRoots_subset_indivisibleRoots fam.connectedReductive fam.maximalSplit fam.ν
      (fam.relativeRoots_mem J α).1⟩
  rw [← neg_nonpos, ← map_neg, show α.val = a.val from rfl, weight_coe]
  apply ArthurCombinatorics.weightCoordinate_nonpos
    (base fam.connectedReductive fam.maximalSplit fam.generic D)
    (standardIndex_subset_support fam.connectedReductive fam.maximalSplit D fam.generic Δ)
  intro β hβ
  have he := eval_sub_toCorootSpan fam.connectedReductive fam.maximalSplit D β.2.1 (-x)
  rw [map_sub, sub_eq_zero] at he
  calc
    _ = eval T β.1 (toCorootSpan fam.connectedReductive fam.maximalSplit D (-x)) := by
      rw [eval_eq_pair]; rfl
    _ = eval T β.1 (-x) := he.symm
    _ ≤ 0 := by
      rw [map_neg, neg_nonpos]
      exact hx β.1 ((mem_standardIndex fam.connectedReductive fam.maximalSplit fam.ν).mp hβ).2

omit [NumberField F] in
/-- Every point of the split shell lies between the weight coordinates of the two cutoffs. -/
theorem characteristicCorootSplitShell_weight_bounds {Tp S : V T} {y : X}
    (hy : y ∈ Xshell[Tp, S]) (α : C) :
    fam.weightCoordinate J Tp α ≤ y α ∧ y α ≤ fam.weightCoordinate J (Tp + S) α := by
  set Yv := fam.relativeSplitVector J y
  have hY : Yv ∈ characteristicSplitShell fam.connectedReductive fam.maximalSplit D J Tp S := hy
  have hYw : w α.val Yv = y α := by
    rw [← fam.weightCoordinate_eq_apply J, fam.relativeSplitVector_weight J]
  have hroot (β : characterLattice T) (hb : β ∈ Δ) : 0 ≤ eval T β (Yv - πJ Tp) := by
    by_cases hj : β ∈ J.val
    · have hπ := levelProjection_mem_rootAnnihilator fam.connectedReductive fam.maximalSplit D
        fam.generic J.property Tp
      rw [map_sub, (mem_rootAnnihilator _ _).mp hY.1.2.1 β hj,
        (mem_rootAnnihilator _ _).mp hπ β hj, sub_zero]
    · exact (hY.1.2.2 β ⟨hb, hj⟩).le
  have hl := fam.weight_nonneg_of_root_nonneg J hroot α
  have hu := hY.2 α.val (fam.relativeRoots_mem J α)
  rw [map_sub, fam.weight_projectedHeight J, sub_nonneg] at hl
  rw [map_sub, fam.weight_projectedHeight J, sub_nonpos] at hu
  rw [← hYw]
  simpa only [fam.weightCoordinate_eq_apply J] using And.intro hl hu

omit [NumberField F] in
/-- In real coordinates `eT`, the points of the split shell are bounded by a fixed multiple of
the two cutoffs. -/
theorem exists_norm_le_of_mem_characteristicCorootSplitShell {m : ℕ}
    (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Tp S : V T) (y : X), y ∈ Xshell[Tp, S] →
      ‖y‖ ≤ A * (‖eT Tp‖ + ‖eT S‖) := by
  let ℓ (α : C) : (Fin m → ℝ) →L[ℝ] ℝ :=
    (((w α.val).comp eT.symm.toLinearMap)).toContinuousLinearMap
  have hℓ (α : C) (v : V T) : fam.weightCoordinate J v α = ℓ α (eT v) := by
    rw [fam.weightCoordinate_eq_apply J]
    simp [ℓ]
  let A : ℝ := 1 + ∑ α : C, ‖ℓ α‖
  have hA : 0 < A := by positivity
  refine ⟨A, hA, fun Tp S y hy => ?_⟩
  have hsum : ∀ α : C, ‖ℓ α‖ ≤ A := fun α => by
    have := Finset.single_le_sum (f := fun β : C => ‖ℓ β‖) (fun β _ => norm_nonneg _)
      (Finset.mem_univ α)
    dsimp only [A]
    linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α => ?_
  obtain ⟨hl, hu⟩ := fam.characteristicCorootSplitShell_weight_bounds J hy α
  rw [hℓ] at hl hu
  have h1 : |ℓ α (eT Tp)| ≤ A * ‖eT Tp‖ :=
    ((ℓ α).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hsum α) (norm_nonneg _))
  have h2 : |ℓ α (eT (Tp + S))| ≤ A * (‖eT Tp‖ + ‖eT S‖) := by
    refine ((ℓ α).le_opNorm _).trans ?_
    rw [map_add]
    exact mul_le_mul (hsum α) (norm_add_le _ _) (norm_nonneg _) hA.le
  have h3 : A * ‖eT Tp‖ ≤ A * (‖eT Tp‖ + ‖eT S‖) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hA.le
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (ℓ α (eT Tp))]
  · linarith [le_abs_self (ℓ α (eT (Tp + S)))]

/-! ### Polynomial absorption -/

private theorem exists_one_add_pow_mul_exp_le {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ R : ℝ, 0 ≤ R →
      (1 + R) ^ r * Real.exp (-(ε * R)) ≤ Cp * Real.exp (-(ε / 2 * R)) := by
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hpow : 0 < (ε / 2) ^ r := pow_pos (half_pos hε) r
  refine ⟨r.factorial * Real.exp (ε / 2) / (ε / 2) ^ r, by positivity, fun R hR => ?_⟩
  have hx : 0 ≤ ε / 2 * (1 + R) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx r
  rw [div_le_iff₀ hfac, mul_pow] at h
  have h1 : (1 + R) ^ r ≤ Real.exp (ε / 2 * (1 + R)) * r.factorial / (ε / 2) ^ r := by
    rw [le_div_iff₀ hpow]
    linarith
  calc (1 + R) ^ r * Real.exp (-(ε * R))
      ≤ (Real.exp (ε / 2 * (1 + R)) * r.factorial / (ε / 2) ^ r) * Real.exp (-(ε * R)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = r.factorial / (ε / 2) ^ r * (Real.exp (ε / 2 * (1 + R)) * Real.exp (-(ε * R))) := by
        ring
    _ = r.factorial / (ε / 2) ^ r * (Real.exp (ε / 2) * Real.exp (-(ε / 2 * R))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ = r.factorial * Real.exp (ε / 2) / (ε / 2) ^ r * Real.exp (-(ε / 2 * R)) := by ring

/-! ### The uniform Levi bound -/

/-- **The uniform Levi bound on a proper shell from lower comparisons.** Let `J` be nonempty,
`KM` maximal compact in `M_J(𝔸)` with Iwasawa coverage for the intrinsic family of `M_J`, and
`CM` rational covering compact factors of that family. Suppose that for `x ∈ B₀` the normalized
product on the Levi quotient is a finite combination `Σ_i c x i y k · φ_i(q) conj Φ_i(q)` of lower
truncated pairing integrands with coefficients bounded by `Cc (1 + ‖y‖)^r`, that the lower
regularized pairing of `E x y k` is the same combination of the lower regularized pairings of the
data `Ei x i`, and that for every lower sector of positive opening the lower truncated pairings
of `φ_i`, `Φ_i` at the cutoffs `T₀ - π_J T₀` and `τ` are defined and differ from the lower
regularized pairings of `Ei x i` at `τ` by at most `B e^{-ε ‖τ‖}` for lower-regular `τ` above
`R₀`. Then the inner Levi integrals of the normalized product differ from the lower regularized
pairing of `E x y k` at the ambient cutoff by at most `Bω e^{-ε' ‖t‖}` on the split shell, for
ambient regular cutoffs `t` above `R₀` in the sector of opening `δ > 0` and `s` in the same
sector with `‖s‖ ≤ ‖t‖`. -/
def LeviBoundOfLowerComparisonsStatement (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    Prop :=
  IsMaximalCompactSubgroup F M KM →
  ∀ (CM : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
      (Standard.leviScheme (low).i (low).ν ∅)), IsRationalCovering CM →
  J.val.Nonempty →
  ∀ (volM : IdxL → ℝ) {m n : ℕ} (eT : V T ≃ₗ[ℝ] (Fin m → ℝ)) (T₀ : V T) (R₀ δ : ℝ), 0 < δ →
  ∀ (u₀ : (Fin n → ℝ) → Y → ℂ) (v₀ : Y → ℂ) (B₀ : Set (Fin n → ℝ))
    (E : (Fin n → ℝ) → X → K → ∀ L : IdxL, (low).UnitaryPairingExpansion L)
    {Ix : Type} [Fintype Ix] (c : (Fin n → ℝ) → Ix → X → K → ℂ)
    (φ Φ : (Fin n → ℝ) → Ix → AdelicGroupPoints F M → ℂ)
    (Ei : (Fin n → ℝ) → Ix → ∀ L : IdxL, (low).UnitaryPairingExpansion L),
    (∀ x ∈ B₀, ∀ (y : X) (k : K) (q : NormOneRationalQuotient F M),
      fam.normalizedCharacteristicShellLeviFunction J hK (fun q => u₀ x q * star (v₀ q))
          ((e).symm y) k q =
        ∑ i, c x i y k * (low).truncatedPairingIntegrand 1 (φ x i) (Φ x i) q) →
    (∀ x ∈ B₀, ∀ (y : X) (k : K) (Tp : V T),
      (low).regularizedPairing volM (E x y k) Tp =
        ∑ i, c x i y k * (low).regularizedPairing volM (Ei x i) Tp) →
    (∃ (Cc : ℝ) (r : ℕ), 0 ≤ Cc ∧ ∀ x ∈ B₀, ∀ (i : Ix) (y : X) (k : K),
      ‖c x i y k‖ ≤ Cc * (1 + ‖y‖) ^ r) →
    (∀ δM : ℝ, 0 < δM → ∃ (B ε : ℝ), 0 ≤ B ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ (i : Ix), ∀ τ ∈ (low).truncationSector eT δM,
        (low).IsRegularTruncationParameter R₀ (eT.symm τ) →
        IntegrableOn ((low).truncatedPairingIntegrand 1 (φ x i) (Φ x i))
            ((low).truncationRegion hKM CM (cutoff T₀) (eT.symm τ)) dM ∧
          ‖(low).truncatedPairing hKM CM (cutoff T₀) (eT.symm τ) 1 (φ x i) (Φ x i) -
            (low).regularizedPairing volM (Ei x i) (eT.symm τ)‖ ≤ B * Real.exp (-(ε * ‖τ‖))) →
    ∃ (Bω ε : ℝ), 0 ≤ Bω ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ∀ y ∈ Xshell[eT.symm t, eT.symm s], ∀ k : K,
          ‖(∫ q in Lreg[T₀, eT.symm t], fam.normalizedCharacteristicShellLeviFunction J hK
              (fun q => u₀ x q * star (v₀ q)) ((e).symm y) k q ∂dM) -
            (low).regularizedPairing volM (E x y k) (eT.symm t)‖ ≤
            Bω * Real.exp (-(ε * ‖t‖))

/-- The lower cutoff of `t` is `τ = eT (eT⁻¹ t - π_J eT⁻¹ t)`, which lies in a lower sector,
is lower-regular above `R₀` and has norm at least a multiple of `‖t‖`; the Levi region is the
lower truncation region at `τ`, the lower regularized pairings do not see `π_J`, and the
polynomial growth of the coefficients on the split shell is absorbed by half of the decay. -/
theorem leviBound_of_lowerComparisons (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    fam.LeviBoundOfLowerComparisonsStatement J hK hKM := by
  intro hmax CM hCM hJ volM m n eT T₀ R₀ δ hδ u₀ v₀ B₀ E Ix _ c φ Φ Ei hdec hlin hc hlow
  obtain ⟨Cc, r, hCc, hc⟩ := hc
  obtain ⟨Cs, hCs, Ds, hDs, -, hsec⟩ := fam.intrinsicLeviTruncationSector J eT hJ
  obtain ⟨B, ε, hB, hε, hcmp⟩ := hlow (δ / Cs) (div_pos hδ hCs)
  obtain ⟨A, hA, hyA⟩ := fam.exists_norm_le_of_mem_characteristicCorootSplitShell J eT
  have hε₁ : 0 < ε * (δ / Ds) := mul_pos hε (div_pos hδ hDs)
  obtain ⟨Cp, hCp, habs⟩ := exists_one_add_pow_mul_exp_le hε₁ r
  refine ⟨Fintype.card Ix * Cc * (1 + 2 * A) ^ r * B * Cp, ε * (δ / Ds) / 2, by positivity,
    half_pos hε₁, ?_⟩
  intro x hx t ht s hs hreg hst y hy k
  obtain ⟨hτ, hτnorm⟩ := hsec δ hδ t ht
  have hτT : eT.symm (eT (cutoff (eT.symm t))) = cutoff (eT.symm t) := eT.symm_apply_apply _
  have hregM : (low).IsRegularTruncationParameter R₀ (eT.symm (eT (cutoff (eT.symm t)))) := by
    rw [hτT]
    exact fam.isRegularTruncationParameter_intrinsicLevi J hreg
  have hcmpi := fun i => hcmp x hx i _ hτ hregM
  have hregion := fam.characteristicLeviHeightRegion_eq_intrinsic J hK hKM hmax CM hCM T₀
    (eT.symm t)
  have hI : (∫ q in Lreg[T₀, eT.symm t], fam.normalizedCharacteristicShellLeviFunction J hK
      (fun q => u₀ x q * star (v₀ q)) ((e).symm y) k q ∂dM) =
      ∑ i, c x i y k * (low).truncatedPairing hKM CM (cutoff T₀)
        (eT.symm (eT (cutoff (eT.symm t)))) 1 (φ x i) (Φ x i) := by
    rw [hregion]
    simp_rw [hdec x hx y k]
    rw [hτT] at hcmpi
    rw [integral_finsetSum _ (fun i _ => ((hcmpi i).1).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    unfold truncatedPairing
    rw [hτT]
  have hR (i : Ix) : (low).regularizedPairing volM (Ei x i) (eT.symm t) =
      (low).regularizedPairing volM (Ei x i) (eT.symm (eT (cutoff (eT.symm t)))) := by
    rw [hτT, fam.intrinsic_regularizedPairing_cutoff J]
  rw [hI, hlin x hx y k, ← Finset.sum_sub_distrib]
  simp_rw [hR, ← mul_sub]
  -- the bound on each term
  have hy' : ‖y‖ ≤ 2 * A * ‖t‖ := by
    have h := hyA _ _ y hy
    rw [eT.apply_symm_apply, eT.apply_symm_apply] at h
    nlinarith [norm_nonneg s]
  have hpoly : (1 + ‖y‖) ^ r ≤ (1 + 2 * A) ^ r * (1 + ‖t‖) ^ r := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [norm_nonneg t]
  have hexp : Real.exp (-(ε * ‖eT (cutoff (eT.symm t))‖)) ≤
      Real.exp (-(ε * (δ / Ds) * ‖t‖)) := by
    apply Real.exp_le_exp.mpr
    have : δ / Ds * ‖t‖ ≤ ‖eT (cutoff (eT.symm t))‖ := hτnorm
    nlinarith
  have hterm (i : Ix) : ‖c x i y k * ((low).truncatedPairing hKM CM (cutoff T₀)
      (eT.symm (eT (cutoff (eT.symm t)))) 1 (φ x i) (Φ x i) -
      (low).regularizedPairing volM (Ei x i) (eT.symm (eT (cutoff (eT.symm t)))))‖ ≤
      Cc * (1 + 2 * A) ^ r * B * ((1 + ‖t‖) ^ r * Real.exp (-(ε * (δ / Ds) * ‖t‖))) := by
    rw [norm_mul]
    calc _ ≤ (Cc * (1 + ‖y‖) ^ r) * (B * Real.exp (-(ε * ‖eT (cutoff (eT.symm t))‖))) :=
          mul_le_mul (hc x hx i y k) (hcmp x hx i _ hτ hregM).2 (norm_nonneg _)
            (by positivity)
      _ ≤ (Cc * ((1 + 2 * A) ^ r * (1 + ‖t‖) ^ r)) * (B * Real.exp (-(ε * (δ / Ds) * ‖t‖))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly hCc)
            (mul_le_mul_of_nonneg_left hexp hB) (by positivity) (by positivity)
      _ = _ := by ring
  have habs' := habs ‖t‖ (norm_nonneg _)
  calc _ ≤ ∑ i : Ix, ‖c x i y k * ((low).truncatedPairing hKM CM (cutoff T₀)
        (eT.symm (eT (cutoff (eT.symm t)))) 1 (φ x i) (Φ x i) -
        (low).regularizedPairing volM (Ei x i) (eT.symm (eT (cutoff (eT.symm t)))))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Ix, Cc * (1 + 2 * A) ^ r * B *
        ((1 + ‖t‖) ^ r * Real.exp (-(ε * (δ / Ds) * ‖t‖))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Fintype.card Ix * (Cc * (1 + 2 * A) ^ r * B) *
        ((1 + ‖t‖) ^ r * Real.exp (-(ε * (δ / Ds) * ‖t‖))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ Fintype.card Ix * (Cc * (1 + 2 * A) ^ r * B) * (Cp * Real.exp (-(ε * (δ / Ds) / 2 * ‖t‖))) :=
        mul_le_mul_of_nonneg_left habs' (by positivity)
    _ = _ := by ring

end Langlands.Global.StandardParabolicFamily
