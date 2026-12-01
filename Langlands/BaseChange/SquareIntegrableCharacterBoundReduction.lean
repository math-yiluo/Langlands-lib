import Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBoundStatement
import Langlands.BaseChange.CharacterDiscriminantCentralTranslation
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.Representation.Jacquet.SlopeReduction
import Langlands.Representation.Jacquet.LocalCharacterComparison
import Langlands.Representation.Jacquet.NormalizedJacquetCharacter
import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Character.LeviRegularCharacterFactorization
import Langlands.Representation.Exponents.SquareIntegrableJacquetScalarBound
import Langlands.Representation.Exponents.JacquetEigenvectorProof
import Langlands.Representation.Filtration.CoarseJacquetExtraction
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes
import Langlands.Representation.Plancherel.RationalCompactLatticePolynomialBoundProof
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Group.GL.ParabolicQuotient
import Langlands.LocalField.PadicResidueNormalization

/-! # Reduction of the discrete-series discriminant bound to compact sets

Let `F` be a nonarchimedean local field of characteristic zero. Assume that for every
irreducible admissible representation `τ` of every `GL_s(F)` and every compact set
`K ⊆ GL_s(F)` the function `|D|^{1/2} |Θ_τ|` is bounded on the regular semisimple points of
`K` (Harish-Chandra's local boundedness, Theorem 16.3 of *Admissible invariant distributions
on reductive p-adic groups*). Then for every irreducible representation `ρ` of `GL_n(F)` that is
square-integrable modulo the center, `|D|^{1/2} |Θ_ρ|` is bounded on the whole regular
semisimple set (Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group*, 1991, Proposition 4 with `r = 0`).

See the paired Markdown.
-/

noncomputable section

open Topology
open scoped NNReal

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.GeneralLinear Langlands.Jacquet

section Core

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_nonarchimedean

/-- The positive modulus character `T.leviModulus B` of the standard upper block parabolic,
for the topological data of `F`, as a real product of normalized absolute values of block
determinants. -/
theorem leviModulus_topologicalData_coe {n : ℕ} (B : BlockShape n) (ℓ : B.Levi F) :
    (((CharZeroLocalField.topologicalData F).leviModulus B ℓ : ℝ≥0) : ℝ) =
      ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        LocalField.residueNormalizedAbsoluteValue F
            (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j /
          LocalField.residueNormalizedAbsoluteValue F
            (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i := by
  have h := (CharZeroLocalField.topologicalData F).leviModulus_apply B
    (show B.Levi (CharZeroLocalField.padicField F).Carrier from ℓ)
  have h' := congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ)) h
  simp only [Units.coe_prod, NNReal.coe_prod, Units.val_div_eq_div_val, NNReal.coe_div,
    Units.val_pow_eq_pow_val, NNReal.coe_pow] at h'
  refine h'.trans ?_
  have key : ∀ (s : ℕ) (g : GeneralLinear s F),
      (((CharZeroLocalField.topologicalData F).determinantNorm s g : ℝ≥0) : ℝ) =
        LocalField.residueNormalizedAbsoluteValue F (g : Matrix (Fin s) (Fin s) F).det :=
    fun s g =>
      ((CharZeroLocalField.topologicalData F).residueNormalizedAbsoluteValue_eq_normalizedAbs
        (GeneralLinear.determinant g : F)).symm
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  exact congrArg₂ (· / ·) (congrArg (· ^ B.size j) (key _ (ℓ i)))
    (congrArg (· ^ B.size i) (key _ (ℓ j)))

omit [CharZero F] in
/-- The normalized absolute value of a uniformizing element is at most one. -/
theorem residueNormalizedAbsoluteValue_le_one_of_isUniformizingElement {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    LocalField.residueNormalizedAbsoluteValue F (ϖ : F) ≤ 1 := by
  have h : (ϖ : F) ≤ᵥ 1 := by
    rw [Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F), map_one]
    exact hϖ.1.le
  simpa using LocalField.residueNormalizedAbsoluteValue_le_of_vle F h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The Weyl discriminant is invariant under conjugation `g ↦ P⁻¹ g P` in `GL_n(F)`. -/
theorem weylDiscriminant_conj_inv {n : ℕ} (P g : GeneralLinear n F) :
    weylDiscriminant (P⁻¹ * g * P) = weylDiscriminant g := by
  simpa using weylDiscriminant_conj P⁻¹ g

/-- **The bound along one block shape.** Assume the compact bound for the irreducible
admissible representations of all `GL_s(F)`. Let `ρ` be an irreducible representation of
`GL_{m+1}(F)`, square-integrable modulo the center, `ϖ` a uniformizing element, `B` a block
shape and `Ω i ⊆ GL_{n_i}(F)` compact sets. Then there is a constant `C` such that for every
block Levi element `ℓ` at which small compact open subgroups are Iwahori contractions for the
upper block parabolic, and for which some `x` in the Levi and integers `k_1 ≥ k_2 ≥ ⋯` make
every `ω_i = ϖ^{-k_i} x_i⁻¹ ℓ_i x_i` a regular semisimple element of `Ω i` with
`D(ω_i) = D(ℓ_i)`, every character value `c` of `ρ` at `ℓ` satisfies
`‖c‖ ∏_i |D(ℓ_i)|^{1/2} ≤ δ_P(ℓ)^{1/2} C`. -/
theorem exists_blockShape_bound
    (hK : ∀ (s : ℕ) {W : Type uV} [AddCommGroup W] [Module ℂ W]
        (τ : Representation ℂ (GeneralLinear s F) W) (hτ : IsAdmissible τ),
        τ.IsIrreducible → ∀ K : Set (GeneralLinear s F), IsCompact K →
          ∃ C : ℝ, ∀ g ∈ K, ∀ c : ℂ, IsRegularSemisimple g → HasCharacterValue τ hτ g c →
            ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤
              C)
    {m : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F) V) (hρ : IsSquareIntegrable ρ)
    (hirr : ρ.IsIrreducible) {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (B : BlockShape (m + 1)) (Ω : ∀ i : Fin B.length, Set (GeneralLinear (B.size i) F))
    (hΩ : ∀ i, IsCompact (Ω i)) :
    ∃ C : ℝ, ∀ (ℓ x : B.Levi F) (k : Fin B.length → ℤ) (c : ℂ),
      (∀ U ∈ 𝓝 (1 : GeneralLinear (m + 1) F), ∃ L : OpenSubgroup (GeneralLinear (m + 1) F),
        IsCompact (L : Set (GeneralLinear (m + 1) F)) ∧
        (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∧
        IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
          (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F ℓ)) →
      (∀ i j, i < j → k j ≤ k i) →
      (∀ i, GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) ∈ Ω i ∧
        IsRegularSemisimple (GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)) ∧
        weylDiscriminant (GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)) =
          weylDiscriminant (ℓ i)) →
      HasCharacterValue ρ hρ.isAdmissible (B.leviEmbedding F ℓ) c →
      ‖c‖ * ∏ i, Real.sqrt
          (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) ≤
        Real.sqrt (((CharZeroLocalField.topologicalData F).leviModulus B ℓ : ℝ≥0) : ℝ) * C := by
  classical
  have hTR : IsTopologicalRing F := inferInstance
  let T := CharZeroLocalField.topologicalData F
  have hadm : IsAdmissible ρ := hρ.isAdmissible
  let π : SmoothRep.{0, u, uV} ℂ (GeneralLinear (m + 1) F) := SmoothRep.of ρ hadm.1
  have hπadm : π.IsAdmissible := hadm
  have hπfin : π.HasFiniteLength := SmoothRep.hasFiniteLength_of_isIrreducible hirr
  let J : SmoothRep.{0, u, uV} ℂ (B.Levi F) := (T.normalizedJacquetFunctor B).obj π
  have hJadm : J.IsAdmissible := Parabolic.isAdmissible_normalizedJacquet _ T B ρ hadm
  have hJfin : J.HasFiniteLength := Parabolic.coarseJacquet_hasFiniteLength T B hπadm hπfin
  obtain ⟨r, σ, hσ, hσirr, hσsub, hsum⟩ :=
    Character.compositionFactorCharacter (B.Levi F) J hJadm hJfin
  have hsq : T.IsSquareIntegrable π.representation := hρ
  have hG3 : ∀ j, ∃ χ : (Fin B.length → Fˣ) →* ℂˣ,
      (∀ (a : Fin B.length → Fˣ) (v : σ j),
        (σ j).representation (B.blockScalarLevi F a) v = (χ a : ℂ) • v) ∧
      ∀ a : Fin B.length → Fˣ,
        Monotone (fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) →
          ‖(χ a : ℂ)‖ ≤ 1 := by
    intro j
    obtain ⟨χ, h1, h2⟩ := squareIntegrableJacquetScalarBound (CharZeroLocalField.residueChar F)
      (CharZeroLocalField.padicField F) T (m + 1) (Nat.succ_pos m) π hsq B (σ j) (hσ j)
      (hσirr j) (hσsub j)
    have e : ∀ t : F, LocalField.residueNormalizedAbsoluteValue F t = T.normalizedAbs t :=
      fun t => T.residueNormalizedAbsoluteValue_eq_normalizedAbs t
    exact ⟨χ, h1, fun a ha => h2 a fun i i' hii' =>
      (e (a i : F)).symm.trans_le ((ha hii').trans_eq (e (a i' : F)))⟩
  choose χ hχact hχle using hG3
  choose τ hτ hτirr hτval using fun j => Character.leviRegularCharacterFactorization F (m + 1)
    (Nat.succ_pos m) B (σ j).representation (hσ j) (hσirr j)
  choose C hC using fun j i => hK (B.size i) (τ j i).representation (hτ j i) (hτirr j i)
    (Ω i) (hΩ i)
  have : LocallyCompactSpace (B.leviSubgroup F) :=
    (B.isClosed_leviSubgroup F).locallyCompactSpace
  have hNJ := @BlockShape.normalizedJacquetCharacter F (inferInstance : Field F)
    (inferInstance : TopologicalSpace F) hTR (m + 1) B inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance V inferInstance inferInstance
  obtain ⟨hA, hAval⟩ := hNJ (T.leviModulus B) (T.isOpen_ker_leviModulus B) ρ hJadm
  refine ⟨∑ j, ∏ i, max (C j i) 0, fun ℓ x k c hbasis hk hω hc => ?_⟩
  let a : Fin B.length → Fˣ := fun i => ϖ ^ k i
  let ω : B.Levi F := fun i => GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)
  choose d hd hσω using fun j => hτval j ω fun i => (hω i).2.1
  have hσx : ∀ j, HasCharacterValue (σ j).representation (hσ j) (x⁻¹ * ℓ * x)
      ((χ j a : ℂ) * ∏ i, d j i) := by
    intro j
    have h := hasCharacterValue_mul_left_of_scalar (hσω j) (hχact j a)
    have hmul : B.blockScalarLevi F a * ω = x⁻¹ * ℓ * x := by
      funext i
      simp only [Pi.mul_apply, Pi.inv_apply, BlockShape.blockScalarLevi_apply, ω, a]
      rw [← mul_assoc, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one, one_mul]
    rwa [hmul] at h
  have hσℓ : ∀ j, HasCharacterValue (σ j).representation (hσ j) ℓ
      ((χ j a : ℂ) * ∏ i, d j i) := by
    intro j
    have h := (hσx j).conjugate x⁻¹
    simpa only [inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h
  have hJℓ := hsum ℓ (fun j => (χ j a : ℂ) * ∏ i, d j i) hσℓ
  have hAℓ := hAval ℓ _ hJℓ
  have hceq := Jacquet.characterValue_eq_of_iwahoriContractions (ρ := ρ) hadm
    (B.isClosed_leviSubgroup F) (B.leviSubgroup_le_normalizer_unipotentSubgroup F) hA
    (B.leviEquivContinuous F ℓ) (fun O hO h1 => hbasis O (hO.mem_nhds h1)) hc hAℓ
  have hmono : Monotone (fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) := by
    intro i i' hii'
    have hϖ1 := residueNormalizedAbsoluteValue_le_one_of_isUniformizingElement hϖ
    have hϖ0 : 0 < LocalField.residueNormalizedAbsoluteValue F (ϖ : F) :=
      (LocalField.residueNormalizedAbsoluteValue F).pos ϖ.ne_zero
    simp only [a, Units.val_zpow_eq_zpow_val, map_zpow₀]
    rcases hii'.lt_or_eq with h | h
    · exact zpow_le_zpow_right_of_le_one₀ hϖ0 hϖ1 (hk i i' h)
    · rw [h]
  have ht : ∀ i, 0 ≤ Real.sqrt
      (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) :=
    fun i => Real.sqrt_nonneg _
  have hbound : ‖∑ j, (χ j a : ℂ) * ∏ i, d j i‖ * ∏ i, Real.sqrt
      (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) ≤
        ∑ j, ∏ i, max (C j i) 0 := by
    calc ‖∑ j, (χ j a : ℂ) * ∏ i, d j i‖ * ∏ i, Real.sqrt
          (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i)))
        ≤ (∑ j, ‖(χ j a : ℂ) * ∏ i, d j i‖) * ∏ i, Real.sqrt
          (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Finset.prod_nonneg fun i _ => ht i)
      _ = ∑ j, ‖(χ j a : ℂ)‖ * ∏ i, (‖d j i‖ * Real.sqrt
          (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i)))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_prod, Finset.prod_mul_distrib, mul_assoc]
      _ ≤ ∑ j, ∏ i, max (C j i) 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ =>
            mul_nonneg (norm_nonneg _) (ht i)) (hχle j a hmono)).trans ?_
          refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (ht i))
            fun i _ => ?_
          have h := hC j i (ω i) (hω i).1 (d j i) (hω i).2.1 (hd j i)
          rw [(hω i).2.2] at h
          exact h.trans (le_max_left _ _)
  rw [hceq, norm_mul, Complex.norm_of_nonneg (NNReal.coe_nonneg _), Real.coe_sqrt, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)

/-- **Reduction to compact sets.** Assume the compact bound for the irreducible admissible
representations of all `GL_s(F)`. Then for every irreducible representation `ρ` of `GL_n(F)`
that is square-integrable modulo the center, `‖c‖ |D(g)|^{1/2}` is bounded over all regular
semisimple `g` and all character values `c` of `ρ` at `g`. -/
theorem squareIntegrableCharacterDiscriminantBound_of_compact
    (hK : ∀ (s : ℕ) {W : Type uV} [AddCommGroup W] [Module ℂ W]
        (τ : Representation ℂ (GeneralLinear s F) W) (hτ : IsAdmissible τ),
        τ.IsIrreducible → ∀ K : Set (GeneralLinear s F), IsCompact K →
          ∃ C : ℝ, ∀ g ∈ K, ∀ c : ℂ, IsRegularSemisimple g → HasCharacterValue τ hτ g c →
            ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤
              C)
    (n : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsSquareIntegrable ρ)
    (hirr : ρ.IsIrreducible) :
    ∃ C : ℝ, ∀ (g : GeneralLinear n F) (c : ℂ), IsRegularSemisimple g →
      HasCharacterValue ρ hρ.isAdmissible g c →
        ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤
          C := by
  classical
  cases n with
  | zero =>
    obtain ⟨C, hC⟩ := squareIntegrableCharacterDiscriminantBound_of_rank_le_one F 0 zero_le_one
      ρ hρ
    exact ⟨C, fun g c _ hc => hC g c hc⟩
  | succ m =>
    obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
    obtain ⟨Ω, hΩ, hred⟩ := Jacquet.exists_slope_reduction ϖ hϖ m
    choose CB hCB using fun B => exists_blockShape_bound hK ρ hρ hirr hϖ B (Ω B) (hΩ B)
    obtain ⟨C0, hC0⟩ := Finite.exists_le CB
    refine ⟨C0, fun g c hg hc => ?_⟩
    obtain ⟨B, P, ℓ, x, k, hP, hbasis, hD, hk, hω⟩ := hred g hg
    have hcℓ : HasCharacterValue ρ hρ.isAdmissible (B.leviEmbedding F ℓ) c := by
      have h := hc.conjugate P
      rwa [hP] at h
    have hb := hCB B ℓ x k c hbasis hk hω hcℓ
    have hDg : weylDiscriminant g = weylDiscriminant (B.leviEmbedding F ℓ) := by
      rw [← hP, weylDiscriminant_conj_inv]
    have hpos : ∀ i, 0 < LocalField.residueNormalizedAbsoluteValue F
        (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det :=
      fun i => (LocalField.residueNormalizedAbsoluteValue F).pos
        (Matrix.GeneralLinearGroup.det_ne_zero _)
    have hδH : (((CharZeroLocalField.topologicalData F).leviModulus B ℓ : ℝ≥0) : ℝ) *
        (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          LocalField.residueNormalizedAbsoluteValue F
              (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
            LocalField.residueNormalizedAbsoluteValue F
              (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j) = 1 := by
      rw [leviModulus_topologicalData_coe, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      have h1 := (pow_pos (hpos i) (B.size j)).ne'
      have h2 := (pow_pos (hpos j) (B.size i)).ne'
      field_simp
    have hA0 : ∀ i, 0 ≤ LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i)) :=
      fun i => (LocalField.residueNormalizedAbsoluteValue F).nonneg _
    rw [hDg, hD, Real.sqrt_mul (Finset.prod_nonneg fun i _ => hA0 i),
      Real.sqrt_prod _ fun i _ => hA0 i, ← mul_assoc]
    calc _ ≤ Real.sqrt (((CharZeroLocalField.topologicalData F).leviModulus B ℓ : ℝ≥0) : ℝ) *
          CB B * Real.sqrt (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            LocalField.residueNormalizedAbsoluteValue F
                (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
              LocalField.residueNormalizedAbsoluteValue F
                (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j) :=
          mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
      _ = CB B := by
          rw [mul_right_comm, ← Real.sqrt_mul (NNReal.coe_nonneg _), hδH, Real.sqrt_one, one_mul]
      _ ≤ C0 := hC0 B

end Core

/-- **Clozel's discriminant bound, conditional on the compact bound.** Let `F` be a
nonarchimedean local field of characteristic zero. Assume that for every irreducible admissible
representation `τ` of every `GL_s(F)` and every compact set `K ⊆ GL_s(F)` there is a constant `C`
with `‖c‖ |D(g)|^{1/2} ≤ C` for all regular semisimple `g ∈ K` and all character values `c` of
`τ` at `g` (the local boundedness of Harish-Chandra's Theorem 16.3, specialized to `GL_s`). Then for every irreducible representation `ρ` of `GL_n(F)` that is
square-integrable modulo the center there is a constant `C` with `‖c‖ |D(g)|^{1/2} ≤ C` for all
regular semisimple `g ∈ GL_n(F)` and all character values `c` of `ρ` at `g`. Here `D` is the
Weyl discriminant and `|·|` the normalized absolute value of `F`. -/
def SquareIntegrableCharacterBoundReductionStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ (n : ℕ),
      haveI := LocalFieldTopology.generalLinear_t2Space F n
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ),
        ρ.IsIrreducible →
        ∀ K : Set (GeneralLinear n F), IsCompact K →
          ∃ C : ℝ, ∀ g ∈ K, ∀ c : ℂ, IsRegularSemisimple g →
            HasCharacterValue ρ hρ g c →
              ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤
                C) →
    ∀ (n : ℕ),
      haveI := LocalFieldTopology.generalLinear_t2Space F n
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsSquareIntegrable ρ),
        ρ.IsIrreducible →
        ∃ C : ℝ, ∀ (g : GeneralLinear n F) (c : ℂ), IsRegularSemisimple g →
          HasCharacterValue ρ hρ.isAdmissible g c →
            ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤
              C

theorem squareIntegrableCharacterBoundReduction.{u, uV} :
    SquareIntegrableCharacterBoundReductionStatement.{u, uV} := by
  intro F _ _ _ _ _ hK n V _ _ ρ hρ hirr
  exact squareIntegrableCharacterDiscriminantBound_of_compact hK n ρ hρ hirr

end Langlands.BaseChange
