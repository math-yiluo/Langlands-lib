import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalEvenLeviParameter
import Langlands.Representation.RealReductive.ParabolicLeviRestrictionInduction
import Langlands.Representation.RealReductive.NilradicalQuotientAction
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # Induction in stages for the complex classical principal series -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

section Flags

variable {N : ℕ} [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (B : FlagPair R (borelLabel N))

theorem splitPart_le_borel : P.pair.splitPart ≤ B.pair.splitPart := by
  intro X hX
  obtain ⟨hl, hd, hc⟩ := P.mem_split_iff.mp hX
  refine B.mem_split_iff.mpr ⟨hl, hd, fun Y hY hb => hc Y hY ?_⟩
  exact fun i j hij => hb i j (fun e => hij (congrArg lab (borelLabel_injective _ e)))

theorem borel_root_nonneg (hm : Monotone lab) :
    ∀ α ∈ B.pair.positiveRoots,
      0 ≤ α (Submodule.inclusion (splitPart_le_borel P B) P.pair.regularElement) := by
  intro α hα
  obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j => h i j)
  have hl := ((B.mem_nilradical_iff Y).mp (B.pair.rootSpace_le_nilradical hα hY)).2 i j
  have hlt : borelLabel N i < borelLabel N j := lt_of_not_ge (fun h => hij (hl h))
  have hle : i ≤ j := by
    unfold borelLabel at hlt
    omega
  let H := Submodule.inclusion (splitPart_le_borel P B) P.pair.regularElement
  have he := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X i j)
    (((B.pair.mem_rootSpace_iff).mp hY).2 H)
  change (P.pair.regular * Y - Y * P.pair.regular) i j = (α H • Y) i j at he
  rw [P.regular, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Algebra.smul_def, mul_comm (Y i j), ← sub_mul, ← map_sub] at he
  have eq : -(lab i : ℝ) - -(lab j : ℝ) = α H :=
    (algebraMap ℝ ℂ).injective (mul_right_cancel₀ hij he)
  change 0 ≤ α H
  rw [← eq]
  exact sub_nonneg.mpr (neg_le_neg (by exact_mod_cast hm hle))

end Flags

section Stages

variable {N : ℕ} [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (B : FlagPair R (borelLabel N))
  (σ : HilbertRepresentation.{0, 0} B.pair.zeroLeviSubgroup) (ν : B.pair.ComplexDual)

/-- Principal series on the zero Levi of the flag, induced from the restriction of
the Borel data to that group. -/
def flagLeviSeries : HilbertRepresentation P.pair.zeroLeviSubgroup :=
  let h := splitPart_le_borel P B
  (P.pair.zeroLeviParabolic B.pair h).normalizedInduction
    (P.pair.zeroLeviParabolicCoefficient B.pair h σ)
    (P.pair.zeroLeviParabolicInnerParameter B.pair h ν)

/-- Induce the zero Levi series to the ambient group with the remaining split exponent. -/
def flagInduction : HilbertRepresentation G :=
  P.pair.normalizedInduction (flagLeviSeries P B σ ν)
    (P.pair.zeroLeviParabolicOuterParameter B.pair (splitPart_le_borel P B) ν)

theorem flagInduction_equivalent (hm : Monotone lab) :
    IsUnitaryEquivalent (flagInduction P B σ ν) (B.pair.normalizedInduction σ ν) :=
  IsUnitaryEquivalent.symm
    (P.pair.exists_zeroLeviParabolicInductionEquivalence B.pair (splitPart_le_borel P B)
      σ ν (borel_root_nonneg P B hm))

end Stages

section BC

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- Standard parabolic pair of the cuts in type B or C. -/
def bcCutPair : FlagPair (bcComplex b n) (cutLabel b c) :=
  bcFlag b n ℂ (isPositive_ofStar_complexMatrix _) _ (cutLabel_isSelfDual (b := b) c)

/-- The two normalized inductions through the standard parabolic of the cuts. -/
def bcCutInduction (d : Fin n → ComplexCharacterData) :
    HilbertRepresentation (points b n ℂ) :=
  flagInduction (bcCutPair b c) (bcBorel b n)
    (HilbertRepresentation.ofCharacter (bcInducing b (dataCharacter d))
      (continuous_bcInducing b _)) (bcExponent b d)

theorem bcCutInduction_equivalent (d : Fin n → ComplexCharacterData) :
    IsUnitaryEquivalent (bcCutInduction b c d) (bcPrincipalSeries b d) :=
  flagInduction_equivalent (bcCutPair b c) (bcBorel b n) _ _ (cutLabel_monotone (b := b) c)

theorem isBCParameter_bcCutInduction {d : Fin n → ComplexCharacterData}
    (hd : IsUnitary (dataCharacter d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹)
    {ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ}
    (hψ : ConjugateIn (points (dualFamily b) (n - c.last) ℂ)
      (dualParameter b (residualCharacter c (dataCharacter d))) ψ) :
    IsBCParameter b (bcCutInduction b c d) (leviParameter c (dualFamily b) φ ψ) :=
  isBCParameter_leviParameter c hd (bcCutInduction_equivalent b c d) hφ hψ

end BC

section Even

variable {m : ℕ} (c : EvenOrthogonal.Cuts (m + 1))

/-- Standard parabolic pair of the cuts for the split even special orthogonal group. -/
def evenCutPair : FlagPair (specialComplex m) (cutLabel .sp c) :=
  specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) _ (cutLabel_isSelfDual (b := .sp) c)

/-- Induce the inner series through the standard even orthogonal parabolic of the cuts. -/
def evenCutInduction (d : Fin (m + 1) → ComplexCharacterData) :
    HilbertRepresentation (evenSO m true ℂ) :=
  flagInduction (evenCutPair c) (evenBorel m)
    (HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d))
      (continuous_evenInducing m _)) (evenExponent m d)

theorem evenCutInduction_equivalent (d : Fin (m + 1) → ComplexCharacterData) :
    IsUnitaryEquivalent (evenCutInduction c d) (evenPrincipalSeries m d) :=
  flagInduction_equivalent (evenCutPair c) (evenBorel m) _ _ (cutLabel_monotone (b := .sp) c)

theorem isEvenParameter_evenCutInduction {m' : ℕ} (hm : m + 1 - c.last = m' + 1)
    {d : Fin (m + 1) → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹)
    {ψ : ComplexWeil →* evenSO m' true ℂ}
    (hψ : ConjugateIn (evenSO m' true ℂ)
      (evenParameter m' (evenResidualCharacter c hm (dataCharacter d))) ψ) :
    IsEvenParameter m (evenCutInduction c d) (evenLeviParameter c hm φ ψ) :=
  isEvenParameter_evenLeviParameter c hm hd (evenCutInduction_equivalent c d) hφ hψ

end Even

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
