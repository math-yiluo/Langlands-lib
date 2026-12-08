import Langlands.Shimura.PEL.HarrisKottwitzAlgebraicSpectrum
import Langlands.Shimura.PEL.HarrisKottwitzColumnIntertwiner

/-! # Harris multiplicities at fixed level -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum

open KottwitzGlobal KottwitzReal Langlands.Archimedean Langlands.Global
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.Shimura.LevelHecke
  Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem tensorIntertwiner_line {I J X X' Y Y' : Type}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
    (a : I → Module.End ℂ X) (a' : I → Module.End ℂ X')
    (b : J → Module.End ℂ Y) (b' : J → Module.End ℂ Y')
    (φ : X →ₗ[ℂ] X') (ψ : Y →ₗ[ℂ] Y')
    (hφ : ∀ i, φ ∘ₗ a i = a' i ∘ₗ φ)
    (hψ : ∀ j, ψ ∘ₗ b j = b' j ∘ₗ ψ)
    (hφspan : ∀ f : X →ₗ[ℂ] X', (∀ i, f ∘ₗ a i = a' i ∘ₗ f) → ∃ s : ℂ, f = s • φ)
    (hψspan : ∀ f : Y →ₗ[ℂ] Y', (∀ j, f ∘ₗ b j = b' j ∘ₗ f) → ∃ s : ℂ, f = s • ψ) :
    let p : I ⊕ J → Module.End ℂ (X ⊗[ℂ] Y) :=
      Sum.elim (fun i => (a i).rTensor Y) (fun j => (b j).lTensor X)
    let q : I ⊕ J → Module.End ℂ (X' ⊗[ℂ] Y') :=
      Sum.elim (fun i => (a' i).rTensor Y') (fun j => (b' j).lTensor X')
    TensorProduct.map φ ψ ∈ operatorIntertwiners p q ∧
      ∀ f ∈ operatorIntertwiners p q, ∃ s : ℂ, f = s • TensorProduct.map φ ψ := by
  intro p q
  constructor
  · refine mem_operatorIntertwiners_iff_comp.mpr ?_
    rintro (i | j)
    · calc
        _ = TensorProduct.map (φ ∘ₗ a i) ψ := LinearMap.map_comp_rTensor X φ ψ (a i)
        _ = TensorProduct.map (a' i ∘ₗ φ) ψ :=
          congrArg (fun f => TensorProduct.map f ψ) (hφ i)
        _ = _ := (LinearMap.rTensor_comp_map X (a' i) φ ψ).symm
    · calc
        _ = TensorProduct.map φ (ψ ∘ₗ b j) := LinearMap.map_comp_lTensor X φ ψ (b j)
        _ = TensorProduct.map φ (b' j ∘ₗ ψ) :=
          congrArg (fun f => TensorProduct.map φ f) (hψ j)
        _ = _ := (LinearMap.lTensor_comp_map X (b' j) φ ψ).symm
  · intro f hf
    have hf' := mem_operatorIntertwiners_iff_comp.mp hf
    exact TensorProductSchur.exists_eq_smul_map a a' b b' φ ψ hφspan hψspan f
      (fun i => hf' (Sum.inl i)) (fun j => hf' (Sum.inr j))

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme} (S : D.HarrisHilbertSpectrum C hG)

variable (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
  (hD : D.IsDivision) (hχ : Continuous χ)

local notation "ε" => inversePositiveScaleCharacter D.rationalInvolution χ
local notation "Forms" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) ε

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

/-- The locally finite direct sum of the inverse-scale tensor realizations. -/
def inverseScaleDecomposition : LocallyFiniteDecomposition ℂ Forms
    (fun i : S.Index => (S.tensor i).archimedean ⊗[ℂ] (S.tensor i).finite) := by
  classical
  let Ψ (i : S.Index) : (S.tensor i).archimedean ⊗[ℂ] (S.tensor i).finite →ₗ[ℂ] Forms :=
    (S.tensor i).inverseScaleTensor hD χ hχ
  have hinj (i : S.Index) : Function.Injective (Ψ i) :=
    (S.tensor i).inverseScaleTensor_injective hD χ hχ
  have hrange : (fun i => (Ψ i).range) = S.formSummand hD χ hχ :=
    funext fun i => (S.tensor i).range_inverseScaleTensor hD χ hχ
  have hint : DirectSum.IsInternal (fun i => (Ψ i).range) := by
    rw [hrange]
    exact S.formSummand_isInternal hD χ hχ
  exact HarishChandraPair.internalDecomposition
    (V := Forms) (N := fun i => (S.tensor i).archimedean) (U := fun i => (S.tensor i).finite)
    Ψ hinj hint

variable {c : ℂ}
  (hc : ∀ t : ℝ,
    (χ⁻¹ (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ) =
      Complex.exp (c * t))
  {U : Type} [AddCommGroup U] [Module ℂ U]
  (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U)
  (hπa : IsAdmissible π) (hπi : π.IsIrreducible)
  (Q : RealRepresentation.{0, 0, 0, 0} D C)
  (hQr : IsIrreducibleGKModule Q.compactAction Q.lie)

set_option maxHeartbeats 9600000 in
include hc hπa hπi hQr in
omit [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)] in
private theorem exists_tensorIntertwiner_line
    {K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints} {i : S.Index}
    (column : S.LevelColumn χ K i)
    (hcolumn : IsIrreducibleGKModule column.real.compactAction column.real.lie) :
    ∃ b : Q.finitePart.toSubmodule ⊗[ℂ] U →ₗ[ℂ] (S.tensor i).archimedean ⊗[ℂ] (S.tensor i).finite,
      b ∈ operatorIntertwiners (realTensorOperators Q π) (S.inverseScaleTensorOperators χ c i) ∧
      (b ≠ 0 ↔ Q.IsInfinitesimallyEquivalent column.real ∧ Nonempty (π.Equiv (S.finiteAction χ i))) ∧
      ∀ f ∈ operatorIntertwiners (realTensorOperators Q π) (S.inverseScaleTensorOperators χ c i),
        ∃ a : ℂ, f = a • b := by
  let πi := S.finiteAction χ i
  let B := S.inverseScaleGkOperators χ c i
  obtain ⟨φ, hφ, hφne, hφspan⟩ := S.exists_columnGkIntertwiner_line column hc Q hQr hcolumn
  have hπir : πi.IsIrreducible :=
    (isIrreducible_twist_iff _ _).mpr (S.tensor i).finiteIrreducible
  obtain ⟨ψ, hψ, hψne, hψspan⟩ := exists_intertwiner_line π πi hπa hπi hπir
  have hg := tensorIntertwiner_line Q.gkOperators B (fun g => π g) (fun g => πi g)
    φ ψ hφ hψ hφspan hψspan
  exact ⟨TensorProduct.map φ ψ, hg.1,
    (TensorProductSchur.map_ne_zero_iff φ ψ).trans (and_congr hφne hψne), hg.2⟩

include hD hχ hc hπa hπi hQr in
/-- The multiplicity equals the number of eligible columns with equivalent
archimedean and finite factors. -/
theorem automorphicMultiplicity_eq_card_of_levelColumns
    (K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (hfix : fixedVectors π K.subgroup ≠ ⊥)
    (hQ : HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹)
    (column : ∀ i : S.levelCharacterIndices χ K, S.LevelColumn χ K i.val)
    (hcolumn : ∀ i, IsIrreducibleGKModule (column i).real.compactAction (column i).real.lie)
    (I : Finset S.Index)
    (hI : ∀ i, i ∈ I ↔
      (∃ h : i ∈ S.levelCharacterIndices χ K, Q.IsInfinitesimallyEquivalent (column ⟨i, h⟩).real) ∧
        Nonempty (π.Equiv (S.finiteAction χ i))) :
    automorphicMultiplicity D C Q π = I.card := by
  classical
  let N (i : S.Index) := (S.tensor i).archimedean ⊗[ℂ] (S.tensor i).finite
  let B (i : S.Index) := S.inverseScaleTensorOperators χ c i
  have hline (i : S.Index) :
      ∃ b : Q.finitePart.toSubmodule ⊗[ℂ] U →ₗ[ℂ] N i,
        b ∈ operatorIntertwiners (realTensorOperators Q π) (B i) ∧
        (i ∈ I ↔ b ≠ 0) ∧
        ∀ f ∈ operatorIntertwiners (realTensorOperators Q π) (B i), ∃ a : ℂ, f = a • b := by
    by_cases helig : i ∈ S.levelCharacterIndices χ K
    · let j : S.levelCharacterIndices χ K := ⟨i, helig⟩
      obtain ⟨b, hb, hne, hspan⟩ :=
        S.exists_tensorIntertwiner_line χ hc π hπa hπi Q hQr (column j) (hcolumn j)
      have hreal :
          (∃ h : i ∈ S.levelCharacterIndices χ K, Q.IsInfinitesimallyEquivalent (column ⟨i, h⟩).real) ↔
            Q.IsInfinitesimallyEquivalent (column ⟨i, helig⟩).real :=
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨helig, h⟩⟩
      have hcount : i ∈ I ↔ b ≠ 0 := (hI i).trans ((and_congr hreal Iff.rfl).trans hne.symm)
      refine ⟨b, ?_, hcount, ?_⟩
      · exact hb
      · exact hspan
    · refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
      · constructor
        · intro hi
          obtain ⟨⟨he, _⟩, _⟩ := (hI i).mp hi
          exact (helig he).elim
        · intro hn
          exact (hn rfl).elim
      · intro f hf
        have hf0 : f = 0 := by
          by_contra hn
          exact helig (S.mem_levelCharacterIndices_of_nonzero_tensorIntertwiner
            χ hD hχ hc π hπa hπi Q K hfix hQ i ⟨f, hf⟩ hn)
        exact ⟨0, by simpa only [smul_zero] using hf0⟩
  choose b hb hne hspan using hline
  let d := S.inverseScaleDecomposition χ hD hχ
  have hd (i : S.Index) (a : AutomorphicOperatorIndex D C) :
      d.inclusion i ∘ₗ B i a = characterFormOperators D C ε a ∘ₗ d.inclusion i :=
    S.inverseScaleTensor_intertwines χ hD hχ hc i a
  have hscalar : ∀ a : positiveRealScalars,
      χ⁻¹ (scalarCentral D.rationalInvolution a.val) = ε a :=
    fun a => (inversePositiveScaleCharacter_apply D.rationalInvolution χ a).symm
  have hdim := LocallyFiniteDecomposition.finrank_operatorIntertwiners_eq_card
    (X := Q.finitePart.toSubmodule ⊗[ℂ] U) (M := Forms) (N := N) d
    (realTensorOperators Q π) (characterFormOperators D C ε) B hd b hb hspan I hne
  exact (automorphicMultiplicityEquiv ε Q hQ hscalar π).finrank_eq.trans hdim

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum
