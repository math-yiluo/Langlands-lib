import Langlands.Representation.Archimedean.RelativeCohomologyRestrictionNaturality
import Langlands.Shimura.Coefficients.AlgebraicIrreducibilityExtension
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre

/-! # Splitting the coefficient space of a positive scalar character -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "z" => D.positiveRealScalarStabilizer C
local notation "R" => ρ.pointRepresentation ℂ

omit [IsScalarTower E F A] in
private theorem towerPoints_scalarSimilitude (s : ℂˣ) :
    (σ).towerPoints K ℂ (((σ).baseChange ℂ).scalarSimilitude s) =
      (((σ).baseChange K).baseChange ℂ).scalarSimilitude s := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact towerMap_scalar K ℂ s.val
  · rfl

private theorem coefficientKRepresentation_positiveScalar_commute (a : positiveRealScalars)
    (g : ((σ).baseChange K).Points ℂ) :
    D.coefficientKRepresentation C ρ (z a) * R g =
      R g * D.coefficientKRepresentation C ρ (z a) := by
  let f : ℝ →ₐ[ℚ] ℂ := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  change R ((σ).towerPoints K ℂ ((σ).pointsMap f (((σ).baseChange ℝ).scalarSimilitude a.val))) *
    R g = R g *
      R ((σ).towerPoints K ℂ ((σ).pointsMap f (((σ).baseChange ℝ).scalarSimilitude a.val)))
  rw [pointsMap_scalarSimilitude, towerPoints_scalarSimilitude, ← _root_.map_mul, ← _root_.map_mul,
    ((((σ).baseChange K).baseChange ℂ).scalarSimilitude_commute _ g).eq]

variable (χ : positiveRealScalars →* ℂˣ)

local notation "Vχ" => D.coefficientCharacterVectors C z χ ρ
local notation "ρχ" =>
  D.coefficientCharacterKAction C z χ (D.positiveRealScalarStabilizer_commute C) ρ
local notation "πχ" =>
  D.coefficientCharacterLieAction C z χ (D.positiveRealScalarStabilizer_ad C) ρ
local notation "ρW" => D.coefficientKRepresentation C ρ
local notation "πW" => D.coefficientLie ρ

/-- For absolutely irreducible algebraic coefficients, the space of any positive
real scalar character is either zero or the whole coefficient space. -/
theorem coefficientPositiveScalarCharacter_eq_bot_or_top [Module.Finite K W]
    (hirr : (ρ.pointRepresentation (AlgebraicClosure K)).IsIrreducible) :
    Vχ = ⊥ ∨ Vχ = ⊤ := by
  have hirrC := ρ.isIrreducible_pointRepresentation_of_absolute (T := ℂ) hirr
  let V : Subrepresentation R :=
    { toSubmodule := Vχ
      apply_mem_toSubmodule := fun g =>
        mapsTo_characterVectors _ χ
          (fun a => D.coefficientKRepresentation_positiveScalar_commute C ρ a g) }
  rcases hirrC.eq_bot_or_eq_top V with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

/-- The inclusion of positive scalar character vectors intertwines the full
archimedean pair actions. -/
def coefficientPositiveScalarCharacterInclusion :
    coefficientIntertwiners ρχ πχ ρW πW :=
  ⟨(Vχ).subtype, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The positive scalar character space of absolutely irreducible coefficients
splits for the full archimedean pair. -/
abbrev CoefficientPositiveScalarCharacterSplittingStatement [Module.Finite K W] : Prop :=
  (ρ.pointRepresentation (AlgebraicClosure K)).IsIrreducible →
    ∃ s : coefficientIntertwiners ρW πW ρχ πχ,
      ∀ w, s.1 ((D.coefficientPositiveScalarCharacterInclusion C ρ χ).1 w) = w

/-- In the zero character space use the zero retraction. In the full character
space use the identity with restricted codomain. -/
theorem coefficientPositiveScalarCharacterInclusion_split [Module.Finite K W] :
    D.CoefficientPositiveScalarCharacterSplittingStatement C ρ χ := by
  intro hirr
  rcases D.coefficientPositiveScalarCharacter_eq_bot_or_top C ρ χ hirr with h | h
  · refine ⟨0, fun w => Subtype.ext ?_⟩
    change 0 = w.val
    exact ((Submodule.mem_bot ℂ).mp (h ▸ w.property)).symm
  · let s : (ℂ ⊗[K] W) →ₗ[ℂ] Vχ :=
      LinearMap.id.codRestrict _ (fun w => h.symm ▸ (Submodule.mem_top : w ∈ ⊤))
    exact ⟨⟨s, mem_coefficientIntertwiners.mpr
      ⟨fun _ _ => Subtype.ext rfl, fun _ _ => Subtype.ext rfl⟩⟩, fun _ => Subtype.ext rfl⟩

local notation "ι" => D.actualUnitaryPairInclusion C

/-- The inclusion of positive scalar character coefficients for the Harris
unitary relative pair. -/
def unitaryCoefficientPositiveScalarCharacterInclusion :
    coefficientIntertwiners ((ρχ).comp (ι).groupHom) ((πχ).comp (ι).lieHom)
      ((ρW).comp (ι).groupHom) ((πW).comp (ι).lieHom) :=
  restrictCoefficientIntertwiner (ι) (D.coefficientPositiveScalarCharacterInclusion C ρ χ)

/-- The character coefficient inclusion for the Harris unitary pair is split
when the algebraic coefficients are absolutely irreducible. -/
theorem unitaryCoefficientPositiveScalarCharacterInclusion_split [Module.Finite K W]
    (hirr : (ρ.pointRepresentation (AlgebraicClosure K)).IsIrreducible) :
    ∃ s : coefficientIntertwiners ((ρW).comp (ι).groupHom) ((πW).comp (ι).lieHom)
        ((ρχ).comp (ι).groupHom) ((πχ).comp (ι).lieHom),
      ∀ w, s.1 ((D.unitaryCoefficientPositiveScalarCharacterInclusion C ρ χ).1 w) = w := by
  obtain ⟨s, hs⟩ := D.coefficientPositiveScalarCharacterInclusion_split C ρ χ hirr
  exact ⟨restrictCoefficientIntertwiner (ι) s, hs⟩

end Langlands.Shimura.CentralSimpleUnitaryData
