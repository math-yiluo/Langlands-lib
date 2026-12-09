import Langlands.Shimura.PEL.HarrisKottwitzIntegralLevelMapSurjective
import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelStatements
import Langlands.GroupScheme.ReducedBaseSmooth.Translation

/-! # Smoothness and properness across tame levels

The level maps of integral Harris moduli schemes are finite étale surjections. Smoothness
and properness therefore pass from the representing scheme at one sufficiently small tame
level to the representing scheme at a smaller level by composition, and back up along the
surjection by descent: smoothness descends along a smooth surjection onto a locally
Noetherian scheme, and universal closedness descends along any surjection. Passing through
the intersection of two small levels, these properties at one sufficiently small level give
them at every sufficiently small level, once representing schemes exist and are separated
and of finite type.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}

/-- The intersection `U ∩ U₁` of two tame levels: the Hecke level `U ∩ 1 U₁ 1⁻¹`. -/
def tameLevelInter (U U₁ : TameLevel D p) : TameLevel D p :=
  let : Module.Finite ℚ A := D.finite_rat
  CompactOpenLevel.heckeLevel U U₁ 1

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
theorem tameLevelInter_le_left (U U₁ : TameLevel D p) :
    (tameLevelInter U U₁).subgroup ≤ U.subgroup := by
  let : Module.Finite ℚ A := D.finite_rat
  intro k hk
  have hk' := (CompactOpenLevel.heckeLeft U U₁ 1).respects k hk
  change (1 : TameGroup D p)⁻¹ * k * 1 ∈ U.subgroup at hk'
  simpa using hk'

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
theorem tameLevelInter_le_right (U U₁ : TameLevel D p) :
    (tameLevelInter U U₁).subgroup ≤ U₁.subgroup := by
  let : Module.Finite ℚ A := D.finite_rat
  intro k hk
  have hk' := (CompactOpenLevel.heckeRight U U₁ 1).respects k hk
  change (1 : TameGroup D p)⁻¹ * k * 1 ∈ U₁.subgroup at hk'
  simpa using hk'

/-- The inclusion of the intersection level into the first level. -/
def tameLevelInterLeft (U U₁ : TameLevel D p) : tameLevelInter U U₁ ⟶ U :=
  CompactOpenLevel.inclusion (tameLevelInter_le_left U U₁)

/-- The inclusion of the intersection level into the second level. -/
def tameLevelInterRight (U U₁ : TameLevel D p) : tameLevelInter U U₁ ⟶ U₁ :=
  CompactOpenLevel.inclusion (tameLevelInter_le_right U U₁)

/-- The structure morphism at the finer level factors through the level map. -/
theorem IntegralRepresentation.structureMap_eq_levelMap_comp
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W) :
    RU.structureMap = (RU.levelMap f RW).hom.left ≫ RW.structureMap :=
  (Over.w (RU.levelMap f RW).hom).symm

/-- Smoothness passes from a coarser to a finer sufficiently small level. -/
theorem smooth_structureMap_of_levelMap (hU : TameLevelSufficientlySmall D p U)
    (hW : TameLevelSufficientlySmall D p W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W)
    (hRW : Smooth RW.structureMap) : Smooth RU.structureMap := by
  have := (integralLevelMapFiniteEtale Dat P hAway compatibility f hU hW RU RW).2
  rw [RU.structureMap_eq_levelMap_comp RW f]
  infer_instance

/-- Smoothness descends from a finer to a coarser sufficiently small level when the coarser
representing scheme is locally of finite type. -/
theorem smooth_structureMap_of_levelMap_of_smooth (hU : TameLevelSufficientlySmall D p U)
    (hW : TameLevelSufficientlySmall D p W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W)
    (hRW : LocallyOfFiniteType RW.structureMap) (hRU : Smooth RU.structureMap) :
    Smooth RW.structureMap := by
  have := (integralLevelMapFiniteEtale Dat P hAway compatibility f hU hW RU RW).2
  have := integralLevelMap_surjective RU RW f
  have : Smooth ((RU.levelMap f RW).hom.left ≫ RW.structureMap) := by
    rw [← RU.structureMap_eq_levelMap_comp RW f]
    exact hRU
  have : IsLocallyNoetherian RW.scheme.obj.left := RW.scheme.property
  exact Langlands.GroupScheme.ReducedBaseSmooth.smooth_of_smooth_comp_of_surjective
    (RU.levelMap f RW).hom.left RW.structureMap

/-- Properness passes from a coarser to a finer sufficiently small level. -/
theorem isProper_structureMap_of_levelMap (hU : TameLevelSufficientlySmall D p U)
    (hW : TameLevelSufficientlySmall D p W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W)
    (hRW : IsProper RW.structureMap) : IsProper RU.structureMap := by
  have := (integralLevelMapFiniteEtale Dat P hAway compatibility f hU hW RU RW).1
  rw [RU.structureMap_eq_levelMap_comp RW f]
  infer_instance

/-- Properness descends from a finer to a coarser sufficiently small level when the coarser
representing scheme is separated and locally of finite type. -/
theorem isProper_structureMap_of_levelMap_of_isProper
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W)
    (hsep : IsSeparated RW.structureMap) (hlft : LocallyOfFiniteType RW.structureMap)
    (hRU : IsProper RU.structureMap) : IsProper RW.structureMap := by
  have := integralLevelMap_surjective RU RW f
  have : UniversallyClosed ((RU.levelMap f RW).hom.left ≫ RW.structureMap) := by
    rw [← RU.structureMap_eq_levelMap_comp RW f]
    infer_instance
  have := UniversallyClosed.of_comp_surjective (RU.levelMap f RW).hom.left RW.structureMap
  exact {}

/-- **Smoothness at one level.** If representing schemes exist at every sufficiently small
tame level and are separated and of finite type, then smoothness of one representing scheme
at one sufficiently small level gives smoothness of every representing scheme at every
sufficiently small level. -/
theorem smooth_structureMap_of_smooth_at_level
    (hExist : IntegralRepresentabilityExistenceStatement Dat P hAway compatibility)
    {U₁ : TameLevel D p} (h₁ : TameLevelSufficientlySmall D p U₁)
    (R₁ : IntegralRepresentation Dat P hAway compatibility U₁) (hR₁ : Smooth R₁.structureMap)
    (hU : TameLevelSufficientlySmall D p U)
    (R : IntegralRepresentation Dat P hAway compatibility U) : Smooth R.structureMap := by
  let V := tameLevelInter U U₁
  have hV : TameLevelSufficientlySmall D p V := hU.mono (tameLevelInter_le_left U U₁)
  obtain ⟨RV⟩ := (hExist V hV).1
  have hRV := smooth_structureMap_of_levelMap hV h₁ RV R₁
    (tameLevelInterRight U U₁) hR₁
  exact smooth_structureMap_of_levelMap_of_smooth hV hU RV R
    (tameLevelInterLeft U U₁) ((hExist U hU).2 R).2.1 hRV

/-- **Properness at one level.** If representing schemes exist at every sufficiently small
tame level and are separated and of finite type, then properness of one representing scheme
at one sufficiently small level gives properness of every representing scheme at every
sufficiently small level. -/
theorem isProper_structureMap_of_isProper_at_level
    (hExist : IntegralRepresentabilityExistenceStatement Dat P hAway compatibility)
    {U₁ : TameLevel D p} (h₁ : TameLevelSufficientlySmall D p U₁)
    (R₁ : IntegralRepresentation Dat P hAway compatibility U₁) (hR₁ : IsProper R₁.structureMap)
    (hU : TameLevelSufficientlySmall D p U)
    (R : IntegralRepresentation Dat P hAway compatibility U) : IsProper R.structureMap := by
  let V := tameLevelInter U U₁
  have hV : TameLevelSufficientlySmall D p V := hU.mono (tameLevelInter_le_left U U₁)
  obtain ⟨RV⟩ := (hExist V hV).1
  have hRV := isProper_structureMap_of_levelMap hV h₁ RV R₁
    (tameLevelInterRight U U₁) hR₁
  exact isProper_structureMap_of_levelMap_of_isProper RV R
    (tameLevelInterLeft U U₁) ((hExist U hU).2 R).1 ((hExist U hU).2 R).2.1 hRV

/-- Existence with separatedness and finite type at every sufficiently small level, together
with one smooth representing scheme at one sufficiently small level, gives the integral
representability statement. -/
theorem integralRepresentability_of_smooth_at_level
    (hExist : IntegralRepresentabilityExistenceStatement Dat P hAway compatibility)
    {U₁ : TameLevel D p} (h₁ : TameLevelSufficientlySmall D p U₁)
    (R₁ : IntegralRepresentation Dat P hAway compatibility U₁) (hR₁ : Smooth R₁.structureMap) :
    IntegralRepresentabilityStatement Dat P hAway compatibility := fun _ hU =>
  ⟨(hExist _ hU).1, fun R =>
    ⟨smooth_structureMap_of_smooth_at_level hExist h₁ R₁ hR₁ hU R, (hExist _ hU).2 R⟩⟩

/-- Existence with separatedness and finite type at every sufficiently small level, together
with, in the division case, one proper representing scheme at one sufficiently small level,
gives the properness statement of the division case. -/
theorem integralDivisionProper_of_isProper_at_level
    (hExist : IntegralRepresentabilityExistenceStatement Dat P hAway compatibility)
    {U₁ : TameLevel D p} (h₁ : TameLevelSufficientlySmall D p U₁)
    (R₁ : IntegralRepresentation Dat P hAway compatibility U₁)
    (hR₁ : D.IsDivision → IsProper R₁.structureMap) :
    IntegralDivisionProperStatement Dat P hAway compatibility := fun hD _ hU R =>
  isProper_structureMap_of_isProper_at_level hExist h₁ R₁ (hR₁ hD) hU R

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
