import Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreProof
import Langlands.Representation.RealReductive.CompactCentreCartanFormulaExtension
import Langlands.Representation.RealReductive.CompactCentreCharacterExtension
import Langlands.Representation.RealReductive.CompactCentreDerivedLieAction
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesExtensionProof
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameterLiftProof
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameters
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationStatement

/-! # Realization and exhaustion through a compact central product -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

local notation "D" => P.derivedGroup
local notation "B" => P.derivedGroup.compactCartanSubgroup C.cartan
local notation "T" => centreIdentityComponent G
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

private theorem mem_center_of_eq_torus (d : commutator G) (z : T) (h : (d : G) = (z : G)) :
    d ∈ Subgroup.center (commutator G) :=
  Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (by
      change (x : G) * (d : G) = (d : G) * (x : G)
      rw [h]
      exact Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center z.property) x)

theorem splitCharacter_eq_one (h : R.lieSplitComponent = ⊥)
    (η : R.splitComponent →* ℂˣ) : η = 1 := by
  ext a
  obtain ⟨X, hX, hXa⟩ := R.mem_splitComponent.mp a.property
  rw [h] at hX
  have ha : a = 1 := by
    apply Subtype.ext
    rw [(Submodule.mem_bot ℝ).mp hX, R.exp_zero] at hXa
    exact hXa.symm
  simp [ha]

/-- The Lie centre lies in every compact Cartan subalgebra. -/
def centreCartanLieInclusion (h𝔱 : R.IsCompactCartan 𝔱) : 𝔷 →ₗ[ℝ] 𝔱 where
  toFun X := ⟨(X : R.lieAlgebra), R.center_le_cartan h𝔱.1 X.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- A Cartan form splits into its derived and central restrictions. -/
theorem extendCartanForm_restrict (h𝔱 : R.IsCompactCartan 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    C.extendCartanForm (lam.comp C.inclusion)
      (lam.comp (centreCartanLieInclusion h𝔱)) =
    lam := by
  ext X
  change lam (C.inclusion (C.projection X)) +
    lam ⟨(C.centralProjection X : R.lieAlgebra), _⟩ = lam X
  rw [← map_add]
  congr 1
  apply Subtype.ext
  change (C.inclusion (C.projection X) : R.lieAlgebra) +
    ((X : R.lieAlgebra) - (C.inclusion (C.projection X) : R.lieAlgebra)) = X
  abel

include C in
/-- The torus restriction of a shifted Cartan character has differential given by the
restriction of the unshifted parameter to the Lie centre. -/
theorem isCentreCharacterDifferential_of_shiftedCartanCharacter
    (h𝔱 : R.IsCompactCartan 𝔱) (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ}
    (hψ : R.IsCharacterDifferential 𝔱 ψ
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam))) :
    P.IsCentreCharacterDifferential (restrictCartanCharacterToCentre hZ ψ)
      (lam.comp (centreCartanLieInclusion h𝔱)) := by
  intro X
  let Y : 𝔱 := ⟨(X : R.lieAlgebra), R.center_le_cartan h𝔱.1 X.property⟩
  change (restrictCartanCharacterToCentre hZ ψ ⟨R.exp (Y : R.lieAlgebra), _⟩ : ℂ) =
    Complex.exp (lam Y)
  rw [P.restrictCartanCharacterToCentre_apply_exp hZ hψ Y X.property, LinearMap.sub_apply,
    C.rho_eq_zero_on_centre lam Y X.property, sub_zero]

include P in
/-- The central torus acts by a continuous character on an irreducible discrete series. -/
theorem exists_torus_character [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v, w} G}
    (hirr : π.IsIrreducible) (hπ : IsDiscreteSeries R π μ) :
    ∃ χ : T →* ℂˣ, Continuous χ ∧
      ∀ (z : T) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x := by
  have hAdm := R.isAdmissible_of_isIrreducible_isUnitary π hirr
    (P.isUnitary_of_isUnitaryOnZeroGroup hπ.1)
  obtain ⟨χ, hχ, hAct⟩ :=
    (irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hAdm).1
  exact ⟨χ.comp (Subgroup.inclusion centreIdentityComponent_le_center),
    hχ.comp (continuous_subtype_val.subtype_mk _), fun z x =>
      hAct ⟨z, centreIdentityComponent_le_center z.property⟩ x⟩

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
  [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {m : Measure P.derivedGroup.zeroGroup} [m.IsHaarMeasure]
  {τ : Measure (centreIdentityComponent G)} [τ.IsHaarMeasure] [IsProbabilityMeasure τ]

omit [μ.IsHaarMeasure] in
/-- Restriction of a discrete series with a parameter carries the derived parameter. -/
theorem isDiscreteSeriesOfParameter_restrict (hμ : (m.prod τ).map P.zeroGroupMultiplication = μ)
    {π : HilbertRepresentation.{v, w} G} {χ : T →* ℂˣ}
    (hχ : Continuous χ)
    (hact : ∀ (z : T) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π) :
    (D).IsDiscreteSeriesOfParameter C.cartan (lam.comp C.inclusion) m (π.restrict (commutator G)) := by
  obtain ⟨_, hHC, hReg, _, hirr, hdisc, η, Θ, hΘ, hformula⟩ := hπ
  have hη : η = 1 := splitCharacter_eq_one P.target_lieSplitComponent η
  subst η
  refine ⟨C.cartan_compact, C.isHarishChandraParameter_comp lam hHC,
    C.isRegularParameter_comp lam hReg, inferInstance, P.isIrreducible_restrict hact hirr,
    P.isDiscreteSeries_restrict hμ hact hdisc hirr,
    1, P.derivedCharacterAverage τ χ Θ, ?_, ?_⟩
  · exact P.isRegularCharacterFunction_restrict hμ hΘ hχ hact
  · exact C.isDiscreteSeriesCharacterFormula_of_restriction lam hformula
      (P.derivedCharacterAverage_eq_of_isRegular hΘ hact)

omit [m.IsHaarMeasure] in
private theorem isDiscreteSeriesOfParameter_extend
    (hExp : CompactCartanExponentialStatement D)
    (hμ : (m.prod τ).map P.zeroGroupMultiplication = μ)
    (h𝔱 : R.IsCompactCartan 𝔱) {ν : C.cartan →ₗ[ℝ] ℂ} {η : 𝔷 →ₗ[ℝ] ℂ}
    (hHC : R.IsHarishChandraParameter 𝔱 (C.extendCartanForm ν η))
    (hReg : R.IsRegularParameter 𝔱 (C.extendCartanForm ν η))
    {σ : HilbertRepresentation.{v, w} (commutator G)}
    (hσ : (D).IsDiscreteSeriesOfParameter C.cartan ν m σ)
    {π : HilbertRepresentation.{v, w} G} (hirr : π.IsIrreducible)
    (hπ : IsDiscreteSeries R π μ) (hrestrict : π.restrict (commutator G) = σ)
    {ξ : B →* ℂˣ}
    (hξ : (D).IsCharacterDifferential C.cartan ξ
      (ν - RealReductiveGroup.rho ((D).positiveRootsOfForm C.cartan ν)))
    {χ : T →* ℂˣ} (hχ : Continuous χ) (hη : P.IsCentreCharacterDifferential χ η)
    (hact : ∀ (z : T) (x : π.Space), π.action (z : G) x = (χ z : ℂ) • x)
    (hAgree : ∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ d = χ z) :
    R.IsDiscreteSeriesOfParameter 𝔱 (C.extendCartanForm ν η) μ π := by
  obtain ⟨_, _, hRegD, _, _, _, ηD, ΘD, hΘD, hFormulaD⟩ := hσ
  have hηD : ηD = 1 := splitCharacter_eq_one P.derived_lieSplitComponent ηD
  subst ηD
  rw [← hrestrict] at hΘD
  obtain ⟨Θ, hΘ, hProd⟩ :=
    P.exists_regularCharacterFunction_of_restrict hμ hΘD hχ hact
  refine ⟨h𝔱, hHC, hReg, inferInstance, hirr, hπ, 1, Θ, hΘ, ?_⟩
  apply C.isDiscreteSeriesCharacterFormula_of_extension hχ hη hFormulaD _ hProd
  intro n hn ξw hξw d z hd
  rw [← hAgree d z hd]
  exact compactCartanWeylCharacterCentre D hExp C.cartan C.cartan_compact ν hRegD
    n hn ξ ξw hξ hξw d (mem_center_of_eq_torus (d : commutator G) z hd)

include C in
/-- Every ambient discrete series acquires a regular parameter by lifting its derived
parameter with its actual torus character. -/
theorem discreteSeries_exhaustion (h𝔱 : R.IsCompactCartan 𝔱)
    (hExp : CompactCartanExponentialStatement D)
    (hSemi : SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} D)
    (hμ : (m.prod τ).map P.zeroGroupMultiplication = μ)
    (π : HilbertRepresentation.{v, w} G) (hirr : π.IsIrreducible) (hπ : IsDiscreteSeries R π μ) :
    ∃ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsDiscreteSeriesOfParameter 𝔱 lam μ π := by
  obtain ⟨χ, hχ, hact⟩ := exists_torus_character (P := P) hirr hπ
  let σ := π.restrict (commutator G)
  have hD := hSemi P.derived_connected P.derived_semisimple P.derived_finite_center
    m inferInstance C.cartan C.cartan_compact
  obtain ⟨ν, ⟨_, hReg⟩, hν⟩ := hD.1 σ (P.isIrreducible_restrict hact hirr)
    (P.isDiscreteSeries_restrict hμ hact hπ hirr)
  obtain ⟨hZ, hcentre⟩ := hD.2.2.2.2
  obtain ⟨ξ, hξcont, hξ, hcentral⟩ := hcentre ν σ hν
  have hAgree (d : B) (z : T) (hdz : ((d : commutator G) : G) = (z : G)) : ξ d = χ z := by
    let : Nontrivial π.Space := hirr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
    have h := hcentral ⟨d, mem_center_of_eq_torus (d : commutator G) z hdz⟩ x
    change π.action ((d : commutator G) : G) x = (ξ d : ℂ) • x at h
    rw [hdz, hact] at h
    exact Units.ext (smul_left_injective ℂ hx h.symm)
  obtain ⟨η, hη, hHC, hRegG, _⟩ :=
    compactCentreDiscreteSeriesParameterLift (compactCartanCharacterData R) P 𝔱 h𝔱 C
      ν hReg ξ hξcont hξ χ hχ hAgree
  exact ⟨C.extendCartanForm ν η, C.isDiscreteSeriesOfParameter_extend hExp hμ h𝔱
    hHC hRegG hν hirr hπ rfl hξ hχ hη hact hAgree⟩

include C in
/-- Each regular shifted-integral parameter is realized by a discrete series on the
full group. -/
theorem discreteSeries_realization [ConnectedSpace G] (h𝔱 : R.IsCompactCartan 𝔱)
    (hExp : CompactCartanExponentialStatement D)
    (hSemi : SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} D)
    (hμ : (m.prod τ).map P.zeroGroupMultiplication = μ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (hHC : R.IsHarishChandraParameter 𝔱 lam)
    (hReg : R.IsRegularParameter 𝔱 lam) :
    ∃ π : HilbertRepresentation.{v, w} G, R.IsDiscreteSeriesOfParameter 𝔱 lam μ π := by
  let ν := lam.comp C.inclusion
  have hD := hSemi P.derived_connected P.derived_semisimple P.derived_finite_center
    m inferInstance C.cartan C.cartan_compact
  obtain ⟨σ, hσ⟩ := hD.2.1 ν
    ⟨C.isHarishChandraParameter_comp lam hHC, C.isRegularParameter_comp lam hReg⟩
  obtain ⟨hZ, hcentre⟩ := hD.2.2.2.2
  obtain ⟨ξ, _, hξ, hcentral⟩ := hcentre ν σ hσ
  obtain ⟨ψ, hψcont, hψ⟩ := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm h𝔱
    (compactCartanCharacterData R) (compactCartanRootNegation R) hReg hHC
  let hZG := R.center_le_compactCartanSubgroup 𝔱
  let χ := restrictCartanCharacterToCentre hZG ψ
  have hχ : Continuous χ := continuous_restrictCartanCharacterToCentre hZG hψcont
  have hAgree (d : B) (z : T) (hd : ((d : commutator G) : G) = (z : G)) : ξ d = χ z :=
    C.shiftedCartanCharacter_agrees hExp hψ hξ d z hd
  obtain ⟨π, hirr, hπ, heq, hact⟩ :=
    compactCentreDiscreteSeriesExtension P 𝔱 C μ m τ inferInstance hμ
      σ hσ.2.2.2.2.1 hσ.2.2.2.2.2.1 hZ ξ χ hχ hAgree hcentral
  have hη := C.isCentreCharacterDifferential_of_shiftedCartanCharacter h𝔱 hZG hψ
  have he := C.extendCartanForm_restrict h𝔱 lam
  exact ⟨π, he ▸ C.isDiscreteSeriesOfParameter_extend hExp hμ h𝔱
    (he.symm ▸ hHC) (he.symm ▸ hReg) hσ hirr hπ heq hξ hχ hη hact hAgree⟩

end Langlands.RealReductive.CompactCentreDerivedProduct.CartanData
