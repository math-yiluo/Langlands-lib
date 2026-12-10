import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Shimura.PEL.HarrisPacketSummandRestriction

/-!
# Transfer of a Harris discrete-series summand to the identity component

This module proves `HarrisIdentityComponentTransferStatement D C`
(`harrisIdentityComponentTransfer`). For an irreducible `(𝔤, K∞)`-summand `S` of a Harris
discrete series `P` with central character `χ⁻¹`, `π = harrisIdentityComponentRepresentation`
is the action of `G⁰` on the Hilbert closure `W` of `S`. The four parts of the statement are:

* `isIrreducible_harrisIdentityComponentRepresentation`: `π` is irreducible, since its
  restriction to `H = ker ν ⊆ G⁰` is (`isTopologicallyIrreducible_harrisSummandAction`);
* `isDiscreteSeries_harrisIdentityComponentRepresentation`: `π` is unitary on `⁰G° ≃ H` and
  its coefficients of vectors finite under the Cartan fixed subgroup of `R°` are square
  integrable for `harrisIdentityComponentZeroMeasure D C μ`; such vectors are finite under the
  compact factor `K∞ ∩ ker ν` (`mem_identityComponent_maximalCompact_of_mem_harrisCompactFactor`),
  and `memLp_harrisSummandAction` applies;
* `harrisIdentityComponentSplitCharacter_spec`: the split component of `R°` consists of positive
  real scalars (`exists_harrisIdentityComponentSplitCentral_eq`), it acts on `W` by `η⁻¹` for
  `η = harrisIdentityComponentSplitCharacter D C χ`, and `η` is continuous;
* `isMultiplierOneRegularCharacter_of_isRegularCharacterFunction`: a Harris test function
  restricts to a test function of `R°` for `η` (`restrict_mem_testFunction`), so a regular
  character function of `π` on `⁰G°`, read on `H`, is a regular character function of the
  multiplier-one action `harrisSummandAction`; continuity on the regular set uses
  `isRegular_harrisIdentityComponent_of_isRegularSemisimple`.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped TensorProduct InnerProductSpace Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.Shimura
open Langlands.Shimura.KottwitzReal
open Langlands.FiniteVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G⁰" => Subgroup.connectedComponentOfOne G
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "i₁" => harrisMultiplierOneInclusion D
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "e" => harrisIdentityComponentZeroGroupEquiv D C

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩
private local instance [Module.Finite ℚ A] :
    MeasurableSpace (harrisSimilitude D C).identityComponent.zeroGroup := borel _
private local instance [Module.Finite ℚ A] :
    BorelSpace (harrisSimilitude D C).identityComponent.zeroGroup := ⟨rfl⟩

section Finite

variable [Module.Finite ℚ A]

/-! ## The compact factor and the Cartan involution -/

/-- An element of the Harris stabilizer with multiplier one is fixed by the Cartan involution
of `harrisSimilitude D C`: it commutes with `h(-i)`, and the Cartan involution is
`g ↦ ν(g)⁻¹ h(-i) g h(i)` on the algebra coordinate and `ν ↦ ν⁻¹` on the multiplier. -/
theorem harrisSimilitude_cartan_eq_of_mem_harrisCompactFactor {k : G}
    (hk : k ∈ harrisCompactFactor D C) :
    (harrisSimilitude D C).cartan k = k := by
  let Hh := D.realPositiveKottwitzHom C
  have hν : k.val.2 = 1 := hk.2
  have hνreal : (k.val.2 : ℝ) = 1 := congrArg Units.val hν
  have hcomm : (k.val.1 : ℝ ⊗[ℚ] A) * Hh.val.hom (-Complex.I) =
      Hh.val.hom (-Complex.I) * (k.val.1 : ℝ ⊗[ℚ] A) :=
    (D.mem_archimedeanCentralizer_iff C k).mp hk.1 (-Complex.I)
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ((((similitudeReal σ Hh).cartan k).val.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) = k.val.1
    rw [similitudeReal_cartan_fst_eq_smul, hνreal, inv_one, one_smul,
      ← hcomm, mul_assoc, Hh.val.hom_neg_I_mul_hom_I, mul_one]
  · change ((similitudeReal σ Hh).cartan k).val.2 = _
    rw [similitudeReal_cartan_snd, hν, inv_one]

/-- The compact factor `K∞ ∩ ker ν`, as a subgroup of `G⁰`, lies in the Cartan fixed subgroup
of the identity component. -/
theorem mem_identityComponent_maximalCompact_of_mem_harrisCompactFactor {k : G}
    (hk : k ∈ harrisCompactFactor D C) :
    (⟨k, multiplier_ker_subset_connectedComponent D C hk.2⟩ : G⁰) ∈ (R°).maximalCompact := by
  rw [RealReductiveGroup.mem_maximalCompact]
  apply Subtype.ext
  rw [coe_identityComponent_cartan]
  exact harrisSimilitude_cartan_eq_of_mem_harrisCompactFactor D C hk

/-! ## Irreducibility and square integrability -/

section Representation

variable {D C}

/-- **Irreducibility on `G⁰`**: the action of `G⁰` on the closure of an irreducible
`(𝔤, K∞)`-summand is topologically irreducible, since already its restriction to the subgroup
`H = ker ν ⊆ G⁰`, the multiplier-one action `harrisSummandAction`, is
(`isTopologicallyIrreducible_harrisSummandAction`). -/
theorem isIrreducible_harrisIdentityComponentRepresentation
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)
    (hirr : IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL)) :
    (harrisIdentityComponentRepresentation P hP hχ S hK hL).IsIrreducible := by
  have h := isTopologicallyIrreducible_harrisSummandAction P hP hχ S hK hL hirr
  refine ⟨h.1, fun U hU hUinv => h.2 U hU fun g x hx => ?_⟩
  exact hUinv ⟨g.val, multiplier_ker_subset_connectedComponent D C g.2⟩ x hx

/-- A vector of the closure that is finite under the Cartan fixed subgroup of the identity
component is finite under the compact factor `K∞ ∩ ker ν`, which it contains. -/
theorem isFiniteVector_harrisSummandCompactAction_of_mem_kFiniteVectors
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)
    (x : harrisSummandClosure P S)
    (hx : x ∈ kFiniteVectors (linearRepresentation
        (harrisIdentityComponentRepresentation P hP hχ S hK hL).action) (R°).maximalCompact) :
    IsFiniteVector (harrisSummandCompactAction P hP hχ S hK hL) x := by
  let π := harrisIdentityComponentRepresentation P hP hχ S hK hL
  have hx' : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : (R°).maximalCompact => π.action (k : G⁰) x)) := hx
  change FiniteDimensional ℂ (orbitSpan _ x)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (Set.range fun k : (R°).maximalCompact => π.action (k : G⁰) x))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let k' : (R°).maximalCompact :=
    ⟨_, mem_identityComponent_maximalCompact_of_mem_harrisCompactFactor D C k.2⟩
  change π.action (k' : G⁰) x ∈ _
  exact Submodule.subset_span ⟨k', rfl⟩

/-- **Square integrability on `⁰G°`**: the action of `G⁰` on the closure of a stable
compact-finite subspace of a Harris discrete series is a discrete series of `R°` for the
transported Haar measure. -/
theorem isDiscreteSeries_harrisIdentityComponentRepresentation
    (μ : Measure G₁) (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsDiscreteSeries μ)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S) :
    IsDiscreteSeries R° (harrisIdentityComponentRepresentation P hP.1 hχ S hK hL)
      (harrisIdentityComponentZeroMeasure D C μ) := by
  refine ⟨fun g x y => hP.1 (i₁ (e g)) x.1 y.1, fun v hv w hw => ?_⟩
  let eM : H ≃ᵐ (R°).zeroGroup := (e).symm.toHomeomorph.toMeasurableEquiv
  have hmem := memLp_harrisSummandAction P hP.1 hχ S hK hL hP.2 v w
    (isFiniteVector_harrisSummandCompactAction_of_mem_kFiniteVectors P hP.1 hχ S hK hL v hv)
    (isFiniteVector_harrisSummandCompactAction_of_mem_kFiniteVectors P hP.1 hχ S hK hL w hw)
  change MemLp _ 2 (Measure.map eM (μ.comap i₁))
  rw [eM.memLp_map_measure_iff]
  exact hmem

end Representation

/-! ## The split component -/

/-- An element of the split component of the identity component `R°` is, as an element of `G`,
in the split component of `harrisSimilitude D C`: both groups have the same Lie algebra
(`identityComponent_lieAlgebra`), the same involution `†` and the same exponential. -/
theorem coe_mem_harrisSimilitude_splitComponent {a : G⁰}
    (ha : a ∈ (R°).splitComponent) :
    (a : G) ∈ (harrisSimilitude D C).splitComponent := by
  let := moduleNormedRing (SimilitudeAmbient A)
  let R := harrisSimilitude D C
  obtain ⟨X, hX, rfl⟩ := ha
  have hlie := R.identityComponent_lieAlgebra
  have hXR : (X : SimilitudeAmbient A) ∈ R.lieAlgebra := hlie ▸ X.2
  obtain ⟨hdag, hcomm⟩ := (R°).mem_lieSplitComponent_iff_commute.mp hX
  refine ⟨⟨X, hXR⟩, R.mem_lieSplitComponent_iff_commute.mpr
    ⟨hdag, fun Y => hcomm ⟨Y, hlie.symm ▸ Y.2⟩⟩, ?_⟩
  apply R.toUnits_injective
  apply Units.ext
  rw [R.coe_toUnits_exp]
  exact ((R°).coe_toUnits_exp X).symm

/-- The split component of the identity component `R°`, as a subgroup of the centre of `G`
(`harrisSimilitude_splitComponent_le_center`). -/
def harrisIdentityComponentSplitCentral :
    (R°).splitComponent →* Subgroup.center G :=
  { toFun := fun a => ⟨((a : G⁰) : G), harrisSimilitude_splitComponent_le_center D C
      (coe_mem_harrisSimilitude_splitComponent D C a.2)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

/-- Every element of the split component of the identity component is a positive real scalar
(`mem_harrisSimilitude_splitComponent`). -/
theorem exists_harrisIdentityComponentSplitCentral_eq
    (a : (R°).splitComponent) :
    ∃ r : positiveRealScalars,
      harrisIdentityComponentSplitCentral D C a = scalarCentral σ r.1 := by
  obtain ⟨r, hr⟩ := (mem_harrisSimilitude_splitComponent D C).mp
    (coe_mem_harrisSimilitude_splitComponent D C a.2)
  exact ⟨r, Subtype.ext hr.symm⟩

/-- The character `a ↦ χ(a)` of the split component of the identity component, for a character
`χ` of the centre of `G`. -/
def harrisIdentityComponentSplitCharacter (χ : Subgroup.center G →* ℂˣ) :
    (R°).splitComponent →* ℂˣ :=
  χ.comp (harrisIdentityComponentSplitCentral D C)

section Representation

variable {D C}

/-- **The split character**: for a Harris representation with central character `χ⁻¹`, the
character `η = harrisIdentityComponentSplitCharacter D C χ` is continuous, because
`η(a)⁻¹ ⟪x, x⟫ = ⟪x, P(a) x⟫` for a nonzero vector `x`, and the split component of `R°` acts on
the closure of a stable compact-finite subspace by `η⁻¹`. -/
theorem harrisIdentityComponentSplitCharacter_spec
    (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S) :
    Continuous (harrisIdentityComponentSplitCharacter D C χ) ∧
      ∀ (a : (R°).splitComponent)
        (x : (harrisIdentityComponentRepresentation P hP hχ S hK hL).Space),
        (harrisIdentityComponentRepresentation P hP hχ S hK hL).action (a : G⁰) x =
          (↑((harrisIdentityComponentSplitCharacter D C χ a)⁻¹) : ℂ) • x := by
  let η := harrisIdentityComponentSplitCharacter D C χ
  let ζ := harrisIdentityComponentSplitCentral D C
  have hact (a : (R°).splitComponent) (x : P.Space) :
      P.action ((a : G⁰) : G) x = (↑((η a)⁻¹) : ℂ) • x :=
    hχ (ζ a) x
  refine ⟨?_, fun a x => Subtype.ext (hact a x.1)⟩
  have : Nontrivial P.Space := P.irreducible.1
  obtain ⟨x, hx⟩ := exists_ne (0 : P.Space)
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have hcont : Continuous fun p : G × P.Space => P.action p.1 p.2 := P.continuous_action
  have hc1 : Continuous fun a : (R°).splitComponent => (↑((η a)⁻¹) : ℂ) := by
    have he : (fun a : (R°).splitComponent => (↑((η a)⁻¹) : ℂ)) =
        fun a : (R°).splitComponent => ⟪x, P.action ((a : G⁰) : G) x⟫_ℂ / ⟪x, x⟫_ℂ := by
      funext a
      rw [hact a x, inner_smul_right, mul_div_cancel_right₀ _ hxx]
    rw [he]
    exact (continuous_const.inner (hcont.comp
      ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const))).div_const _
  refine Units.continuous_iff.mpr ⟨?_, hc1⟩
  have hc2 : Continuous fun a : (R°).splitComponent => ((↑((η a)⁻¹) : ℂ))⁻¹ :=
    hc1.inv₀ fun a => Units.ne_zero _
  have he : (Units.val ∘ η) = fun a : (R°).splitComponent => ((↑((η a)⁻¹) : ℂ))⁻¹ := by
    funext a
    simp
  exact he ▸ hc2

end Representation

/-! ## Test functions -/

omit [Module.Finite ℚ A] in
/-- The inclusion `⁰G° ≃ H → G₁` is a closed embedding. -/
theorem isClosedEmbedding_harrisIdentityComponentZeroGroup_normOne :
    Topology.IsClosedEmbedding (fun g : (R°).zeroGroup => i₁ (e g)) := by
  refine Topology.IsClosedEmbedding.comp ?_ (e).toHomeomorph.isClosedEmbedding
  refine ⟨(isOpenEmbedding_harrisMultiplierOneInclusion D).isEmbedding, ?_⟩
  have hrange : Set.range (i₁) = {g : G₁ | multiplier σ g.val = 1} := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hg
      exact ⟨⟨g.val, hg⟩, Subtype.ext rfl⟩
  rw [hrange]
  exact isClosed_eq ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp
    continuous_subtype_val) continuous_const

omit [Module.Finite ℚ A] in
/-- The restriction to `⁰G°` of a Harris test function has compact support. -/
theorem hasCompactSupport_restrict {χ : Subgroup.center G →* ℂˣ}
    (f : KottwitzReal.TestFunction σ χ) :
    HasCompactSupport (fun g : (R°).zeroGroup => f.toFun ((g : G⁰) : G)) := by
  have h1 := f.compact.comp_isClosedEmbedding
    (isClosedEmbedding_harrisIdentityComponentZeroGroup_normOne D C)
  exact h1

/-- The restriction to `G⁰` of a Harris test function is equivariant under the split component
of `R°` for the character `harrisIdentityComponentSplitCharacter D C χ`. -/
theorem restrict_equivariant {χ : Subgroup.center G →* ℂˣ}
    (f : KottwitzReal.TestFunction σ χ) (a : (R°).splitComponent) (g : G⁰) :
    f.toFun (((a * g : G⁰)) : G) =
      (harrisIdentityComponentSplitCharacter D C χ a : ℂ) * f.toFun g := by
  obtain ⟨r, hr⟩ := exists_harrisIdentityComponentSplitCentral_eq D C a
  have ha : ((a : G⁰) : G) = scalarPoint σ r.1 := congrArg Subtype.val hr
  have h1 : (((a * g : G⁰)) : G) = scalarPoint σ r.1 * (g : G) := by
    rw [Subgroup.coe_mul, ha]
  have h2 : (harrisIdentityComponentSplitCharacter D C χ a : ℂ) =
      (χ (scalarCentral σ r.1) : ℂ) := by
    change (χ (harrisIdentityComponentSplitCentral D C a) : ℂ) = _
    rw [hr]
  rw [h1, h2]
  exact f.equivariant r g

/-- **Restriction of Harris test functions**: the restriction to `G⁰` of a Harris test function
`f` for the central character `χ` is a test function of the identity component `R°` for the
character `harrisIdentityComponentSplitCharacter D C χ` of its split component. Smoothness for
the exponential charts follows from smoothness in the linear coordinates of `ℝ ⊗[ℚ] A`, as in
`contMDiff_of_isSmoothReal`; compact support on `⁰G°` from compact support on `G₁` and the
closed embedding `⁰G° ≃ H → G₁`; equivariance from that of `f` under positive real scalars. -/
theorem restrict_mem_testFunction {χ : Subgroup.center G →* ℂˣ}
    (f : KottwitzReal.TestFunction σ χ) :
    (fun g : G⁰ => f.toFun g) ∈
      RealReductive.TestFunction R° (harrisIdentityComponentSplitCharacter D C χ) := by
  refine (mem_testFunction R°).mpr ⟨?_, ?_, ?_⟩
  · let := moduleNormedRing (SimilitudeAmbient A)
    let := moduleNormedAlgebra (SimilitudeAmbient A)
    let := (R°).expChartedSpace
    let c := AlgebraInvolution.realLinearCoordinates A
    let L : SimilitudeAmbient A →L[ℝ] (Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) :=
      LinearMap.toContinuousLinearMap
        (c.toLinearMap ∘ₗ
          (SimilitudeAmbient.fst : SimilitudeAmbient A →ₐ[ℝ] ℝ ⊗[ℚ] A).toLinearMap)
    have hL : ContMDiff 𝓘(ℝ, (R°).lieAlgebra)
        𝓘(ℝ, Fin (Module.finrank ℝ (ℝ ⊗[ℚ] A)) → ℝ) ∞
        (fun g : G⁰ => c (g : G).realElement) :=
      L.contDiff.contMDiff.comp (contMDiff_coe_toUnits (R°))
    intro g₀
    obtain ⟨Ω, F₀, hΩ, hg₀, hF, hfF⟩ := f.smooth.isSmoothIn (g₀ : G)
    have hU : (fun g : G⁰ => c (g : G).realElement) ⁻¹' Ω ∈ 𝓝 g₀ :=
      (hΩ.preimage hL.continuous).mem_nhds hg₀
    have hFg : ContMDiffAt 𝓘(ℝ, (R°).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun g : G⁰ => F₀ (c (g : G).realElement)) g₀ :=
      (hF.contDiffAt (hΩ.mem_nhds hg₀)).contMDiffAt.comp g₀ (hL g₀)
    exact hFg.congr_of_eventuallyEq (Filter.mem_of_superset hU fun g hg => hfF (g : G) hg)
  · exact hasCompactSupport_restrict D C f
  · exact restrict_equivariant D C f

/-! ## Regular character functions -/

section Representation

variable {D C}

/-- **Transfer of regular character functions**, given that Harris regular semisimple points of
`H` are regular in `R°`: a regular character function `Θ` of the action of `G⁰` on the closure
of a stable compact-finite subspace, read on `H ≃ ⁰G°`, is a regular character function of the
multiplier-one action `harrisSummandAction`. A Harris test function restricts to a test
function of `R°` (`restrict_mem_testFunction`), and the integrals over `⁰G°` against the
transported measure are the integrals over `H` against the restricted measure. -/
theorem isMultiplierOneRegularCharacter_of_isRegularCharacterFunction
    (hreg : ∀ g : H, IsRegularSemisimple D C g.val →
        (R°).IsRegular (((e).symm g : (R°).zeroGroup) : G⁰))
    (μ : Measure G₁) (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
    {χ : Subgroup.center G →* ℂˣ} (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹)
    (S : Submodule ℂ P.finitePart.toSubmodule)
    (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)
    (Θ : (R°).zeroGroup → ℂ)
    (hΘ : IsRegularCharacterFunction (harrisIdentityComponentRepresentation P hP hχ S hK hL)
        (harrisIdentityComponentSplitCharacter D C χ) (harrisIdentityComponentZeroMeasure D C μ)
        Θ) :
    IsMultiplierOneRegularCharacter D C (fun g => harrisSummandAction P hP hχ S hK hL g) μ χ
      (fun g => Θ ((e).symm g)) := by
  let eM : H ≃ᵐ (R°).zeroGroup := (e).symm.toHomeomorph.toMeasurableEquiv
  have hμ₀ : harrisIdentityComponentZeroMeasure D C μ = Measure.map eM (μ.comap i₁) := rfl
  refine ⟨hΘ.1.comp (e).symm.continuous.continuousOn fun g hg => hreg g hg, fun f _ => ?_⟩
  have hf := restrict_mem_testFunction D C f
  have hint := hΘ.2.1 _ hf
  obtain ⟨T, hT, htr, hT'⟩ := hΘ.2.2 _ hf
  rw [hμ₀] at hint htr hT'
  rw [integral_map_equiv] at htr
  refine ⟨(integrable_map_equiv eM _).mp hint, T, hT, htr, fun x => ⟨?_, ?_⟩⟩
  · exact (integrable_map_equiv eM _).mp (hT' x).1
  · exact (hT' x).2.trans (integral_map_equiv eM _)

end Representation

end Finite

/-- **Transfer of a Harris discrete-series summand to the identity component**
(`HarrisIdentityComponentTransferStatement`): for an irreducible `(𝔤, K∞)`-summand `S` of a
Harris discrete series with central character `χ⁻¹`, the action of `G⁰` on the closure of `S`
is irreducible, a discrete series of `R°` for the transported Haar measure, its split
component acts by `η⁻¹` for the continuous character `η = χ` of the positive real scalars, and
its regular character functions read on `H` are regular character functions of the
multiplier-one action. -/
theorem harrisIdentityComponentTransfer :
    HarrisIdentityComponentTransferStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro χ μ _ P hP hχ S hK hL hirr π μ₀
  obtain ⟨hcont, hact⟩ := harrisIdentityComponentSplitCharacter_spec P hP.1 hχ S hK hL
  exact ⟨isIrreducible_harrisIdentityComponentRepresentation P hP.1 hχ S hK hL hirr,
    isDiscreteSeries_harrisIdentityComponentRepresentation μ P hP hχ S hK hL,
    harrisIdentityComponentSplitCharacter D C χ, hcont, hact, fun Θ hΘ =>
      isMultiplierOneRegularCharacter_of_isRegularCharacterFunction
        (fun _ hg => isRegular_harrisIdentityComponent_of_isRegularSemisimple D C hg)
        μ P hP.1 hχ S hK hL Θ hΘ⟩

end Langlands.RealReductive.Bridge
