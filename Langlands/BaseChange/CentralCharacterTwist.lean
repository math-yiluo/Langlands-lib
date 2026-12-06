import Langlands.BaseChange.CentralQuotientUnfolding
import Langlands.BaseChange.CharacterFunction
import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.CentralCharacterOrbitalIntegral

/-!
# Central character twists of test functions and character functions

For a group `G` with centre `Z`, a character `χ` of `Z` and a measure `μZ` on `Z`, the
`χ`-twisted central average of a function `φ` on `G` is
`centralTwist χ μZ φ y = ∫_Z χ(z) φ(z y) dμZ(z)`, and its orbital average over `G / Z` for a
measure `μQ` is
`centralOrbitalAverage χ μZ μQ φ x = ∫_{G/Z} centralTwist χ μZ φ (out q · x · (out q)⁻¹) dμQ(q)`.
For right-invariant measures both transform by `χ⁻¹` under central translation, and the orbital
average is a class function.

For `GL_n(F)`: the central character of an irreducible square-integrable representation is
unitary with open kernel, hence continuous; every irreducible admissible representation has a
measurable character function that is constant near every regular semisimple element. For an
admissible representation (irreducibility is not needed), a character function constant near
every regular semisimple element is invariant under conjugation at the regular semisimple
elements, and, if the representation has a central character, transforms by it at the regular
elliptic elements. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Langlands.QuotientIntegration

universe u uV

section Conjugation

variable {G : Type*} [Group G]

/-- Conjugation by `a w` with `w` central is conjugation by `a`. -/
theorem conj_mul_center (a x : G) (w : Subgroup.center G) :
    a * w.val * x * (a * w.val)⁻¹ = a * x * a⁻¹ := by
  have hw : w.val * x = x * w.val := (Subgroup.mem_center_iff.mp w.property x).symm
  rw [mul_inv_rev, mul_assoc a w.val x, hw]
  group

/-- Conjugation commutes with multiplication by a central element. -/
theorem conj_center_mul (a x : G) (w : Subgroup.center G) :
    a * (w.val * x) * a⁻¹ = w.val * (a * x * a⁻¹) := by
  have hw : a * w.val = w.val * a := (Subgroup.mem_center_iff.mp w.property a)
  rw [← mul_assoc, hw]
  group

end Conjugation

section General

variable {G : Type*} [Group G] [MeasurableSpace (Subgroup.center G)]

/-- The `χ`-twisted central average `y ↦ ∫_Z χ(z) φ(z y) dμZ(z)` of a function `φ` on `G`. -/
def centralTwist (χ : Subgroup.center G →* ℂˣ) (μZ : Measure (Subgroup.center G))
    (φ : G → ℂ) (y : G) : ℂ :=
  ∫ z, (χ z : ℂ) * φ (z.val * y) ∂μZ

/-- The orbital average over `G / Z` of the `χ`-twisted central average of `φ`:
`x ↦ ∫_{G/Z} ∫_Z χ(z) φ(z · out q · x · (out q)⁻¹) dμZ(z) dμQ(q)`. -/
def centralOrbitalAverage [MeasurableSpace (G ⧸ Subgroup.center G)]
    (χ : Subgroup.center G →* ℂˣ) (μZ : Measure (Subgroup.center G))
    (μQ : Measure (G ⧸ Subgroup.center G)) (φ : G → ℂ) (x : G) : ℂ :=
  ∫ q, centralTwist χ μZ φ (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ

variable [MeasurableMul (Subgroup.center G)]

/-- If multiplication on the centre `Z` is measurable and `μZ` is right invariant, the twisted
central average transforms by `χ⁻¹` under left multiplication by the centre. -/
theorem centralTwist_center_mul (χ : Subgroup.center G →* ℂˣ)
    (μZ : Measure (Subgroup.center G)) [μZ.IsMulRightInvariant] (φ : G → ℂ)
    (w : Subgroup.center G) (y : G) :
    centralTwist χ μZ φ (w.val * y) = (χ w : ℂ)⁻¹ * centralTwist χ μZ φ y := by
  unfold centralTwist
  have h := integral_mul_right_eq_self (μ := μZ)
    (fun z : Subgroup.center G => (χ (z * w⁻¹) : ℂ) * φ (z.val * y)) w
  simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel, mul_one] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

/-- If multiplication on the centre `Z` is measurable and `μZ` is right invariant, the twisted
central average transforms by `χ⁻¹` under right multiplication by the centre. -/
theorem centralTwist_mul_center (χ : Subgroup.center G →* ℂˣ)
    (μZ : Measure (Subgroup.center G)) [μZ.IsMulRightInvariant] (φ : G → ℂ)
    (w : Subgroup.center G) (y : G) :
    centralTwist χ μZ φ (y * w.val) = (χ w : ℂ)⁻¹ * centralTwist χ μZ φ y := by
  rw [Subgroup.mem_center_iff.mp w.property y, centralTwist_center_mul]

variable [MeasurableSpace (G ⧸ Subgroup.center G)]

/-- If multiplication on the centre `Z` is measurable and `μZ` is right invariant, the central
orbital average transforms by `χ⁻¹` under left multiplication by the centre. -/
theorem centralOrbitalAverage_center_mul (χ : Subgroup.center G →* ℂˣ)
    (μZ : Measure (Subgroup.center G)) [μZ.IsMulRightInvariant]
    (μQ : Measure (G ⧸ Subgroup.center G)) (φ : G → ℂ) (w : Subgroup.center G) (x : G) :
    centralOrbitalAverage χ μZ μQ φ (w.val * x) =
      (χ w : ℂ)⁻¹ * centralOrbitalAverage χ μZ μQ φ x := by
  unfold centralOrbitalAverage
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [conj_center_mul, centralTwist_center_mul]

/-- If multiplication on the centre `Z` is measurable and `μZ` is right invariant, the central
orbital average transforms by `χ⁻¹` under right multiplication by the centre. -/
theorem centralOrbitalAverage_mul_center (χ : Subgroup.center G →* ℂˣ)
    (μZ : Measure (Subgroup.center G)) [μZ.IsMulRightInvariant]
    (μQ : Measure (G ⧸ Subgroup.center G)) (φ : G → ℂ) (w : Subgroup.center G) (x : G) :
    centralOrbitalAverage χ μZ μQ φ (x * w.val) =
      (χ w : ℂ)⁻¹ * centralOrbitalAverage χ μZ μQ φ x := by
  rw [Subgroup.mem_center_iff.mp w.property x, centralOrbitalAverage_center_mul]

omit [MeasurableMul (Subgroup.center G)] in
/-- If multiplication on `G / Z` is measurable and `μQ` is right invariant, the central orbital
average is a class function. -/
theorem centralOrbitalAverage_conj [MeasurableMul (G ⧸ Subgroup.center G)]
    (χ : Subgroup.center G →* ℂˣ) (μZ : Measure (Subgroup.center G))
    (μQ : Measure (G ⧸ Subgroup.center G)) [μQ.IsMulRightInvariant] (φ : G → ℂ) (g x : G) :
    centralOrbitalAverage χ μZ μQ φ (g * x * g⁻¹) = centralOrbitalAverage χ μZ μQ φ x := by
  unfold centralOrbitalAverage
  let H : G ⧸ Subgroup.center G → ℂ := fun q =>
    centralTwist χ μZ φ (Quotient.out q * x * (Quotient.out q)⁻¹)
  have hH : ∀ q : G ⧸ Subgroup.center G,
      centralTwist χ μZ φ (Quotient.out q * (g * x * g⁻¹) * (Quotient.out q)⁻¹) =
        H (q * QuotientGroup.mk g) := by
    intro q
    have hq : q * QuotientGroup.mk g =
        (QuotientGroup.mk (Quotient.out q * g) : G ⧸ Subgroup.center G) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) (Quotient.out q * g)
    change _ = centralTwist χ μZ φ (Quotient.out (q * QuotientGroup.mk g) * x *
      (Quotient.out (q * QuotientGroup.mk g))⁻¹)
    rw [hq, hw, conj_mul_center]
    congr 1
    group
  simp only [hH]
  exact integral_mul_right_eq_self H (QuotientGroup.mk g)

end General

section CentralCharacter

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- For a topological group, a character of the centre with open kernel is continuous (indeed
locally constant) as a complex-valued function. -/
theorem continuous_centralCharacter_of_isOpen_ker [IsTopologicalGroup G]
    (χ : Subgroup.center G →* ℂˣ) (hχ : IsOpen (χ.ker : Set (Subgroup.center G))) :
    Continuous fun z : Subgroup.center G => (χ z : ℂ) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  have hopen : IsOpen ((fun z => z₀⁻¹ * z) ⁻¹' (χ.ker : Set (Subgroup.center G))) :=
    hχ.preimage (continuous_const.mul continuous_id)
  have hmem : z₀ ∈ (fun z => z₀⁻¹ * z) ⁻¹' (χ.ker : Set (Subgroup.center G)) := by
    simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe, one_mem]
  have hev : ∀ᶠ z in nhds z₀, (χ z : ℂ) = (χ z₀ : ℂ) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hk : χ (z₀⁻¹ * z) = 1 := hz
    rw [map_mul, map_inv, inv_mul_eq_one] at hk
    rw [hk]
  exact continuousAt_const.congr (hev.mono fun z hz => hz.symm)

end CentralCharacter

section GeneralLinear

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The central character of an irreducible square-integrable representation of `GL_n(F)` is
unitary and has open kernel. -/
theorem centralCharacter_unitary_of_isSquareIntegrable
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hirr : π.IsIrreducible)
    (hπ : IsSquareIntegrable π) (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (hχ : HasCentralCharacterRep π χ) :
    (∀ z, ‖(χ z : ℂ)‖ = 1) ∧ IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))) := by
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨-, c, -⟩ := hπ μ
  have : Nontrivial V := by
    have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule π).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have heq : χ = c.character := by
    ext z
    have h1 := hχ z v
    rw [c.acts z v] at h1
    have h2 : ((c.character z : ℂ) - (χ z : ℂ)) • v = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hv
  rw [heq]
  exact ⟨c.norm_eq_one, c.isOpen_ker⟩

/-- Every irreducible admissible representation of `GL_n(F)` (`F` of characteristic zero) has a
Borel measurable character function that is constant near every regular semisimple element:
the character function of `characterLocalIntegrability`, replaced by `0` off the regular
semisimple set. -/
theorem exists_measurable_characterFunction [CharZero F]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    ∀ (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∃ Θ : GeneralLinear n F → ℂ, IsCharacterFunction ρ hρ Θ ∧
        (∀ g : GeneralLinear n F, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g) ∧
        Measurable Θ := by
  classical
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro ρ hρ hirr
  obtain ⟨Θ₀, hΘ₀, hloc₀⟩ := characterLocalIntegrability.{u, uV} F n ρ hρ hirr
  obtain ⟨hSopen, hSnull⟩ := regularSemisimpleOpenConull.{u} F n
  let S : Set (GeneralLinear n F) := {g | IsRegularSemisimple g}
  have hS : IsOpen S := hSopen
  refine ⟨S.indicator Θ₀, ?_, ?_, ?_⟩
  · refine hΘ₀.congr_ae fun μ _ => ?_
    have hmem : S ∈ ae μ := by
      rw [mem_ae_iff]
      exact hSnull μ
    filter_upwards [hmem] with x hx
    rw [Set.indicator_of_mem hx]
  · intro g hg
    filter_upwards [hloc₀ g hg, hS.mem_nhds hg] with x hx hxS
    rw [Set.indicator_of_mem hxS, Set.indicator_of_mem (show g ∈ S from hg), hx]
  · have hcont : ContinuousOn Θ₀ S := fun g hg =>
      (continuousAt_const.congr ((hloc₀ g hg).mono fun x hx => hx.symm)).continuousWithinAt
    have hm := hcont.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hS.measurableSet
    have hEq : S.indicator Θ₀ = S.piecewise Θ₀ (fun _ => 0) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hEq]
    exact hm

/-- Let `F` have characteristic zero. A character function of an admissible representation of
`GL_n(F)` that is constant near every regular semisimple element is invariant under conjugation
at the regular semisimple elements. -/
theorem characterFunction_conj_of_isRegularSemisimple [CharZero F]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ)
      (Θ : GeneralLinear n F → ℂ), IsCharacterFunction ρ hρ Θ →
      (∀ g : GeneralLinear n F, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g) →
      ∀ (a y : GeneralLinear n F), IsRegularSemisimple y → IsRegularSemisimple (a * y * a⁻¹) →
        Θ (a * y * a⁻¹) = Θ y := by
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro ρ hρ Θ hΘ hloc a y hy hay
  have h := (hΘ.hasCharacterValue (hloc y hy)).conjugate a⁻¹
  rw [inv_inv] at h
  exact (hΘ.hasCharacterValue (hloc _ hay)).unique h

/-- Let `F` have characteristic zero. A character function of an admissible representation of
`GL_n(F)` with central character `χ` (`HasCentralCharacterRep`), constant near every regular
semisimple element, satisfies `Θ(z y) = χ(z) Θ(y)` at every regular elliptic `y`. -/
theorem characterFunction_center_mul_of_isRegularElliptic [CharZero F]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ)
      (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ), HasCentralCharacterRep ρ χ →
      ∀ (Θ : GeneralLinear n F → ℂ), IsCharacterFunction ρ hρ Θ →
      (∀ g : GeneralLinear n F, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g) →
      ∀ (z : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F), IsRegularElliptic y →
        Θ (z.val * y) = (χ z : ℂ) * Θ y := by
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro ρ hρ χ hχ Θ hΘ hloc z y hy
  have hzy : IsRegularElliptic (z.val * y) := isRegularElliptic_center_mul hy z
  have h := hasCharacterValue_mul_left_of_scalar
    (hΘ.hasCharacterValue (hloc y hy.isRegularSemisimple)) (hχ z)
  exact (hΘ.hasCharacterValue (hloc _ hzy.isRegularSemisimple)).unique h

end GeneralLinear

section LibraryForms

variable {F : Type*} [Field F] {n : ℕ} [MeasurableSpace (Subgroup.center (GeneralLinear n F))]

/-- For `G = GL_n(F)`, `centralTwist` is the Library's `centralAverage`. -/
theorem centralTwist_eq_centralAverage (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) (h : GeneralLinear n F → ℂ) :
    centralTwist χ μZ h = centralAverage χ μZ h :=
  rfl

/-- For `G = GL_n(F)`, `centralOrbitalAverage` is the Library's `centralOrbitalIntegral`. -/
theorem centralOrbitalAverage_eq_centralOrbitalIntegral
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μZ : Measure (Subgroup.center (GeneralLinear n F)))
    (μQ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    (h : GeneralLinear n F → ℂ) :
    centralOrbitalAverage χ μZ μQ h = centralOrbitalIntegral χ μZ μQ h :=
  rfl

end LibraryForms

end Langlands.BaseChange
