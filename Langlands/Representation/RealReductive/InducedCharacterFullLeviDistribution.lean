import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.FullSliceRegularCharacterConjugation
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace
import Langlands.Representation.RealReductive.RegularHaar

/-! # The induced character formula for the full Levi -/

noncomputable section

open MeasureTheory
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (hP : P.leviSubgroup = ⊤)

/-- In the full Levi, the element itself serves as the single Levi conjugacy representative. -/
def fullLeviRepresentatives (g : R.zeroGroup) : Finset P.leviSubgroup :=
  {(P.fullLeviEquiv hP).symm (g : G)}

theorem isLeviClassRepresentatives_fullLevi (g : R.zeroGroup) :
    P.IsLeviClassRepresentatives g (P.fullLeviRepresentatives hP g) := by
  classical
  constructor
  · intro x hx
    rw [fullLeviRepresentatives, Finset.mem_singleton] at hx
    subst x
    refine ⟨1, ?_⟩
    change (g : G) = 1 * (g : G) * 1⁻¹
    simp
  · intro a _
    let z := (P.fullLeviEquiv hP).symm (g : G)
    refine ⟨z, ⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩
    · refine ⟨(P.fullLeviEquiv hP).symm ((a⁻¹ : R.zeroGroup) : G), ?_⟩
      change (g : G) = (a : G)⁻¹ * ((a : G) * g * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹
      group
    · intro y hy
      exact Finset.mem_singleton.mp hy.1

private theorem inducingCharacterTerm_fullLevi
    (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual) (g : R.zeroGroup) :
    P.inducingCharacterTerm Θδ ν ((P.fullLeviEquiv hP).symm (g : G)) =
      (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) * Θδ (P.fullLeviSliceEquiv hP g) := by
  classical
  let z := (P.fullLeviEquiv hP).symm (g : G)
  let m := P.fullLeviZeroGroupEquiv hP g
  have hsplit : P.splitCoord z = 0 := P.splitCoord_of_mem (m := z) m.property
  have hm : P.zeroLeviPart z = m := by
    apply Subtype.ext
    rw [P.coe_zeroLeviPart, hsplit, P.splitPartExp_zero, inv_one, mul_one]
    rfl
  have hmem : m ∈ P.zeroLevi.zeroGroup := P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _
  change (Real.sqrt |P.leviGroup.weylDiscriminant z| : ℂ) *
    (if h : P.zeroLeviPart z ∈ P.zeroLevi.zeroGroup then Θδ ⟨P.zeroLeviPart z, h⟩ else 0) *
      Complex.exp (ν (P.splitCoord z)) =
      (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) * Θδ (P.fullLeviSliceEquiv hP g)
  rw [P.fullLevi_weylDiscriminant hP z, hsplit, map_zero, Complex.exp_zero, mul_one, hm,
    dite_eq_left hmem]
  rfl

variable (hR : R.IsConnectedRealPoints)

include hR

private theorem fullLeviSlice_character_conj
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ)
    (a g : R.zeroGroup) (hg : R.IsRegular (g : G)) :
    Θδ (P.fullLeviSliceEquiv hP (a * g * a⁻¹)) = Θδ (P.fullLeviSliceEquiv hP g) := by
  let hI := connectedRealPointsInnerType 𝔸 G R hR
  let b := P.fullLeviZeroGroupEquiv hP
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  have hdisc (x : R.zeroGroup) :
      P.zeroLevi.weylDiscriminant (b x) = R.weylDiscriminant (x : G) :=
    P.fullLevi_zeroLevi_weylDiscriminant hP hI x
  have hreg : ∀ x, P.zeroLevi.IsRegular x → P.zeroLevi.IsRegular (b a * x * (b a)⁻¹) := by
    intro x hx
    obtain ⟨y, rfl⟩ := b.surjective x
    change P.zeroLevi.weylDiscriminant (b y) ≠ 0 at hx
    change P.zeroLevi.weylDiscriminant (b a * b y * (b a)⁻¹) ≠ 0
    rw [← map_inv, ← map_mul, ← map_mul, hdisc]
    change R.weylDiscriminant ((a : G) * y * (a : G)⁻¹) ≠ 0
    rwa [R.weylDiscriminant_conj hR, ← hdisc]
  have hgM : P.zeroLevi.IsRegular (b g) := by
    change P.zeroLevi.weylDiscriminant (b g) ≠ 0
    rwa [hdisc]
  have heq := P.zeroLevi.fullSliceCharacter_conj P.zeroLevi_zeroGroup_eq_top
    (P.fullLevi_zeroLevi_lieSplitComponent hP hI) hΘ (b a) hreg hgM
  change Θδ (P.zeroLeviZeroGroupEquiv.symm (b a * b g * (b a)⁻¹)) =
    Θδ (P.zeroLeviZeroGroupEquiv.symm (b g)) at heq
  rwa [← map_inv, ← map_mul, ← map_mul] at heq

/-- On the regular set the induced class function for the full Levi equals the transported
inducing character. -/
theorem inducedCharacter_eq_fullLevi
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ) (ν : P.ComplexDual)
    (g : R.zeroGroup) (hg : R.IsRegular (g : G)) :
    P.inducedCharacter Θδ ν g = Θδ (P.fullLeviSliceEquiv hP g) := by
  classical
  have h : R.IsRegular (g : G) ∧ ∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives g s :=
    ⟨hg, _, P.isLeviClassRepresentatives_fullLevi hP g⟩
  unfold inducedCharacter
  rw [dite_eq_left h]
  let s := h.2.choose
  have hs : P.IsLeviClassRepresentatives g s := h.2.choose_spec
  have hmem : (((1 : R.zeroGroup) * g * (1 : R.zeroGroup)⁻¹ : R.zeroGroup) : G) ∈
      P.leviSubgroup := hP.symm ▸ Subgroup.mem_top _
  obtain ⟨x, ⟨hx, _⟩, hxuniq⟩ := hs.2 1 hmem
  have hsx : s = {x} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hx, fun y hy => hxuniq y ⟨hy, ?_⟩⟩
    obtain ⟨a, ha⟩ := hs.1 y hy
    refine ⟨(P.fullLeviEquiv hP).symm (a : G), ?_⟩
    change (y : G) = (a : G) * (1 * (g : G) * 1⁻¹) * (a : G)⁻¹
    simp only [one_mul, inv_one, mul_one]
    exact ha
  obtain ⟨a, ha⟩ := hs.1 x hx
  let y := a * g * a⁻¹
  have hxy : x = (P.fullLeviEquiv hP).symm (y : G) := Subtype.ext ha
  have hd : R.weylDiscriminant (y : G) = R.weylDiscriminant (g : G) :=
    R.weylDiscriminant_conj hR (a : G) (g : G)
  have hne : (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hg)).ne'
  change ((Real.sqrt |R.weylDiscriminant (g : G)| : ℂ))⁻¹ *
    ∑ z ∈ s, P.inducingCharacterTerm Θδ ν z = _
  rw [hsx, Finset.sum_singleton, hxy, P.inducingCharacterTerm_fullLevi hP, hd,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact P.fullLeviSlice_character_conj hP hR hΘ a g hg

include hP in
/-- The induced character formula in distribution form when the Levi equals the full group. -/
theorem inducedCharacterDistribution_of_fullLevi
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) (hδ : δ.IsUnitary)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    {f : G → ℂ} (hf : f ∈ TestFunction R χ) :
    Integrable (fun g : R.zeroGroup => f (g : G) * P.inducedCharacter Θδ ν g) μ ∧
      HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
        (∫ g : R.zeroGroup, f (g : G) * P.inducedCharacter Θδ ν g ∂μ) := by
  obtain ⟨hi, ht⟩ :=
    P.hasTraceOn_fullLevi hP (connectedRealPointsInnerType 𝔸 G R hR) δ ν hδ hΘ μ hf
  have heq : (fun g : R.zeroGroup => f (g : G) * P.inducedCharacter Θδ ν g) =ᵐ[μ]
      fun g : R.zeroGroup => f (g : G) * Θδ (P.fullLeviSliceEquiv hP g) :=
    (R.ae_isRegular_zeroGroup hR μ).mono fun g hg =>
      congrArg (fun c : ℂ => f (g : G) * c) (P.inducedCharacter_eq_fullLevi hP hR hΘ ν g hg)
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).symm ▸ ht⟩

end Langlands.RealReductive.ParabolicPair
