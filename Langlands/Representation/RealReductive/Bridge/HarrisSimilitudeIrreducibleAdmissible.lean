import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeCompact
import Langlands.Representation.RealReductive.Bridge.SimilitudeSlices
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre

/-!
# Separability and admissibility of irreducible representations of the Harris group

An irreducible Hilbert representation of a separable group acts on a separable space: the
closed span of one orbit is invariant. For the Harris similitude group, a representation
that is unitary on `⁰G` and on which the split component acts by a continuous character
becomes unitary after multiplication by the absolute value of that character on the split
part of each element. This twist does not change the invariant subspaces or the action of
the maximal compact subgroup, so the irreducible such representations are admissible.
-/

noncomputable section

open scoped InnerProductSpace
open Matrix TopologicalSpace
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive

namespace HilbertRepresentation

universe u v

/-- A topologically irreducible Hilbert representation of a separable topological group acts
on a separable space: the closed span of the orbit of a nonzero vector is a nonzero closed
invariant subspace, hence everything, and it is separable. -/
theorem separableSpace_of_isIrreducible {G : Type u} [Group G] [TopologicalSpace G]
    [SeparableSpace G] (π : HilbertRepresentation.{u, v} G) (hπ : π.IsIrreducible) :
    SeparableSpace π.Space := by
  obtain ⟨hnt, hirr⟩ := hπ
  obtain ⟨v, hv⟩ := exists_ne (0 : π.Space)
  let S : Set π.Space := Set.range fun g : G => π.action g v
  have hS : IsSeparable S :=
    isSeparable_range (π.continuous_action.comp (continuous_id.prodMk continuous_const))
  let W : Submodule ℂ π.Space := (Submodule.span ℂ S).topologicalClosure
  have hWsep : IsSeparable (W : Set π.Space) := by
    rw [Submodule.topologicalClosure_coe]
    exact hS.span.closure
  have hWinv : ∀ g : G, ∀ w ∈ W, π.action g w ∈ W := by
    intro g w hw
    have hspan : ∀ x ∈ Submodule.span ℂ S, π.action g x ∈ Submodule.span ℂ S := by
      intro x hx
      have hle : Submodule.span ℂ S ≤
          (Submodule.span ℂ S).comap (π.action g : π.Space →L[ℂ] π.Space).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨g', rfl⟩
        apply Submodule.subset_span
        exact ⟨g * g', by simp [map_mul]⟩
      exact hle hx
    change π.action g w ∈ closure (Submodule.span ℂ S : Set π.Space)
    exact map_mem_closure (π.action g).continuous hw hspan
  rcases hirr W (Submodule.isClosed_topologicalClosure _) hWinv with h | h
  · exfalso
    apply hv
    have hvW : v ∈ W := by
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨1, by simp⟩
    rw [h] at hvW
    exact (Submodule.mem_bot ℂ).mp hvW
  · rw [← isSeparable_univ_iff]
    simpa [h] using hWsep

end HilbertRepresentation

namespace Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C

/-- The split part `scalarPoint σ (scale σ g)` of an element of the Harris group, as an element
of the split component of `harrisSimilitude D C`. -/
def harrisSplitPart :
    letI : Module.Finite ℚ A := D.finite_rat
    G →* (R).splitComponent := by
  letI : Module.Finite ℚ A := D.finite_rat
  exact
    { toFun := fun g => ⟨scalarPoint σ (scale σ g), (mem_harrisSimilitude_splitComponent D C).mpr
        ⟨⟨scale σ g, scale_mem_positiveRealScalars σ g⟩, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        change scalarPoint σ (scale σ ((1 : normOne σ) : G)) = 1
        rw [scale_normOne, map_one]
      map_mul' := fun g g' => by
        apply Subtype.ext
        change scalarPoint σ (scale σ (g * g')) =
          scalarPoint σ (scale σ g) * scalarPoint σ (scale σ g')
        rw [scale_mul, map_mul] }

theorem coe_harrisSplitPart (g : G) :
    letI : Module.Finite ℚ A := D.finite_rat
    ((harrisSplitPart D C g : (R).splitComponent) : G) = scalarPoint σ (scale σ g) :=
  rfl

theorem continuous_harrisSplitPart : Continuous (harrisSplitPart D C) :=
  ((continuous_scalarPoint σ).comp (continuous_scale σ)).subtype_mk _

/-- Every element is its split part times its normalized part. -/
theorem harrisSplitPart_mul_normalized (g : G) :
    letI : Module.Finite ℚ A := D.finite_rat
    ((harrisSplitPart D C g : (R).splitComponent) : G) * (normalized σ g).val = g :=
  scalarPoint_mul_normalized σ g

/-- The normalized part of an element lies in `⁰G`. -/
theorem normalized_mem_zeroGroup (g : G) :
    letI : Module.Finite ℚ A := D.finite_rat
    (normalized σ g).val ∈ (R).zeroGroup := by
  let : Module.Finite ℚ A := D.finite_rat
  exact normOne_le_zeroGroup σ (D.realPositiveKottwitzHom C) (normalized σ g).2

/-- The split part of an element of the norm-one group is trivial. -/
theorem harrisSplitPart_normOne (g : normOne σ) : harrisSplitPart D C g.val = 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  apply Subtype.ext
  change scalarPoint σ (scale σ g.val) = 1
  rw [scale_normOne, map_one]

variable {D C}

/-- The positive factor `|χ_A(a(g))|` of a character `χ_A` of the split component, where
`a(g)` is the split part of `g`. -/
def harrisTwistFactor
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ) (g : G) : ℝ :=
  ‖((χA (harrisSplitPart D C g) : ℂˣ) : ℂ)‖

theorem harrisTwistFactor_pos
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ) (g : G) :
    0 < harrisTwistFactor χA g :=
  norm_pos_iff.mpr (Units.ne_zero _)

theorem harrisTwistFactor_mul
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ) (g g' : G) :
    harrisTwistFactor χA (g * g') = harrisTwistFactor χA g * harrisTwistFactor χA g' := by
  simp [harrisTwistFactor, map_mul]

theorem harrisTwistFactor_one
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ) :
    harrisTwistFactor χA 1 = 1 := by
  simp [harrisTwistFactor]

theorem continuous_harrisTwistFactor
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ)
    (hχA : Continuous χA) : Continuous (harrisTwistFactor χA) :=
  continuous_norm.comp (Units.continuous_val.comp (hχA.comp (continuous_harrisSplitPart D C)))

/-- The twist of a Hilbert representation by the positive character `harrisTwistFactor χA`. -/
def harrisUnitaryTwist (τ : HilbertRepresentation.{w, h} G)
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ)
    (hχA : Continuous χA) : HilbertRepresentation.{w, h} G where
  Space := τ.Space
  action :=
    { toFun := fun g => ((harrisTwistFactor χA g : ℝ) : ℂ) • τ.action g
      map_one' := by simp [harrisTwistFactor_one]
      map_mul' := fun g g' => by
        rw [harrisTwistFactor_mul, map_mul, Complex.ofReal_mul, smul_mul_smul_comm] }
  continuous_action := by
    refine (((Complex.continuous_ofReal.comp
      (continuous_harrisTwistFactor χA hχA)).comp continuous_fst).smul
        τ.continuous_action).congr ?_
    intro p
    rfl

/-- Twisting by the positive character does not change the invariant closed subspaces. -/
theorem isIrreducible_harrisUnitaryTwist (τ : HilbertRepresentation.{w, h} G)
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ)
    (hχA : Continuous χA) (hτ : τ.IsIrreducible) :
    (harrisUnitaryTwist τ χA hχA).IsIrreducible := by
  obtain ⟨hnt, hirr⟩ := hτ
  show Nontrivial τ.Space ∧ ∀ W : Submodule ℂ τ.Space, IsClosed (W : Set τ.Space) →
    (∀ (g : G), ∀ w ∈ W, ((harrisTwistFactor χA g : ℝ) : ℂ) • τ.action g w ∈ W) →
      W = ⊥ ∨ W = ⊤
  refine ⟨hnt, fun W hW hinv => hirr W hW fun g w hw => ?_⟩
  have hc : ((harrisTwistFactor χA g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (harrisTwistFactor_pos χA g).ne'
  have h1 := W.smul_mem ((harrisTwistFactor χA g : ℝ) : ℂ)⁻¹ (hinv g w hw)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

/-- A representation unitary on `⁰G` on which the split component acts by the inverse of
`χA` becomes unitary on the whole group after twisting. -/
theorem isUnitary_harrisUnitaryTwist (τ : HilbertRepresentation.{w, h} G)
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ)
    (hχA : Continuous χA)
    (hU : letI : Module.Finite ℚ A := D.finite_rat; IsUnitaryOnZeroGroup (R) τ)
    (hA : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (a : (R).splitComponent) (y : τ.Space), τ.action (a : G) y = (χA a : ℂ)⁻¹ • y) :
    (harrisUnitaryTwist τ χA hχA).IsUnitary := by
  let : Module.Finite ℚ A := D.finite_rat
  show ∀ (g : G) (x y : τ.Space),
    ⟪((harrisTwistFactor χA g : ℝ) : ℂ) • τ.action g x,
      ((harrisTwistFactor χA g : ℝ) : ℂ) • τ.action g y⟫_ℂ = ⟪x, y⟫_ℂ
  intro g x y
  let u : ℂ := (χA (harrisSplitPart D C g) : ℂ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hsplit (z : τ.Space) : τ.action g z = u⁻¹ • τ.action (normalized σ g).val z := by
    conv_lhs => rw [← harrisSplitPart_mul_normalized D C g]
    rw [map_mul]
    exact hA (harrisSplitPart D C g) (τ.action (normalized σ g).val z)
  have hn := hU ⟨(normalized σ g).val, normalized_mem_zeroGroup D C g⟩ x y
  change ⟪τ.action (normalized σ g).val x, τ.action (normalized σ g).val y⟫_ℂ = ⟪x, y⟫_ℂ at hn
  rw [inner_smul_left, inner_smul_right, hsplit x, hsplit y, inner_smul_left, inner_smul_right,
    hn]
  change (starRingEnd ℂ) (‖u‖ : ℂ) * ((‖u‖ : ℂ) * ((starRingEnd ℂ) u⁻¹ * (u⁻¹ * ⟪x, y⟫_ℂ))) =
    ⟪x, y⟫_ℂ
  have hnorm : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hcm : (starRingEnd ℂ) u * u = (‖u‖ : ℂ) ^ 2 := Complex.conj_mul' u
  rw [Complex.conj_ofReal, map_inv₀]
  calc (‖u‖ : ℂ) * ((‖u‖ : ℂ) * (((starRingEnd ℂ) u)⁻¹ * (u⁻¹ * ⟪x, y⟫_ℂ)))
      = ((‖u‖ : ℂ) ^ 2 * ((starRingEnd ℂ) u * u)⁻¹) * ⟪x, y⟫_ℂ := by
        rw [mul_inv]; ring
    _ = ⟪x, y⟫_ℂ := by rw [hcm, mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_mul]

/-- An irreducible representation of the Harris group, unitary on `⁰G`, on which the split
component acts by the inverse of a continuous character, is admissible for the maximal
compact subgroup of `harrisSimilitude D C`. -/
theorem isAdmissible_of_isIrreducible_isUnitaryOnZeroGroup
    (τ : HilbertRepresentation.{w, h} G) (hτ : τ.IsIrreducible)
    (hU : letI : Module.Finite ℚ A := D.finite_rat; IsUnitaryOnZeroGroup (R) τ)
    (χA : letI : Module.Finite ℚ A := D.finite_rat; (R).splitComponent →* ℂˣ)
    (hχA : Continuous χA)
    (hA : letI : Module.Finite ℚ A := D.finite_rat
      ∀ (a : (R).splitComponent) (y : τ.Space), τ.action (a : G) y = (χA a : ℂ)⁻¹ • y) :
    letI : Module.Finite ℚ A := D.finite_rat
    Archimedean.IsAdmissible τ.action (R).maximalCompact := by
  let : Module.Finite ℚ A := D.finite_rat
  have hT := (R).isAdmissible_of_isIrreducible_isUnitary (harrisUnitaryTwist τ χA hχA)
    (isIrreducible_harrisUnitaryTwist τ χA hχA hτ) (isUnitary_harrisUnitaryTwist τ χA hχA hU hA)
  have hK (k : (R).maximalCompact) (x : τ.Space) :
      ((harrisTwistFactor χA (k : G) : ℝ) : ℂ) • τ.action (k : G) x = τ.action (k : G) x := by
    have hk : (k : G) ∈ normOne σ := harrisSimilitude_maximalCompact_le_normOne D C k.2
    have h1 : harrisTwistFactor χA (k : G) = 1 := by
      simp [harrisTwistFactor, harrisSplitPart_normOne D C ⟨(k : G), hk⟩]
    rw [h1, Complex.ofReal_one, one_smul]
  intro d ρ hρ
  have hfin := hT d ρ hρ
  have heq : Archimedean.intertwiners τ.action (R).maximalCompact d ρ =
      Archimedean.intertwiners (harrisUnitaryTwist τ χA hχA).action (R).maximalCompact d ρ := by
    ext T
    change (∀ (k : (R).maximalCompact) (x : Fin d → ℂ), T (ρ k *ᵥ x) = τ.action (k : G) (T x)) ↔
      ∀ (k : (R).maximalCompact) (x : Fin d → ℂ),
        T (ρ k *ᵥ x) = ((harrisTwistFactor χA (k : G) : ℝ) : ℂ) • τ.action (k : G) (T x)
    simp only [hK]
  rw [heq]
  exact hfin

end Bridge

end Langlands.RealReductive
