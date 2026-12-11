import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeCoefficientRescaling
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.TemperedLpXiProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Spherical bounds for pairs of induced sections -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped ComplexConjugate InnerProductSpace

open private isUnitary_of_temperedInducing normalizedInductionEmbed_injective isOrbitFinite_eval_one
  from Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "K" => R.maximalCompact
local notation "Kₘ" => P.zeroLevi.maximalCompact
local notation "V" => kFiniteVectors (linearRepresentation σ.action) Kₘ

theorem isTemperedXi_of_temperedInducing (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) (d : P.zeroLevi.IwasawaCoordinates) :
    IsTemperedXi P.zeroLevi σ d := by
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨μ, hμ, ht⟩ := hσ.2
  have hL := P.leviGroup_isInnerType adjointTorusCentralizerStatement hR
  exact (temperedLpXi 𝔸 P.zeroLeviSubgroup P.zeroLevi (P.zeroLevi_isInnerType hL)
    μ hμ d σ hσ.1 (P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hσ.1
      (isUnitary_of_temperedInducing P σ hσ))).mp ht

private theorem exists_compactValueSpace (F : P.normalizedInductionSmooth σ ν)
    (hF : P.normalizedInductionEmbed σ ν F ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    ∃ B : Submodule ℂ σ.Space, FiniteDimensional ℂ B ∧ B ≤ V ∧ ∀ k : K, F.val k ∈ B := by
  let π := P.normalizedInduction σ ν
  let E := P.normalizedInductionEmbed σ ν
  let T := P.normalizedInductionTranslation σ ν
  let S := Submodule.span ℂ (Set.range fun k : K => T (k : G) F)
  let W := Submodule.span ℂ (Set.range fun k : K => π.action (k : G) (E F))
  let : FiniteDimensional ℂ W := hF.1
  have hSW : ∀ f ∈ S, E f ∈ W := by
    change S ≤ W.comap E
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k, P.normalizedInduction_action_embed σ ν (k : G) F⟩
  let e : S →ₗ[ℂ] W := E.restrict hSW
  have he : Function.Injective e := by
    intro x y heq
    have hE : E x.val = E y.val := congrArg (fun z : W => z.val) heq
    exact Subtype.ext (normalizedInductionEmbed_injective P σ ν hE)
  have : FiniteDimensional ℂ S := FiniteDimensional.of_injective e he
  let ev : P.normalizedInductionSmooth σ ν →ₗ[ℂ] σ.Space := (LinearMap.proj 1).comp
    (P.normalizedInductionSmooth σ ν).subtype
  refine ⟨S.map ev, inferInstance, ?_, ?_⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hFk : E (T (k : G) F) ∈ harishChandraSpace R π.toFrechet := by
      rw [← P.normalizedInduction_action_embed σ ν (k : G) F]
      exact (harishChandraKAction R π.toFrechet k ⟨E F, hF⟩).property
    exact isOrbitFinite_eval_one P σ ν (T (k : G) F) hFk
  · intro k
    refine Submodule.mem_map.mpr ⟨T (k⁻¹ : K) F, Submodule.subset_span ⟨k⁻¹, rfl⟩, ?_⟩
    change F.val ((↑(k⁻¹) : G)⁻¹ * 1) = _
    rw [Subgroup.coe_inv, inv_inv, mul_one]

private theorem norm_coefficient_le_on_finiteSubspaces (d : P.zeroLevi.IwasawaCoordinates)
    (hσ : IsTemperedXi P.zeroLevi σ d)
    (B C : Submodule ℂ σ.Space) [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    (hB : B ≤ V) (hC : C ≤ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : B) (y : C) (g : P.zeroLevi.zeroGroup),
      ‖⟪(x : σ.Space), σ.action (g : P.zeroLeviSubgroup) y⟫_ℂ‖ ≤
        M * ‖x‖ * ‖y‖ * RealReductiveGroup.sphericalXi d (g : P.zeroLeviSubgroup) := by
  classical
  let b := stdOrthonormalBasis ℂ B
  let c := stdOrthonormalBasis ℂ C
  choose D hD hcoeff using fun i j =>
    hσ.exists_nonneg_norm_coefficient_le (hB (b i).property) (hC (c j).property)
  refine ⟨∑ i, ∑ j, D i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j, ?_⟩
  intro x y g
  have hx : (x : σ.Space) = ∑ i, b.repr x i • (b i : σ.Space) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg B.subtype (b.sum_repr x).symm
  have hy : (y : σ.Space) = ∑ j, c.repr y j • (c j : σ.Space) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg C.subtype (c.sum_repr y).symm
  let ξ := RealReductiveGroup.sphericalXi d (g : P.zeroLeviSubgroup)
  have hξ : 0 ≤ ξ := (RealReductiveGroup.sphericalXi_pos d _).le
  calc
    _ = ‖∑ i, ∑ j, conj (b.repr x i) * (c.repr y j *
        ⟪(b i : σ.Space), σ.action (g : P.zeroLeviSubgroup) (c j : σ.Space)⟫_ℂ)‖ := by
      rw [hx, hy, map_sum, sum_inner]
      simp only [map_smul, inner_sum, inner_smul_left, inner_smul_right]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ac_rfl
    _ ≤ ∑ i, ∑ j, ‖b.repr x i‖ * (‖c.repr y j‖ *
        ‖⟪(b i : σ.Space), σ.action (g : P.zeroLeviSubgroup) (c j : σ.Space)⟫_ℂ‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      simpa only [norm_mul, Complex.norm_conj] using norm_sum_le Finset.univ
        (fun j => conj (b.repr x i) * (c.repr y j *
          ⟪(b i : σ.Space), σ.action (g : P.zeroLeviSubgroup) (c j : σ.Space)⟫_ℂ))
    _ ≤ ∑ i, ∑ j, D i j * ‖x‖ * ‖y‖ * ξ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hb : ‖b.repr x i‖ ≤ ‖x‖ := by
        rw [b.repr_apply_apply, ← one_mul ‖x‖, ← b.orthonormal.norm_eq_one i]
        exact norm_inner_le_norm _ _
      have hc : ‖c.repr y j‖ ≤ ‖y‖ := by
        rw [c.repr_apply_apply, ← one_mul ‖y‖, ← c.orthonormal.norm_eq_one j]
        exact norm_inner_le_norm _ _
      calc
        _ ≤ ‖x‖ * (‖y‖ * (D i j * ξ)) := by gcongr; exact hcoeff i j g
        _ = _ := by ring
    _ = _ := by simp only [ξ, Finset.sum_mul]

/-- The two compact restrictions of Harish-Chandra sections admit a uniform tempered
coefficient bound on the zero Levi. -/
theorem exists_uniform_compactValueXiBound (d : P.zeroLevi.IwasawaCoordinates)
    (hσ : IsTemperedXi P.zeroLevi σ d) (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (hF₁ : P.normalizedInductionEmbed σ ν F₁ ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hF₂ : P.normalizedInductionEmbed σ ν F₂ ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k₂ k₁ : K) (g : P.zeroLeviSubgroup),
      ‖⟪F₂.val k₂, σ.action g (F₁.val k₁)⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi d g := by
  obtain ⟨B, hBfin, hB, hval₂⟩ := P.exists_compactValueSpace σ ν F₂ hF₂
  obtain ⟨D, hDfin, hD, hval₁⟩ := P.exists_compactValueSpace σ ν F₁ hF₁
  obtain ⟨M, hM, hcoeff⟩ := P.norm_coefficient_le_on_finiteSubspaces σ d hσ B D hB hD
  have hnorm (F : P.normalizedInductionSmooth σ ν) :
      ∃ U : ℝ, 0 ≤ U ∧ ∀ k : K, ‖F.val k‖ ≤ U := by
    have hf := ((continuous_of_mem_normalizedInductionSmooth F.property).comp
      (continuous_subtype_val : Continuous ((↑) : K → G))).norm
    obtain ⟨U, hU⟩ := (isCompact_range hf).bddAbove
    exact ⟨max 0 U, le_max_left _ _, fun k => (hU ⟨k, rfl⟩).trans (le_max_right _ _)⟩
  obtain ⟨U₂, hU₂, hnorm₂⟩ := hnorm F₂
  obtain ⟨U₁, hU₁, hnorm₁⟩ := hnorm F₁
  refine ⟨M * U₂ * U₁, by positivity, fun k₂ k₁ g => ?_⟩
  let g₀ : P.zeroLevi.zeroGroup := ⟨g, by simp only [P.zeroLevi_zeroGroup_eq_top, Subgroup.mem_top]⟩
  have h := hcoeff ⟨F₂.val k₂, hval₂ k₂⟩ ⟨F₁.val k₁, hval₁ k₁⟩ g₀
  apply h.trans
  have hξ := (RealReductiveGroup.sphericalXi_pos d g).le
  gcongr
  exacts [hnorm₂ k₂, hnorm₁ k₁]

/-- The zero-Levi component of the chosen compact-inducing factorization. -/
def inductionZeroLeviPart (g : G) : P.zeroLeviSubgroup :=
  P.zeroLeviPart (P.inducingLevi (P.inducingPart g))

private theorem section_value_eq (F : P.normalizedInductionSmooth σ ν) (g : G) :
    F.val g =
      Complex.exp (-(ν (P.inductionSplitCoord g) + (P.rho (P.inductionSplitCoord g) : ℂ))) •
        σ.action (P.inductionZeroLeviPart g)⁻¹ (F.val (P.compactPart g)) := by
  have hg := P.compactPart_mul_inducingPart g
  calc
    _ = F.val ((P.compactPart g : G) * P.inducingPart g) := congrArg F.val hg.symm
    _ = _ := by
      rw [P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property,
        P.inducingRep_apply, map_inv, P.splitCoord_inv, map_neg, map_neg, Complex.ofReal_neg,
        ← neg_add, smul_apply, inductionZeroLeviPart, map_inv]
      rfl

theorem exists_rescaledOppositeCoefficientXiBound (d : P.zeroLevi.IwasawaCoordinates)
    (hσ : IsTemperedXi P.zeroLevi σ d) (hu : σ.IsUnitary) (F₁ F₂ : P.normalizedInductionSmooth σ ν)
    (hF₁ : P.normalizedInductionEmbed σ ν F₁ ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hF₂ : P.normalizedInductionEmbed σ ν F₂ ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : P.zeroLeviSubgroup) (X : P.splitPart)
      (n : P.coverNbar (MonoidHom.id G)),
      let g : G := P.oppositeSplitConj X n
      let h : G := (m : G)⁻¹ * (n : G)
      let A := P.inductionSplitCoord
      ‖P.rescaledOppositeCoefficient σ ν F₁ F₂ m X n‖ ≤
        Real.exp (((ν (A g)).re - P.rho (A g)) - ((ν (A h)).re + P.rho (A h))) *
          (C * RealReductiveGroup.sphericalXi d (P.inductionZeroLeviPart g *
            (P.inductionZeroLeviPart h)⁻¹)) := by
  obtain ⟨C, hC, hbound⟩ := P.exists_uniform_compactValueXiBound σ ν d hσ F₁ F₂ hF₁ hF₂
  refine ⟨C, hC, ?_⟩
  intro m X n g h A
  let x := P.inductionZeroLeviPart g
  let y := P.inductionZeroLeviPart h
  let v := F₂.val (P.compactPart g)
  let w := F₁.val (P.compactPart h)
  have hinn : ⟪σ.action x⁻¹ v, σ.action y⁻¹ w⟫_ℂ = ⟪v, σ.action (x * y⁻¹) w⟫_ℂ := by
    rw [← hu x (σ.action x⁻¹ v) (σ.action y⁻¹ w)]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      ← mul_apply_eq_comp, ← map_mul]
  change ‖Real.exp (2 * (ν (A g)).re) • ⟪F₂.val g, F₁.val h⟫_ℂ‖ ≤ _
  rw [P.section_value_eq σ ν F₂ g, P.section_value_eq σ ν F₁ h]
  change ‖Real.exp (2 * (ν (A g)).re) •
    ⟪Complex.exp (-(ν (A g) + (P.rho (A g) : ℂ))) • σ.action x⁻¹ v,
      Complex.exp (-(ν (A h) + (P.rho (A h) : ℂ))) • σ.action y⁻¹ w⟫_ℂ‖ ≤ _
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), inner_smul_left,
    inner_smul_right, hinn, norm_mul, Complex.norm_conj, Complex.norm_exp, Complex.neg_re,
    Complex.add_re, Complex.ofReal_re]
  rw [← mul_assoc (Real.exp (-((ν (A h)).re + P.rho (A h)))),
    ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have he : 2 * (ν (A g)).re + (-((ν (A h)).re + P.rho (A h))) +
      (-((ν (A g)).re + P.rho (A g))) =
        ((ν (A g)).re - P.rho (A g)) - ((ν (A h)).re + P.rho (A h)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (hbound (P.compactPart g) (P.compactPart h) (x * y⁻¹))
    (Real.exp_nonneg _)

end Langlands.RealReductive.ParabolicPair
