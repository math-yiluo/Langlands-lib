import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPicture
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitGrowth
import Langlands.Analysis.SeveralComplex.ConvexIntegralDomain
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Flat tests in the domain of absolute convergence -/

noncomputable section
set_option autoImplicit false

namespace Langlands

open RealReductive Langlands.Archimedean Analysis.SeveralComplex
open MeasureTheory QuotientIntegration Filter Set
open scoped _root_.Topology
open private secondCountable_domain from Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegral

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R}

namespace RealReductive.ParabolicPair

theorem isOpen_positiveConeTranslate (P : ParabolicPair R) (c : ℝ) :
    IsOpen (P.positiveConeTranslate c) := by
  refine isOpen_iff_mem_nhds.mpr fun ν hν => ?_
  change ∀ᶠ t in 𝓝 ν, ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → c < (t H).re
  refine (eventually_all_finite P.positiveRoots_finite).mpr fun α hα => ?_
  obtain ⟨D, hD⟩ := P.exists_isTraceDual_of_linearForm α
  have hopen := isOpen_lt (continuous_const (y := c))
    (Complex.continuous_re.comp (P.complexDualEvalCLM D).continuous)
  filter_upwards [hopen.mem_nhds (show ν ∈ _ from hν α hα D hD)] with t ht H hH
  rw [hH.unique hD]
  exact ht

theorem nonempty_positiveConeTranslate (P : ParabolicPair R) (c : ℝ) :
    (P.positiveConeTranslate c).Nonempty := by
  let ξ := (traceFormLinearRight (P.regularElement : 𝔸)).comp P.splitPart.subtype
  have hev : ∀ᶠ t : ℝ in atTop, ∀ α ∈ P.positiveRoots, c < t * α P.regularElement := by
    refine (eventually_all_finite P.positiveRoots_finite).mpr fun α hα => ?_
    exact (eventually_gt_atTop (c / α P.regularElement)).mono fun _ h =>
      (div_lt_iff₀ hα.2).mp h
  obtain ⟨t, ht⟩ := hev.exists
  refine ⟨ComplexDual.ofReal (P := P) (t • ξ), fun α hα H hH => ?_⟩
  change c < ((↑(t * traceForm (P.regularElement : 𝔸) (H : 𝔸)) : ℂ)).re
  rw [Complex.ofReal_re, traceForm_comm, hH]
  exact ht α hα

end RealReductive.ParabolicPair

namespace Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable (w : WeylLift P Q)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x ν : P.ComplexDual}

local notation "K" => R.maximalCompact

/-- The entire restriction to the maximal compact subgroup at a quotient point. -/
def compactKernel (F : P.normalizedInductionSmooth σ ν) (z : w.domain) : C(K, σ.Space) where
  toFun k := w.kernel F (k : G) z
  continuous_toFun := by
    induction z using Quotient.inductionOn with
    | h n =>
      exact (ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property).comp
        ((continuous_subtype_val.mul_const _).mul_const _)

theorem continuous_compactKernel (F : P.normalizedInductionSmooth σ ν) :
    Continuous (w.compactKernel F) := by
  apply (leftQuotient_isOpenQuotientMap w.intersection).isQuotientMap.continuous_iff.mpr
  let f : C((radical Q) × K, σ.Space) :=
    ⟨fun p => F.val ((p.2 : G) * (p.1 : G)⁻¹ * w.rep),
      (ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property).comp
        (((continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp continuous_fst).inv).mul_const _)⟩
  exact f.curry.continuous

theorem norm_compactKernel_le (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν)
    (z : w.domain) : ‖w.compactKernel F z‖ ≤ w.weight ν z *
      ‖P.normalizedInductionCompactRestriction σ ν F‖ := by
  have hw : 0 ≤ w.weight ν z := (Real.exp_pos _).le
  refine (ContinuousMap.norm_le _ (mul_nonneg hw (norm_nonneg _))).2 fun k => ?_
  change ‖w.kernel F (k : G) z‖ ≤ _
  rw [← w.kernel_translate]
  refine (w.norm_kernel_le hσ _ z).trans (mul_le_mul_of_nonneg_left ?_ hw)
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun k' => ?_
  change ‖F.val ((k : G)⁻¹⁻¹ * (k' : G))‖ ≤ _
  rw [inv_inv]
  exact (P.normalizedInductionCompactRestriction σ ν F).norm_coe_le_norm (k * k')

theorem compactKernel_flat (F : P.normalizedInductionSmooth σ x) (ν : P.ComplexDual)
    (z : w.domain) :
    w.compactKernel (flatTransport σ x ν F) z =
      Complex.exp ((x - ν) (w.height z)) • w.compactKernel F z := by
  ext k
  induction z using Quotient.inductionOn with
  | h n =>
    change (flatTransport σ x ν F).val ((k : G) * (n : G)⁻¹ * w.rep) =
      Complex.exp ((x - ν) (P.iwasawaHeight ((n : G)⁻¹ * w.rep))) •
        F.val ((k : G) * (n : G)⁻¹ * w.rep)
    rw [flatTransport_apply, mul_assoc, P.iwasawaHeight_compact_mul]

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}

theorem integrable_compactKernel (hσ : σ.IsUnitary) (hw : Integrable (w.weight ν) μ)
    (F : P.normalizedInductionSmooth σ ν) : Integrable (w.compactKernel F) μ := by
  let : SecondCountableTopology w.domain := secondCountable_domain w
  exact (hw.mul_const _).mono' (w.continuous_compactKernel F).aestronglyMeasurable
    (Eventually.of_forall (w.norm_compactKernel_le hσ F))

theorem integral_compactKernel (hσ : σ.IsUnitary) (hw : Integrable (w.weight ν) μ)
    {J : w.Operator σ ν} (hJ : w.Realizes μ J) (F : P.normalizedInductionSmooth σ x)
    (y : Q.ComplexDual) :
    (∫ z, w.compactKernel (flatTransport σ x ν F) z ∂μ) =
      Q.normalizedInductionCompactRestriction (w.act σ) y (inPicture x y J F) := by
  apply ContinuousMap.ext
  intro k
  rw [ContinuousMap.integral_apply (w.integrable_compactKernel hσ hw _)]
  change (∫ z, w.kernel (flatTransport σ x ν F) (k : G) z ∂μ) = (inPicture x y J F).val k
  rw [(hJ _ _).2, inPicture_apply, flatTransport_compact]

variable {U : Set P.ComplexDual} {J : ∀ ν, w.Operator σ ν}

/-- In any open set of absolute scalar convergence, the compact restrictions in fixed
pictures are holomorphic against every continuous linear functional, for all smooth inputs. -/
theorem analyticOnNhd_compactRestriction (hσ : σ.IsUnitary) (hU : IsOpen U)
    (hw : ∀ ν ∈ U, Integrable (w.weight ν) μ) (hJ : ∀ ν ∈ U, w.Realizes μ (J ν))
    (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual) (ℓ : C(K, σ.Space) →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun ν => ℓ (Q.normalizedInductionCompactRestriction (w.act σ) y
      (inPicture x y (J ν) F))) U := by
  let : SecondCountableTopology w.domain := secondCountable_domain w
  let : FiniteDimensional ℂ P.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates P).symm.finiteDimensional
  let e := (ParabolicPair.ComplexDual.coordinates P).toContinuousLinearEquiv
  let f := fun s z => ℓ (w.compactKernel (flatTransport σ x (e.symm s) F) z)
  have hform (z : w.domain) : ∃ (a : ℂ) (L : (Fin (Module.finrank ℝ P.splitPart) → ℂ) →L[ℂ] ℂ),
      ∀ s, f s z = a * Complex.exp (L s) := by
    let ev := P.complexDualEvalCLM (w.height z)
    refine ⟨Complex.exp (ev x) * ℓ (w.compactKernel F z), -(ev.comp e.symm.toContinuousLinearMap),
      fun s => ?_⟩
    dsimp only [f]
    rw [w.compactKernel_flat, map_smul, smul_eq_mul]
    change Complex.exp (ev (x - e.symm s)) * _ = _ * Complex.exp (-ev (e.symm s))
    rw [map_sub, sub_eq_add_neg, Complex.exp_add, mul_right_comm]
  have hdiff (z : w.domain) : Differentiable ℂ (fun s => f s z) := by
    obtain ⟨a, L, hL⟩ := hform z
    simp only [hL]
    exact differentiable_const _ |>.mul L.differentiable.cexp
  have hconv (z : w.domain) : ConvexOn ℝ univ (fun s => ‖f s z‖) := by
    obtain ⟨a, L, hL⟩ := hform z
    simp only [hL]
    exact convexOn_norm_mul_cexp_linear a L.toLinearMap
  have hmeas : ∀ s, AEStronglyMeasurable (f s) μ := fun s =>
    (ℓ.continuous.comp (w.continuous_compactKernel
      (flatTransport σ x (e.symm s) F))).aestronglyMeasurable
  have ha := analyticOnNhd_of_differentiableOn isOpen_interior
    (differentiableOn_integral_interior_of_convex_norm (f := f) hdiff hmeas hconv)
  have hsub : e.symm ⁻¹' U ⊆ interior {s | Integrable (f s) μ} := by
    refine interior_maximal (fun s hs => ?_) (hU.preimage e.symm.continuous)
    exact ℓ.integrable_comp (w.integrable_compactKernel hσ (hw _ hs) _)
  intro ν hν
  have hν' : e ν ∈ e.symm ⁻¹' U := by simpa using hν
  refine ((ha _ (hsub hν')).comp (e.toContinuousLinearMap.analyticAt ν)).congr ?_
  filter_upwards [hU.mem_nhds hν] with t ht
  change (∫ z, ℓ (w.compactKernel (flatTransport σ x (e.symm (e t)) F) z) ∂μ) = _
  rw [e.symm_apply_apply, ℓ.integral_comp_comm (w.integrable_compactKernel hσ (hw t ht) _),
    w.integral_compactKernel hσ (hw t ht) (hJ t ht) F y]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The corresponding assertion for continuous tests in the induced Hilbert space. -/
theorem analyticOnNhd_embed (hσ : σ.IsUnitary) (hU : IsOpen U)
    (hw : ∀ ν ∈ U, Integrable (w.weight ν) μ) (hJ : ∀ ν ∈ U, w.Realizes μ (J ν))
    (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual)
    (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun ν => L (Q.normalizedInductionEmbed (w.act σ) y
      (inPicture x y (J ν) F))) U := by
  obtain ⟨l, hl, -⟩ := exists_extension_norm_eq _ L
  let ℓ := l.comp (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ)
  simp only [← hl]
  exact w.analyticOnNhd_compactRestriction hσ hU hw hJ F y ℓ

end Endoscopy.GenericIntertwining.SmoothModel.WeylLift

end Langlands
