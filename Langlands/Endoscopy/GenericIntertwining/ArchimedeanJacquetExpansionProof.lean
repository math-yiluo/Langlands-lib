import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetExpansionStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetRadicalProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWordProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMomentDerivative
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallParameter
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.ParabolicCartanRho
import Langlands.Representation.RealReductive.ParabolicLeviAlgebra

/-! # Stability of weighted Jacquet integrals under the Lie action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Module Filter
open scoped _root_.Topology
open private JacquetWord.coord from Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWordProof

universe u v b

namespace JacquetExpansion

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem directions (P : ParabolicPair R) (D : R.lieAlgebra → Prop)
    (add : ∀ X Y, D X → D Y → D (X + Y))
    (split : ∀ H, D (P.splitLieMap H))
    (levi : ∀ M, D (P.zeroLeviLieMap zeroLeviLieAlgebra M))
    (nil : ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical → D X)
    (opp : ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.oppositePair.nilradical → D X)
    (X : R.lieAlgebra) : D X := by
  have h : R.lieAlgebra.toSubmodule ≤ P.leviLie ⊔ P.nilradical ⊔ P.oppositePair.nilradical := by
    rw [← P.iSup_rootSpace_eq_lieAlgebra]
    refine iSup_le fun α => ?_
    rcases lt_trichotomy (α P.regularElement) 0 with hn|hz|hp
    · refine le_sup_of_le_right (P.oppositePair.rootSpace_le_nilradical_of_pos (α := α) ?_)
      change 0 < α (-P.regularElement)
      rw [map_neg]
      exact neg_pos.mpr hn
    · refine le_sup_of_le_left (le_sup_of_le_left ?_)
      intro Y hY
      obtain ⟨hY',he⟩ := P.mem_rootSpace.mp hY
      have h0 := he P.regularElement
      rw [hz, zero_smul] at h0
      exact P.mem_leviLie.mpr ⟨hY', fun H hH =>
        (P.regular_spec Y hY' (sub_eq_zero.mp h0) H hH).symm⟩
    · exact le_sup_of_le_left (le_sup_of_le_right (P.rootSpace_le_nilradical_of_pos hp))
  obtain ⟨A,hA,N',hN',hX⟩ := Submodule.mem_sup.mp (h X.property)
  obtain ⟨L,hL,N,hN,rfl⟩ := Submodule.mem_sup.mp hA
  let l : P.leviLieSubalgebra := ⟨L,hL⟩
  let n : R.lieAlgebra := ⟨N,P.nilradical_le_lieAlgebra hN⟩
  let n' : R.lieAlgebra := ⟨N',P.oppositePair.nilradical_le_lieAlgebra hN'⟩
  have hl : P.leviInclusion l = P.splitLieMap (P.leviSplitProjection l) +
      P.zeroLeviLieMap zeroLeviLieAlgebra (P.leviZeroProjection zeroLeviLieAlgebra l) :=
    P.leviInclusion_eq_split_add_zero zeroLeviLieAlgebra l
  rw [show X = P.leviInclusion l + n + n' from Subtype.ext hX.symm, hl]
  exact add _ _ (add _ _ (add _ _ (split _) (levi _)) (nil n hN)) (opp n' hN')

private theorem derivative_add (hu : σ.IsUnitary) (y : P.ComplexDual)
    (X Y : R.lieAlgebra) (F : P.normalizedInductionSmooth σ y) :
    indDerivative σ y (X + Y) F = indDerivative σ y X F + indDerivative σ y Y F := by
  let b := R.regularTraceBasis
  rw [indDerivative_expand hu y b (X + Y), indDerivative_expand hu y b X,
    indDerivative_expand hu y b Y, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, Complex.ofReal_add, add_smul]

private theorem inverse_coord (Z : R.lieAlgebra) (i : Fin (finrank ℝ R.lieAlgebra)) :
    (fun g : G => (R.regularTraceBasis.coord i (R.adjoint g⁻¹ Z) : ℂ)) ∈ R.adCoeffAlgebra := by
  convert R.adCoeff_mem_adCoeffAlgebra (R.regularTraceDual i : 𝔸) (Z : 𝔸) using 1
  funext g
  have h : R.adjoint g (R.adjoint g⁻¹ Z) = Z := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [Basis.coord_apply, ← R.regularTraceDual_spec,
    ← R.lieAlgebraTraceForm_adjoint_adjoint g, h,
    R.lieAlgebraTraceForm_apply, R.coe_adjoint_apply, R.adCoeff_apply, R.ad_apply]
  rfl

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}
  {ω η : Dual ℂ σ.Space} {a : P.ComplexDual → ℂ} {f : G → ℂ}

private theorem tangent_integrable (hu : σ.IsUnitary)
    (hi : ∀ f ∈ R.adCoeffAlgebra, ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r,
      ∀ F : P.normalizedInductionSmooth σ y, Integrable (weightedCell c χ η F f) c.μ)
    (hf : f ∈ R.adCoeffAlgebra) (X : R.lieAlgebra) :
    ∀ᶠ r : ℝ in atTop, ∀ y ∈ P.positiveConeTranslate r, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (tangentCell c χ η F f X) c.μ := by
  let b := R.regularTraceBasis
  let d (i : Fin (finrank ℝ R.lieAlgebra)) (g : G) := (b.coord i (R.adjoint g X) : ℂ)
  have h : ∀ᶠ r : ℝ in atTop, ∀ i, ∀ y ∈ P.positiveConeTranslate r,
      ∀ F : P.normalizedInductionSmooth σ y, Integrable (weightedCell c χ η F (f * d i)) c.μ := by
    apply eventually_all.mpr
    intro i
    obtain ⟨s,hs⟩ := hi (f * d i) (R.adCoeffAlgebra.mul_mem hf (JacquetWord.coord X i))
    filter_upwards [eventually_ge_atTop s] with r hr y hy
    exact hs y fun α hα H hH => hr.trans_lt (hy α hα H hH)
  filter_upwards [h] with r hr y hy F
  refine (integrable_finsetSum Finset.univ (fun i _ =>
    hr i y hy (indDerivative σ y (b i) F))).congr (Eventually.of_forall fun n => ?_)
  let g := n.val⁻¹ * c.long
  have eval (H : P.normalizedInductionSmooth σ y) : (Ind P σ y g⁻¹ H).val 1 = H.val g := by
    change H.val ((g⁻¹)⁻¹ * 1) = _
    rw [inv_inv, mul_one]
  change ∑ i, (f * d i) g * (η ((indDerivative σ y (b i) F).val g) * _) =
    f g * (η ((indDerivative σ y X (Ind P σ y g⁻¹ F)).val 1) * _)
  rw [indDerivative_translate hu, eval, indDerivative_expand hu y b]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply, d, mul_assoc]

private theorem of_agree {S T : ∀ y : P.ComplexDual, P.normalizedInductionSmooth σ y → ℂ}
    (hS : S ∈ jacquetExpansions c χ ω)
    (r : ℝ) (h : ∀ y ∈ P.positiveConeTranslate r, ∀ F, T y F = S y F) :
    T ∈ jacquetExpansions c χ ω := by
  have hd : T - S ∈ jacquetExpansions c χ ω := by
    refine Submodule.subset_span ⟨[],ω,fun _ => 0,0,r,rfl,differentiable_const _,
      R.adCoeffAlgebra.zero_mem,fun y hy F => ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, h y hy F, sub_self, zero_mul]
  simpa only [sub_add_cancel] using (jacquetExpansions c χ ω).add_mem hd hS

variable [BorelSpace G] {B : ParabolicPair R} {s : ℝ} {w : List P.zeroLevi.lieAlgebra}

private theorem tangent_mem (hc : GenericCell B P c χ) (hu : σ.IsUnitary)
    (hw : SmoothWhittaker c χ σ ω)
    (hi : ∀ y ∈ P.positiveConeTranslate s, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (integrand c χ ω F) c.μ)
    (hη : η.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype =
      ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) w))
    (ha : Differentiable ℂ a) (hf : f ∈ R.adCoeffAlgebra) (X : R.lieAlgebra) :
    (fun y F => a y * ∫ n, tangentCell c χ η F f X n ∂c.μ) ∈ jacquetExpansions c χ ω := by
  obtain ⟨hcont,hint⟩ := (jacquetWordBounds P c χ σ ω s hc.opposite hu hw hi).2 w η hη
  have ht := tangent_integrable (c := c) (χ := χ) (η := η) hu hint hf
  let T (Y : R.lieAlgebra) (y : P.ComplexDual) (F : P.normalizedInductionSmooth σ y) :=
    a y * ∫ n, tangentCell c χ η F f Y n ∂c.μ
  refine directions P (fun Y => T Y ∈ jacquetExpansions c χ ω) ?_ ?_ ?_ ?_ ?_ X
  · intro Y Z hY hZ
    obtain ⟨r,hrY,hrZ⟩ := ((ht Y).and (ht Z)).exists
    refine of_agree ((jacquetExpansions c χ ω).add_mem hY hZ) r (fun y hy F => ?_)
    change T (Y + Z) y F = T Y y F + T Z y F
    unfold T
    rw [← mul_add, ← integral_add (hrY y hy F) (hrZ y hy F)]
    congr 1
    apply integral_congr_ae
    filter_upwards with n
    simp only [tangentCell, derivative_add hu, Submodule.coe_add, Pi.add_apply,
      map_add, add_mul, mul_add]
  · intro H
    refine Submodule.subset_span ⟨w,η,fun y => a y * (y H + (P.rho H : ℂ)),f,0,hη,
      ha.mul ((P.wallEval H).differentiable.add (differentiable_const _)),hf,fun y _ F => ?_⟩
    unfold T
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with n
    simp only [tangentCell, indDerivative_split_one, map_smul, smul_eq_mul, integrand]
    change _ * ((_ * η (F.val (((n.val⁻¹ * c.long)⁻¹)⁻¹ * 1))) * _) = _
    rw [inv_inv, mul_one]
    ring
  · intro M
    obtain ⟨θ,hθ⟩ := (ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi)
      (π := σ.toFrechet) (w ++ [M]))).exists_extend
    refine Submodule.subset_span ⟨w ++ [M],θ,a,f,0,hθ,ha,hf,fun y _ F => ?_⟩
    unfold T
    congr 1
    apply integral_congr_ae
    filter_upwards with n
    let g := n.val⁻¹ * c.long
    have he : (Ind P σ y g⁻¹ F).val 1 = F.val g := by
      change F.val ((g⁻¹)⁻¹ * 1) = _
      rw [inv_inv, mul_one]
    have hm := JacquetWord.append_eval (ω := ω) (w := w) (X := M) hη hθ (Ind P σ y g⁻¹ F)
    rw [he] at hm
    simp only [tangentCell, integrand, ← hm, g]
  · intro Y hY
    have h : T Y = 0 := by
      funext y F
      simp [T, tangentCell, indDerivative_nil_one σ y hY]
    exact h.symm ▸ (jacquetExpansions c χ ω).zero_mem
  · intro Y hY
    obtain ⟨d,hd,htransfer⟩ := jacquetRadicalTransfer B P c χ hc Y hY f hf
    obtain ⟨r₁,h₁⟩ := hint f hf
    obtain ⟨r₂,h₂⟩ := hint d hd
    obtain ⟨r,hr,hr₁,hr₂⟩ := ((ht Y).and ((eventually_ge_atTop r₁).and
      (eventually_ge_atTop r₂))).exists
    refine Submodule.subset_span ⟨w,η,a,d,r,hη,ha,hd,fun y hy F => ?_⟩
    exact congrArg (a y * ·) (htransfer σ η y F hu (hcont y)
      (h₁ y (fun α hα H hH => hr₁.trans_lt (hy α hα H hH)) F)
      (h₂ y (fun α hα H hH => hr₂.trans_lt (hy α hα H hH)) F) (hr y hy F))

omit [BorelSpace G] in
private theorem weighted_eq_sum (hu : σ.IsUnitary) (Z : R.lieAlgebra) (y : P.ComplexDual)
    (F : P.normalizedInductionSmooth σ y) (n : c.domain) :
    weightedCell c χ η (indDerivative σ y Z F) f n =
      ∑ i, tangentCell c χ η F
        (f * fun g => (R.regularTraceBasis.coord i (R.adjoint g⁻¹ Z) : ℂ))
        (R.regularTraceBasis i) n := by
  let g := n.val⁻¹ * c.long
  let b := R.regularTraceBasis
  have h : (indDerivative σ y Z F).val g =
      (indDerivative σ y (R.adjoint g⁻¹ Z) (Ind P σ y g⁻¹ F)).val 1 := by
    rw [indDerivative_translate hu, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    change _ = (indDerivative σ y Z F).val ((g⁻¹)⁻¹ * 1)
    rw [inv_inv, mul_one]
  rw [indDerivative_expand hu y b (R.adjoint g⁻¹ Z)] at h
  change f g * (η ((indDerivative σ y Z F).val g) * _) = _
  rw [h]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [tangentCell, Pi.mul_apply, g, b, mul_assoc]

end JacquetExpansion

open JacquetExpansion

theorem jacquetExpansionStability : JacquetExpansionStability.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω s hc hu hw hi T hT Z
  induction hT using Submodule.span_induction with
  | zero => exact (jacquetExpansions c χ ω).zero_mem
  | add _ _ _ _ ih₁ ih₂ => exact (jacquetExpansions c χ ω).add_mem ih₁ ih₂
  | smul z _ _ ih => exact (jacquetExpansions c χ ω).smul_mem z ih
  | mem T hT =>
    obtain ⟨w,η,a,f,t,hη,ha,hf,he⟩ := hT
    let b := R.regularTraceBasis
    let d (i : Fin (finrank ℝ R.lieAlgebra)) (g : G) := (b.coord i (R.adjoint g⁻¹ Z) : ℂ)
    let S (i : Fin (finrank ℝ R.lieAlgebra)) (y : P.ComplexDual)
        (F : P.normalizedInductionSmooth σ y) :=
      a y * ∫ n, tangentCell c χ η F (f * d i) (b i) n ∂c.μ
    have hd (i) : f * d i ∈ R.adCoeffAlgebra := R.adCoeffAlgebra.mul_mem hf (inverse_coord Z i)
    have hS : (∑ i, S i) ∈ jacquetExpansions c χ ω :=
      Submodule.sum_mem _ fun i _ => tangent_mem hc hu hw hi (w := w) hη ha (hd i) (b i)
    have hint := ((jacquetWordBounds P c χ σ ω s hc.opposite hu hw hi).2 w η hη).2
    have h : ∀ᶠ r : ℝ in atTop, ∀ i, ∀ y ∈ P.positiveConeTranslate r,
        ∀ F : P.normalizedInductionSmooth σ y,
          Integrable (tangentCell c χ η F (f * d i) (b i)) c.μ :=
      eventually_all.mpr fun i => tangent_integrable (c := c) (χ := χ) (η := η) hu hint (hd i) (b i)
    obtain ⟨r,hr,ht⟩ := (h.and (eventually_ge_atTop t)).exists
    refine of_agree hS r (fun y hy F => ?_)
    rw [he y (fun α hα H hH => ht.trans_lt (hy α hα H hH))]
    simp only [Finset.sum_apply, S]
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => hr i y hy F)]
    exact congrArg (a y * ·) (integral_congr_ae (Eventually.of_forall fun n =>
      weighted_eq_sum (c := c) (χ := χ) (η := η) (f := f) hu Z y F n))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
