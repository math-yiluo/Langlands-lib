import Langlands.Representation.RealReductive.BifiniteCoefficientTransfer
import Langlands.Representation.RealReductive.BifiniteRayDecay
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionHermitianPairing
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary
import Langlands.Representation.RealReductive.LanglandsClassification.InducedLeadingCoefficients
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwining
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeCoefficientLimit

/-! # The obstruction to induction at a strictly growing dual exponent -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace Topology ComplexConjugate

namespace Langlands.RealReductive.BifiniteInduction

open private isUnitary_of_temperedInducing eq_zero_of_irreducible_orbit_inner from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w₁
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}
  {V W : HilbertRepresentation.{v, w₁} G}

private theorem compact_map (e : V.Space ≃ₗᵢ[ℂ] W.Space)
    (he : ∀ (g : G) x y, ⟪e (V.action g x), W.action g y⟫_ℂ = ⟪e x, y⟫_ℂ)
    (hK : ∀ (k : R.maximalCompact) (a b : W.Space),
      ⟪W.action (k : G) a, W.action (k : G) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (k : R.maximalCompact) (x : V.Space) : e (V.action (k : G) x) = W.action (k : G) (e x) := by
  apply ext_inner_right ℂ
  intro y
  have hy : W.action (k : G) (W.action (k : G)⁻¹ y) = y := by
    change (W.action (k : G) * W.action (k : G)⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [← hy, he, hK]

private theorem hc_map (e : V.Space ≃ₗᵢ[ℂ] W.Space)
    (he : ∀ (k : R.maximalCompact) (x : V.Space), e (V.action (k : G) x) = W.action (k : G) (e x))
    (hadm : IsAdmissibleLC W.action R.maximalCompact)
    (x : harishChandraSpace R V.toFrechet) : e x.val ∈ harishChandraSpace R W.toFrechet := by
  rw [harishChandraSpace_eq_kFiniteVectors R _ hadm]
  let S := Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    V.action (k : G) x.val)
  let : FiniteDimensional ℂ S := x.property.1
  have hRange : Set.range (fun k : R.maximalCompact =>
      W.action (k : G) (e x.val)) =
      e '' (Set.range (fun k : R.maximalCompact =>
        V.action (k : G) x.val)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun k => (he k x.val).symm)
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : R.maximalCompact =>
    W.action (k : G) (e x.val))))
  rw [hRange]
  change FiniteDimensional ℂ (Submodule.span ℂ (e.toLinearMap '' _))
  rw [← Submodule.map_span]
  infer_instance

private theorem center_finite (hR : R.IsInnerType) (hadm : IsAdmissibleLC W.action R.maximalCompact)
    (y : W.Space) (x : harishChandraSpace R W.toFrechet) :
    IsEnvelopingCenterFiniteFunction R (fun g => ⟪y, W.action g x.val⟫_ℂ) := by
  have h := isHarishChandraModuleOf_harishChandra R W.toFrechet
  have hxZ : IsEnvelopingCenterFinite R (harishChandraLieAction R W.toFrechet) x :=
    isEnvelopingCenterFinite_of_admissible R h.2.2
      (isAdmissibleGKModule_of_isHarishChandraModuleOf (H := W) hadm h)
      (fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hR k z hz) x
  exact isEnvelopingCenterFiniteFunction_coefficient W.toFrechet _ h.2.1 (innerSL ℂ (E := W.Space) y) x hxZ

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}

private theorem paired_memLp (hR : R.IsInnerType)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hLp : HasTemperedBifiniteCoefficients R π μ)
    (hV : IsAdmissibleLC V.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (a b : V.Space),
      ⟪V.action (k : G) a, V.action (k : G) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (T : harishChandraSpace R π.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet)
    (hT : (GKModule.ofHilbertRepresentation R π).IsIntertwiner (GKModule.ofHilbertRepresentation R V) T)
    (e : V.Space ≃ₗᵢ[ℂ] W.Space)
    (he : ∀ (g : G) x y, ⟪e (V.action g x), W.action g y⟫_ℂ = ⟪e x, y⟫_ℂ)
    (heK : ∀ (k : R.maximalCompact) (x : V.Space), e (V.action (k : G) x) = W.action (k : G) (e x))
    (x : harishChandraSpace R π.toFrechet) (y : harishChandraSpace R W.toFrechet)
    (p : ℝ) (hp : 2 < p) :
    MemLp (fun g : R.zeroGroup => ⟪e (T x).val, W.action (g : G) y.val⟫_ℂ) (ENNReal.ofReal p) μ := by
  have hs (k : R.maximalCompact) (a : W.Space) :
      e.symm (W.action (k : G) a) = V.action (k : G) (e.symm a) := by
    apply e.injective
    rw [e.apply_symm_apply, heK, e.apply_symm_apply]
  let y' : harishChandraSpace R V.toFrechet := ⟨_, hc_map (V := W) (W := V) e.symm hs hV y⟩
  let := R.isInvInvariant_zeroGroup_haar hR μ
  have h := ((memLp_intertwiner hadm hLp hV hK T hT x y' p hp).comp_measurePreserving
    (Measure.measurePreserving_inv μ)).star
  convert h using 1
  funext g
  let a : V.Space := (T x).val
  let b : W.Space := y.val
  change ⟪e a, W.action (g : G) b⟫_ℂ = conj ⟪e.symm b, V.action (g : G)⁻¹ a⟫_ℂ
  have hcancel : V.action (g : G) (V.action (g : G)⁻¹ a) = a := by
    change (V.action (g : G) * V.action (g : G)⁻¹) a = a
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [inner_conj_symm, ← e.inner_map_map (V.action (g : G)⁻¹ a) (e.symm b), e.apply_symm_apply,
    ← he (g : G) _ b, hcancel]

set_option maxHeartbeats 1200000 in
/-- An intertwiner into induction is zero if the dual data are in the open cone
and the dual parameter has positive real part on the regular element. -/
theorem intertwiner_eq_zero (hAsym : CoefficientAsymptoticsStatement.{u,v})
    (hR : R.IsInnerType) (hz : R.zeroGroup = ⊤)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hLp : HasTemperedBifiniteCoefficients R π μ)
    (hMin : P₀.IsMinimal) (hFace : P₀.StandardFace P)
    {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hData : IsLanglandsData P σ (P.hermitianDualExponent ν))
    (hpos : 0 < (P.hermitianDualExponent ν P.regularElement).re)
    (T : harishChandraSpace R π.toFrechet →ₗ[ℂ]
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hT : (GKModule.ofHilbertRepresentation R π).IsIntertwiner
      (GKModule.ofHilbertRepresentation R (P.normalizedInduction σ ν)) T) : T = 0 := by
  let η := P.hermitianDualExponent ν
  let V := P.normalizedInduction σ ν
  let W := P.normalizedInduction σ η
  have hu := isUnitary_of_temperedInducing P σ hData.1
  obtain ⟨_, hA⟩ := (inductionBasicStatement 𝔸 G R P hR).2.2 σ hu hData.1.1
  have hV : IsAdmissibleLC V.action R.maximalCompact := (hA ν).1
  have hW : IsAdmissibleLC W.action R.maximalCompact := (hA η).1
  have hKV := normalizedInductionCompactUnitary P σ ν
  have hKW := normalizedInductionCompactUnitary P σ η
  obtain ⟨e, he⟩ := normalizedInductionHermitianPairing inductionBasicStatement
    normalizedInductionSmoothComparison hR P σ ν hu hData.1.1
  have heK := compact_map (V := V) (W := W) e he hKW
  obtain ⟨b, z, ⟨y, hy⟩, hdet, hlim⟩ := inducedLeadingCoefficients
    (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit hR P σ η hData
  apply LinearMap.ext
  intro x
  change T x = 0
  by_contra hx
  let u : harishChandraSpace R W.toFrechet := ⟨_, hc_map (V := V) (W := W) e heK hW (T x)⟩
  have hu0 : u.val ≠ 0 := fun h => hx (Subtype.ext (e.injective (h.trans (map_zero e).symm)))
  obtain ⟨k, hk⟩ := hdet u hu0
  let a := harishChandraKAction R W.toFrechet k u
  let x' := harishChandraKAction R π.toFrechet k x
  have ha : a.val = e (T x').val := by
    have ht : T x' = harishChandraKAction R V.toFrechet k (T x) := hT.1 k x
    rw [ht, (isHarishChandraModuleOf_harishChandra R V.toFrechet).1]
    exact ((isHarishChandraModuleOf_harishChandra R W.toFrechet).1 k u).trans
      (heK k (T x).val).symm
  apply hk
  refine eq_zero_of_irreducible_orbit_inner σ hData.1.1 hy (fun m => ?_)
  let f : G → ℂ := fun g => @inner ℂ W.Space _ a.val (W.action g y.val)
  have hZ : IsEnvelopingCenterFiniteFunction R f := center_finite (W := W) hR hW a.val y
  have hK : IsKBifiniteFunction R f :=
    NilradicalVanishing.isKBifiniteFunction_coefficient_of_compactUnitary
      (R := R) (π := W) hKW _ _ a.2.1 y.2.1
  have hL : ∀ p : ℝ, 2 < p → MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ := by
    unfold f
    rw [ha]
    exact paired_memLp (V := V) (W := W) hR hadm hLp hV hKV T hT e he heK x' y
  exact tendsto_nhds_unique (hlim y a m P.regularElement (fun _ hα => hα.2))
    (ray_decay hAsym hR hz μ hMin hFace hZ hK hL hpos m)

end Langlands.RealReductive.BifiniteInduction
