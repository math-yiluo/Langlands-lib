import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction

/-! # A common Whittaker form from bounds on the selected local dimensions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

omit [Fintype ι] [DecidableEq ι] in
private theorem slice_cross {i : ι} {W : Submodule ℂ (Module.Dual ℂ (V i))}
    (hW : Module.rank ℂ W ≤ 1) {f g : Module.Dual ℂ (V i)}
    (hf : f ∈ W) (hg : g ∈ W) (x y : V i) : f x * g y = f y * g x := by
  obtain ⟨l, hl⟩ := rank_le_one_iff.mp hW
  obtain ⟨a, ha⟩ := hl ⟨f, hf⟩
  obtain ⟨b, hb⟩ := hl ⟨g, hg⟩
  have hfa : a • l.val = f := congrArg Subtype.val ha
  have hgb : b • l.val = g := congrArg Subtype.val hb
  rw [← hfa, ← hgb]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- If every partial evaluation at a slot lies in a fixed space of dimension at most one
for that slot, one linear form spans all the resulting forms on the tensor product. -/
theorem exists_dual_of_rank_le_one_slices (W : ∀ i, Submodule ℂ (Module.Dual ℂ (V i)))
    (hW : ∀ i, Module.rank ℂ (W i) ≤ 1) :
    ∃ L : Module.Dual ℂ (⨂[ℂ] i, V i), ∀ M : Module.Dual ℂ (⨂[ℂ] i, V i),
      (∀ i y, M ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i ∈ W i) →
      ∃ a : ℂ, ∀ z, M z = a * L z := by
  let good (M : Module.Dual ℂ (⨂[ℂ] i, V i)) :=
    ∀ i y, M ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y i ∈ W i
  by_cases hex : ∃ L, good L ∧ ∃ x, L x ≠ 0
  · obtain ⟨L, hL, x, hx⟩ := hex
    obtain ⟨y, hy⟩ := exists_tprod_apply_ne_zero L hx
    refine ⟨L, fun M hM => ?_⟩
    let a := M (PiTensorProduct.tprod ℂ y) / L (PiTensorProduct.tprod ℂ y)
    let N := M - a • L
    have hN : good N := fun i z => (W i).sub_mem (hM i z) ((W i).smul_mem a (hL i z))
    have hzero : N (PiTensorProduct.tprod ℂ y) = 0 := by
      simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, a,
        div_mul_cancel₀ _ hy, sub_self]
    have aux (s : Finset ι) (z : ∀ i, V i) (hz : ∀ i ∉ s, z i = y i) :
        N (PiTensorProduct.tprod ℂ z) = 0 := by
      induction s using Finset.induction_on generalizing z with
      | empty =>
        have : z = y := funext fun i => hz i (Finset.notMem_empty i)
        exact this.symm ▸ hzero
      | @insert i s hi ih =>
        have hprev : N (PiTensorProduct.tprod ℂ (Function.update z i (y i))) = 0 := by
          apply ih
          intro j hj
          by_cases h : j = i
          · subst j; rw [Function.update_self]
          · rw [Function.update_of_ne h, hz j (by simp [h, hj])]
        have h := slice_cross (hW i) (hN i z) (hL i y) (z i) (y i)
        simp only [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
          Function.update_eq_self, hprev, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_right hy
    have hn : N = 0 := by
      ext z
      exact aux Finset.univ z (fun i hi => (hi (Finset.mem_univ _)).elim)
    have heq : M = a • L := sub_eq_zero.mp hn
    exact ⟨a, fun z => by rw [heq, LinearMap.smul_apply, smul_eq_mul]⟩
  · refine ⟨0, fun M hM => ⟨0, fun z => ?_⟩⟩
    rw [zero_mul]
    exact Classical.byContradiction fun h => hex ⟨M, hM, z, h⟩

end Tensor
section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

set_option hygiene false in
local notation "𝒰" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
  (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- For any finite set of places at which each selected realization has at most one
Whittaker functional up to scalars, the global coefficients of all joint intertwiners
into continuous rationally invariant functions are multiples of a single form. -/
theorem exists_dual_kpRealizationTensorSpace_of_local_bounds
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (hb : ∀ v : S, Module.rank ℂ (kpWhittakerFunctionals
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) (R v).Dv
      (kpFinitePlace_natCast_ne_zero v.val) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
      (R v).rep) ≤ 1) :
    ∃ L : Module.Dual ℂ (KPRealizationTensorSpace R),
      ∀ T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ),
        (letI := (D₀).adelicTopology; ∀ y, T y ∈ continuousRationalInvariantFunctions σ) →
        (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
          (y : KPRealizationTensorSpace R),
          T (kpRealizationTensorRep R v g y) =
            Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
              (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y)) →
        ∀ e : (D₀).cocycle.Extension,
          (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
          ∃ a : ℂ, ∀ y, (letI := (D₀).adelicTopology
            borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T y) e) = a * L y := by
  classical
  let := (D₀).adelicTopology
  obtain ⟨L, hL⟩ := exists_dual_of_rank_le_one_slices (V := fun v : S => (R v).space.obj)
    (fun v => kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      (R v).Dv (kpFinitePlace_natCast_ne_zero v.val) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
      (R v).rep) hb
  refine ⟨L, fun T hT hint e he => ?_⟩
  let M : Module.Dual ℂ (KPRealizationTensorSpace R) :=
    { toFun := fun y => borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T y) e
      map_add' := fun x y => by
        rw [map_add]
        exact kpBorelWhittakerCoefficient_add hζ c hc ρ hJ s hs hOpen hπ σ hσ Ψ hdiag
          (hT x) (hT y) e
      map_smul' := fun a y => by
        rw [map_smul]
        exact kpBorelWhittakerCoefficient_smul hζ c hc ρ hJ s hs hOpen hπ σ hσ Ψ hdiag
          (hT y) a e }
  refine hL M (fun v y => ?_)
  apply comp_tprod_mem_kpWhittakerFunctionals R v (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
  obtain ⟨v, hv⟩ := v
  intro x z
  have h := borelWhittakerCoefficient_kpRealizationTensorRep hζ c hc ρ hJ s hs hOpen hπ
    σ hσ R Ψ hdiag T hT hint e v hv (he v hv) x z
  with_reducible_and_instances exact h

end Properties
end Langlands.KazhdanPatterson
