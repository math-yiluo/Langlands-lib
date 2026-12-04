import Langlands.Global.AdelicLeftIncrementEnvelopingAction
import Langlands.Global.AdelicLocalFinitenessCenterStability
import Langlands.Automorphic.GroupSchemeFiniteLevelSlices
import Langlands.Automorphic.GroupSchemeAutomorphicFunctionUniformGrowthProof

/-! # Smoothness and finiteness under operators on archimedean slices -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global InfiniteAdelicGroupPoints AdelicGroupPoints GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "A" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "R[" k "]" => plotSmoothRightTranslation k
local notation "D" => plotSmoothEnvelopingAction F G hsmooth hcalc

variable {f : AdelicGroupPoints F G → ℂ} (hf : IsAdelicSmoothFunction F G f)

/-- The bundled infinite slice of an adelic smooth function. -/
def adelicSmoothSlice (b : Gf) : S := ⟨functionInfiniteSlice F G f b, hf.2.1 b⟩

local notation "smoothSlice" => adelicSmoothSlice

/-- Apply a linear operator to each infinite slice and evaluate the
result at the actual adelic point. -/
def adelicSliceOperatorValue (L : Module.End ℂ S) : A → ℂ :=
  evaluatePlotSmoothSlices F G (fun b => L (smoothSlice hf b))

local notation "value" => adelicSliceOperatorValue hf

theorem adelicSliceOperatorValue_pair (L : Module.End ℂ S) (x : G∞) (b : Gf) :
    value L (pair F G x b) = (L (smoothSlice hf b)).val x :=
  evaluatePlotSmoothSlices_pair F G _ x b

include hsmooth in
/-- A fixed linear slice operator preserves smoothness and the open finite level. -/
theorem isAdelicSmoothFunction_adelicSliceOperatorValue (L : Module.End ℂ S) :
    IsAdelicSmoothFunction F G (value L) := by
  obtain ⟨K₀, hKo, hfix⟩ := hf.2.2
  have hslice (b : Gf) (k : K₀) : smoothSlice hf (b * k.val) = smoothSlice hf b := by
    apply Subtype.ext
    funext x
    change f (pair F G x (b * k.val)) = f (pair F G x b)
    calc
      _ = f (pair F G x b * ofFinite F G k.val) := by
        rw [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
      _ = _ := hfix k k.property _
  refine ⟨continuous_evaluatePlotSmoothSlices F G hsmooth _ ⟨K₀, hKo⟩
    (fun b k => congrArg L (hslice b k)), ?_, K₀, hKo, ?_⟩
  · intro b
    have h : functionInfiniteSlice F G (value L) b = (L (smoothSlice hf b)).val :=
      funext fun x => adelicSliceOperatorValue_pair hf L x b
    rw [h]
    exact (L (smoothSlice hf b)).property
  · intro k hk x
    unfold adelicSliceOperatorValue evaluatePlotSmoothSlices
    simp only [map_mul, finite_ofFinite, infinite_ofFinite, mul_one, hslice (finite F G x) ⟨k, hk⟩]

set_option maxHeartbeats 4300000 in
/-- Finite compact type is preserved when the translates of an operator
are expressible by a fixed finite family of operators. -/
theorem isInfiniteSubgroupFiniteFunction_adelicSliceOperatorValue
    (Kinf : Subgroup G∞) (hfin : IsInfiniteSubgroupFiniteFunction F G Kinf f)
    {I : Type} [Fintype I] (L : Module.End ℂ S) (L₀ : I → Module.End ℂ S) (c : I → Kinf → ℂ)
    (hc : ∀ k : Kinf, ∀ b : Gf, R[k.val] (L (smoothSlice hf b)) =
      ∑ i, c i k • L₀ i (R[k.val] (smoothSlice hf b))) :
    IsInfiniteSubgroupFiniteFunction F G Kinf (value L) := by
  let V := Gf → S
  let E : V →ₗ[ℂ] (A → ℂ) :=
    { toFun := evaluatePlotSmoothSlices F G, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hE : Function.Injective E := by
    intro r s h
    funext b
    apply Subtype.ext
    funext x
    have h' := congrFun h (pair F G x b)
    simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, evaluatePlotSmoothSlices_pair] using h'
  let W₀ (k : Kinf) : V := fun b => R[k.val] (smoothSlice hf b)
  let W := Submodule.span ℂ (Set.range W₀)
  have hev (B : V) (k : G∞) (x : A) :
      E (fun b => R[k] (B b)) x = E B (x * ofInfinite F G k) := by
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, evaluatePlotSmoothSlices, map_mul, finite_ofInfinite,
      infinite_ofInfinite, mul_one, plotSmoothRightTranslation_apply]
  have hval : E (smoothSlice hf) = f := by
    funext x
    exact congrArg f (pair_projections F G x)
  have hMap : W.map E = Submodule.span ℂ (Set.range fun k : Kinf => fun x => f (x * ofInfinite F G k.val)) := by
    rw [show W = Submodule.span ℂ (Set.range W₀) from rfl, Submodule.map_span, ← Set.range_comp]
    congr 1
    apply congrArg Set.range
    funext k x
    change E (fun b => R[k.val] (smoothSlice hf b)) x = f (x * ofInfinite F G k.val)
    rw [hev, hval]
  have hMapFin : FiniteDimensional ℂ (W.map E) := hMap.symm ▸ hfin
  let : FiniteDimensional ℂ W := (Module.Finite.equiv_iff (Submodule.equivMapOfInjective E hE W)).mpr hMapFin
  let op (i : I) : V →ₗ[ℂ] (A → ℂ) := E.comp (LinearMap.pi fun b => (L₀ i).comp (LinearMap.proj b))
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ i : I, W.map (op i))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hterm (i : I) : c i k • op i (W₀ k) ∈ (⨆ i : I, W.map (op i)) :=
    (⨆ i : I, W.map (op i)).smul_mem _ ((le_iSup (fun i : I => W.map (op i)) i)
      ⟨W₀ k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩)
  have he : (fun x => value L (x * ofInfinite F G k.val)) = ∑ i, c i k • op i (W₀ k) := by
    let cL (b : Gf) := L (smoothSlice hf b)
    have hs : (fun b => R[k.val] (cL b)) =
        ∑ i, c i k • (fun b => L₀ i (W₀ k b)) := by
      funext b
      simpa only [cL, W₀, Finset.sum_apply, Pi.smul_apply] using hc k b
    have hsum : E (∑ i, c i k • fun b => L₀ i (W₀ k b)) = ∑ i, c i k • op i (W₀ k) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    funext x
    change E cL (x * ofInfinite F G k.val) = _
    rw [← hev cL k.val, hs]
    exact congrFun hsum x
  show (fun x => value L (x * ofInfinite F G k.val)) ∈ (⨆ i : I, W.map (op i))
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => hterm i)

/-- Commutation with the centre retains its common cofinite annihilator. -/
theorem isCenterFiniteFunction_adelicSliceOperatorValue
    (L : Module.End ℂ S) (hL : ∀ a : AdelicEnvelopingCenter F G hsmooth, Commute L (D a.val))
    (hz : IsCenterFiniteFunction F G hsmooth hcalc f) :
    IsCenterFiniteFunction F G hsmooth hcalc (value L) := by
  obtain ⟨J, hJ, hkill⟩ := hz
  refine ⟨J, hJ, fun z hz b hb => ?_⟩
  have he : (⟨functionInfiniteSlice F G (value L) b, hb⟩ : S) =
      L (smoothSlice hf b) :=
    Subtype.ext (funext fun x => adelicSliceOperatorValue_pair hf L x b)
  rw [he]
  change D z.val (L (smoothSlice hf b)) = 0
  have hc : D z.val (L (smoothSlice hf b)) = L (D z.val (smoothSlice hf b)) :=
    (LinearMap.congr_fun (hL z).eq (smoothSlice hf b)).symm
  have h : D z.val (smoothSlice hf b) = 0 := hkill z hz b (hf.2.1 b)
  rw [hc, h, map_zero]

set_option maxHeartbeats 2700000 in
/-- Commutation with infinite left translation preserves all scalar
left covariance at the adelic level. -/
theorem adelicSliceOperatorValue_leftCovariance
    (L : Module.End ℂ S)
    (hL : ∀ (a : G∞) (v : S),
      L (plotSmoothLeftTranslation F G a v) = plotSmoothLeftTranslation F G a (L v))
    (a : A) (c : ℂ) (ha : ∀ x : A, f (a * x) = c * f x) :
    ∀ x : A, value L (a * x) = c * value L x := by
  intro x
  let b := finite F G x
  let aI := infinite F G a
  let af := finite F G a
  have hsection : plotSmoothLeftTranslation F G aI (smoothSlice hf (af * b)) =
      c • smoothSlice hf b := by
    apply Subtype.ext
    funext y
    change f (pair F G (aI * y) (af * b)) = c * f (pair F G y b)
    rw [← AdelicGroupPoints.pair_mul, pair_projections F G a, ha]
  have h := congrArg (fun v : S => v.val (infinite F G x))
    (hL aI (smoothSlice hf (af * b)))
  rw [hsection, map_smul] at h
  simpa only [adelicSliceOperatorValue, evaluatePlotSmoothSlices, map_mul, aI, af, b,
    plotSmoothLeftTranslation_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using h.symm

set_option maxHeartbeats 3500000 in
/-- Right enveloping differentiation preserves automorphy on an arbitrary
left quotient, provided uniform moderate growth of the original input. -/
theorem IsAutomorphicFunctionOn.envelopingSliceOperator
    {Γ : Subgroup (AdelicGroupPoints F G)} {Kinf : Subgroup G∞} {rho : MatrixRepresentation G (Fin N)}
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc Γ Kinf rho f)
    (hg : HasUniformModerateGrowthFunction F G rho hsmooth hcalc f)
    (a : AdelicEnvelopingAlgebra F G hsmooth) :
    IsAutomorphicFunctionOn F G hsmooth hcalc Γ Kinf rho
      (adelicSliceOperatorValue hφ.2.1 (D a)) := by
  let sf := hφ.2.1
  refine ⟨?_, isAdelicSmoothFunction_adelicSliceOperatorValue hsmooth sf (D a), ?_, ?_, ?_⟩
  · intro rQ hγ x
    simpa only [one_mul] using adelicSliceOperatorValue_leftCovariance sf (D a)
      (fun z v => plotSmoothEnvelopingAction_leftTranslation hcalc z a v) rQ 1
      (fun y => by rw [hφ.1 rQ hγ y, one_mul]) x
  · obtain ⟨I, hI, c, u, _, hu⟩ := adelicEnvelopingConjugation_expansion F G hsmooth a
    let := hI
    refine isInfiniteSubgroupFiniteFunction_adelicSliceOperatorValue sf Kinf hφ.2.2.1
      (D a) (fun i => D (u i)) (fun i k => c i k.val) (fun k b => ?_)
    have h := congrArg (fun T : S →ₗ[ℂ] S => T (smoothSlice sf b))
      (plotSmoothRightTranslation_envelopingAction hsmooth hcalc k.val a)
    change R[k.val] (D a (smoothSlice sf b)) = D _ (R[k.val] (smoothSlice sf b)) at h
    rw [h, hu, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]
  · refine isCenterFiniteFunction_adelicSliceOperatorValue hsmooth hcalc sf (D a) ?_ hφ.2.2.2.1
    intro b
    exact (show Commute a b.val from Subalgebra.mem_center_iff.mp b.property a).map D
  · obtain ⟨r, hr⟩ := hg
    obtain ⟨B, hB, h⟩ := hr a
    exact ⟨B, hB, r, fun x => by
      simpa only [adelicSliceOperatorValue, evaluatePlotSmoothSlices, adelicSmoothSlice, pair_projections] using
        h (finite F G x) (sf.2.1 (finite F G x)) (infinite F G x)⟩

end Langlands.Automorphic.GroupSchemeFunctions
