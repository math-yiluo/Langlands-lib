import Langlands.Stabilization.Ordinary.Spectral.RegularProbes

/-! Comparison of pushed test measures before choosing local character densities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CompactlySupported TensorProduct Topology

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

section Local

variable {H Z M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace Z]
    (dx : Measure H) [IsFiniteMeasureOnCompacts dx] (p : C(H, Z)) (t : M →ₗ[ℂ] C_c(H, ℂ))
    (u : C(Z, ℂ))

private theorem integrable_weight (x : M) : Integrable (fun y => t x y * u (p y)) dx :=
  ((t x).continuous.mul (u.continuous.comp p.continuous)).integrable_of_hasCompactSupport
    (t x).hasCompactSupport.mul_right

/-- Evaluate a local test pushed forward to the parameter space. -/
def classForm : M →ₗ[ℂ] ℂ where
  toFun x := ∫ y, t x y * u (p y) ∂dx
  map_add' x y := by
    rw [map_add,← integral_add (integrable_weight dx p t u x) (integrable_weight dx p t u y)]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul (t x z) (t y z) (u (p z)))
  map_smul' c x := by
    rw [map_smul,RingHom.id_apply,← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun z => smul_mul_assoc c (t x z) (u (p z)))

end Local

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
    {H : W → Type*} [∀ w, TopologicalSpace (H w)]
    [∀ w, MeasurableSpace (H w)] [∀ w, BorelSpace (H w)]
    {M : W → Type*} [∀ w, AddCommGroup (M w)] [∀ w, Module ℂ (M w)]
    {Z : V → Type*} [∀ v, TopologicalSpace (Z v)]
    (e : W ≃ V) (q : ⨂[ℂ] w, M w) (dx : ∀ w, Measure (H w)) [∀ w, SigmaFinite (dx w)]
    [∀ w, IsFiniteMeasureOnCompacts (dx w)] (p : ∀ w, C(H w, Z (e w)))
    (t : ∀ w, M w →ₗ[ℂ] C_c(H w, ℂ))

section Product

variable {Y : V → Type*} [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    (dy : ∀ v, Measure (Y v)) (f : C_c(∀ v, Y v, ℂ))
    (d : I → ℂ) (P : I → ∀ v, C(Y v, Z v))

/-- A finite pure expansion and equality of the test integrals against
continuous functions on the joint parameter space. -/
def ClassMatch : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → ∀ w, M w),
    q = ∑ j, c j • PiTensorProduct.tprod ℂ (x j) ∧
    ∀ b : C(∀ w, Z (e w), ℂ),
      (∑ j, c j * ∫ y, (∏ w, t w (x j w) (y w)) * b (fun w => p w (y w)) ∂Measure.pi dx) =
        ∑ i, d i * ∫ y, f y * b (fun w => P i (e w) (y (e w))) ∂Measure.pi dy

/-- Test the equality with products of the continuous parameter weights. -/
theorem ClassMatch.product (h : ClassMatch e q dx p t dy f d P) (u : ∀ v, C(Z v, ℂ)) :
    evaluate (fun w => classForm (dx w) (p w) (t w) (u (e w))) q =
      ∑ i, d i * joint dy f (fun v => (u v).comp (P i v)) := by
  obtain ⟨m,c,x,hq,hb⟩ := h
  let b : C(∀ w, Z (e w), ℂ) := ⟨fun z => ∏ w, u (e w) (z w),
    continuous_finsetProd _ fun w _ => (u (e w)).continuous.comp (continuous_apply w)⟩
  rw [hq,map_sum]
  refine Eq.trans ?_ ((hb b).trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,evaluate_pure]
    congr 1
    let a (w : W) (y : H w) := t w (x j w) y * u (e w) (p w y)
    change (∏ w, ∫ y, a w y ∂dx w) = _
    rw [← integral_fintype_prod_eq_prod a]
    apply integral_congr_ae
    exact ae_of_all _ fun y => Finset.prod_mul_distrib
  · apply Finset.sum_congr rfl
    intro i _
    unfold joint
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => congrArg (f y * ·) ?_)
    exact Fintype.prod_equiv e _ _ (fun w => rfl)

end Product

open scoped CategoryTheory.MonObj
open KernelRank CentralDatum.Level LocalHeightProduct

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]
    [∀ w, T2Space (H w)] (g : L.Domain) (f : C_c(L.Domain, ℂ))
    {Z' : ↥L.V → Type*} [∀ v, TopologicalSpace (Z' v)]
    (e' : W ≃ ↥L.V) (p' : ∀ w, C(H w, Z' (e' w))) (d : I → ℂ)
    (P : I → ∀ v, C(localKernel L v, Z' v)) (D : ∀ v, RegularDensity (Z' v))
    (a : ∀ w, M w →ₗ[ℂ] ℂ)
    (τ : I → ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))

/-- The test comparison is independent of the choice of densities. The same
local densities must represent the orbital forms and the slice traces through
their respective parameter maps. -/
theorem ClassMatch.probed
    (h : ClassMatch e' q dx p' t dy (restrictSlice (closed_translate L g) f) d P)
    (hx : ∀ w, (D (e' w)).Good (dx w) (p' w))
    (hy : ∀ i v, (D v).Good (dy v) (P i v))
    (ha : ∀ w x, a w x = ∫ y, t w x y * (D (e' w)).value (p' w y) ∂dx w)
    (hb : ∀ i v y, operatorTrace (atPlace g v y dy (τ i) f) =
      ∫ z, f (vary g v y z) * (D v).value (P i v z) ∂dy v) :
    Probed dy g f e' q d τ a := by
  refine ⟨fun w n => classForm (dx w) (p' w) (t w) ((D (e' w)).probe n),
    fun i v n => ((D v).probe n).comp (P i v), ?_, ?_, ?_⟩
  · exact fun n => h.product e' q dx p' t dy _ d P (fun v => (D v).probe (n v))
  · intro w x
    rw [ha w x]
    exact (D (e' w)).tendsto_test (dx w) (p' w) (hx w) (t w x)
  · exact fun i v => (D v).tests dy g f (τ i) v (P i v) (hy i v) (hb i v)

end Langlands.Stabilization.Ordinary.Spectral.SliceLimits

#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.ClassMatch
