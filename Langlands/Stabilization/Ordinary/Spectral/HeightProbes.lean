import Langlands.Stabilization.Ordinary.Spectral.ClassWeights

/-! Local character identities with exceptional heights depending on the test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CompactlySupported Topology TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

section Density

variable {H Z M : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    [TopologicalSpace Z] [AddCommGroup M] [Module ℂ M]
    (D : RegularDensity Z) (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    (p : C(H, Z)) (t : M →ₗ[ℂ] C_c(H, ℂ))

/-- The integral against a regular density is linear by passage to the limit
from continuous weights. -/
def RegularDensity.form (h : D.Good μ p) : M →ₗ[ℂ] ℂ where
  toFun z := ∫ y, t z y * D.value (p y) ∂μ
  map_add' z w := by
    let l := fun n => classForm μ p t (D.probe n)
    have hl (x : M) : Tendsto (fun n => l n x) atTop (𝓝 (∫ y, t x y * D.value (p y) ∂μ)) :=
      D.tendsto_test μ p h (t x)
    exact tendsto_nhds_unique (hl (z+w)) (((hl z).add (hl w)).congr'
      (Eventually.of_forall fun n => (map_add (l n) z w).symm))
  map_smul' r z := by
    let l := fun n => classForm μ p t (D.probe n)
    have hl (x : M) : Tendsto (fun n => l n x) atTop (𝓝 (∫ y, t x y * D.value (p y) ∂μ)) :=
      D.tendsto_test μ p h (t x)
    exact tendsto_nhds_unique (hl (r • z)) (((hl z).const_smul r).congr'
      (Eventually.of_forall fun n => (map_smul (l n) r z).symm))

end Density

open scoped CategoryTheory.MonObj

open KernelRank CentralDatum.Level LocalHeightProduct

variable {X W : Type*} [MeasurableSpace X] {base : Measure X} [Fintype W]
    {M : W → Type*} [∀ w, AddCommGroup (M w)] [∀ w, Module ℂ (M w)]
    (q : ⨂[ℂ] w, M w) (a : X → ∀ w, M w →ₗ[ℂ] ℂ) (b : X → ∀ w, M w → ℂ)

private theorem correction (ha : ∀ w z, ∀ᵐ x ∂base, a x w z = b x w z) :
    ∀ᵐ x ∂base, ∀ c : ∀ w, M w →ₗ[ℂ] ℂ, (∀ w z, c w z = b x w z) →
      ∀ l : ∀ w, M w →ₗ[ℂ] ℂ, evaluate (fun w => l w + (a x w - c w)) q = evaluate l q := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod r z =>
    filter_upwards [Filter.eventually_all.mpr fun w => ha w (z w)] with x hx
    intro c hc l
    simp only [map_smul,evaluate_pure,LinearMap.add_apply,LinearMap.sub_apply,hx,hc,sub_self,add_zero]
  | add q r h k =>
    filter_upwards [h,k] with x hx hy
    intro c hc l
    rw [map_add,map_add,hx c hc l,hy c hc l]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]
    (s : X → L.Domain) (f : C_c(L.Domain, ℂ)) (e : W ≃ ↥L.V)
    {I : Type*} [Fintype I] (d : I → ℂ)
    (τ : I → ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))

/-- The exceptional sets can depend on the test, with no countability
hypothesis on the local vector spaces. -/
theorem Probed.of_ae
    (h : ∀ᵐ x ∂base, ∃ c : ∀ w, M w →ₗ[ℂ] ℂ, (∀ w z, c w z = b x w z) ∧
      Probed dy (s x) f e q d τ c)
    (ha : ∀ w z, ∀ᵐ x ∂base, a x w z = b x w z) :
    ∀ᵐ x ∂base, Probed dy (s x) f e q d τ (a x) := by
  filter_upwards [h,correction q a b ha] with x hx he
  obtain ⟨c,hc,l,u,hm,hl,hu⟩ := hx
  refine ⟨fun w n => l w n + (a x w - c w),u,fun n => ?_,?_,hu⟩
  · exact (he c hc (fun w => l w (n (e w)))).trans (hm n)
  · intro w z
    have ht := (hl w z).add (tendsto_const_nhds (x := a x w z - c w z))
    rw [add_comm (c w z),sub_add_cancel] at ht
    exact ht

variable {H : W → Type*} [∀ w, TopologicalSpace (H w)] [∀ w, MeasurableSpace (H w)]
    [∀ w, BorelSpace (H w)] [∀ w, T2Space (H w)]
    (dx : ∀ w, Measure (H w)) [∀ w, SigmaFinite (dx w)] [∀ w, IsFiniteMeasureOnCompacts (dx w)]
    {Z : ↥L.V → Type*} [∀ v, TopologicalSpace (Z v)]
    (p : X → ∀ w, C(H w, Z (e w))) (t : X → ∀ w, M w →ₗ[ℂ] C_c(H w, ℂ))
    (P : X → I → ∀ v, C(localKernel L v, Z v)) (D : X → ∀ v, RegularDensity (Z v))

/-- The common density may vary with height. Only the scalar identity on
each fixed local test is required almost everywhere. -/
theorem ClassMatch.probed_ae
    (h : ∀ᵐ x ∂base, ClassMatch e q dx (p x) (t x) dy
      (restrictSlice (closed_translate L (s x)) f) d (P x))
    (hx : ∀ᵐ x ∂base, ∀ w, (D x (e w)).Good (dx w) (p x w))
    (hy : ∀ᵐ x ∂base, ∀ i v, (D x v).Good (dy v) (P x i v))
    (ha : ∀ w z, ∀ᵐ x ∂base, a x w z = ∫ y, t x w z y * (D x (e w)).value (p x w y) ∂dx w)
    (hb : ∀ᵐ x ∂base, ∀ i v y, operatorTrace (atPlace (s x) v y dy (τ i) f) =
      ∫ z, f (vary (s x) v y z) * (D x v).value (P x i v z) ∂dy v) :
    ∀ᵐ x ∂base, Probed dy (s x) f e q d τ (a x) := by
  refine Probed.of_ae q a _ dy s f e d τ ?_ ha
  filter_upwards [h,hx,hy,hb] with x he h₁ h₂ h₃
  let c := fun w => (D x (e w)).form (dx w) (p x w) (t x w) (h₁ w)
  exact ⟨c,fun _ _ => rfl,he.probed q dx (t x) dy (s x) f e (p x) d (P x) (D x) c τ
    h₁ h₂ (fun _ _ => rfl) h₃⟩

end Langlands.Stabilization.Ordinary.Spectral.SliceLimits

#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.RegularDensity.form
