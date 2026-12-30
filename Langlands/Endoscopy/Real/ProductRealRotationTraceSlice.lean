import Langlands.Endoscopy.Real.ProductRealRotationTraceAverage
import Langlands.Endoscopy.Real.ProductRealRotationTraceDensity

/-! # Normalizing a family of lifts by one common test -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  [μ.IsHaarMeasure] (ha : Continuous (α (-1) : G → G))
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (W : F.RowLifts.{u,v,w} μ φ α)

/-- All proposed traces take the value one on the same test. Fixing this test in the
first argument of the ordinary average must recover each proposed trace. -/
def IsTraceSlice (ha : Continuous (α (-1) : G → G))
    (b : F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1 → ℂ) : Prop :=
  ∃ k : TestFunction R 1, ∀ X, b X k = 1 ∧
    ∀ x : X.out.val.Space, x ≠ 0 → traceAverage ha X x k = b X

include hc ht in
theorem isTraceSlice_iff [Finite (F.OrientedClasses.{u,v,w} μ φ)]
    (b : F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1 → ℂ) :
    IsTraceSlice (α := α) ha b ↔ ∀ X f g, traceProduct X (W X) f g = b X f * b X g := by
  classical
  constructor
  · rintro ⟨k,hk⟩ X f g
    let : Nontrivial X.out.val.Space := (oriented_discreteTerm X).irreducible.1
    obtain ⟨x,hx⟩ := exists_ne (0 : X.out.val.Space)
    have h := (hk X).2 x hx
    rw [traceAverage_eq ha X (W X) hc ht hx] at h
    have hkk := (congrFun h k).trans (hk X).1
    rw [← h]
    unfold traceProduct at *
    rw [mul_mul_mul_comm,hkk,one_mul]
  · intro h
    let := Fintype.ofFinite (F.OrientedClasses.{u,v,w} μ φ)
    choose V hV using fun X => ((existsUnique_orientedTrace_iff X (W X) hc ht (b X)).mpr (h X)).exists
    obtain ⟨k',hk'⟩ := orientedTrace_interpolate hc ht V (-1) Finset.univ (fun _ => 1)
    refine ⟨k',fun X => ?_⟩
    have hkX : b X k' = 1 := (hV X k').symm.trans (hk' ⟨X,Finset.mem_univ _⟩)
    refine ⟨hkX,fun x hx => ?_⟩
    rw [traceAverage_eq ha X (W X) hc ht hx]
    funext f
    rw [h,hkX,one_mul]

include hc ht W in
theorem existsUnique_traceRows_iff [Finite (F.OrientedClasses.{u,v,w} μ φ)]
    (b : F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1 → ℂ) :
    (∃! V : F.RowLifts.{u,v,w} μ φ α, ∀ X f, orientedTrace X (V X) (-1) f = b X f) ↔
      IsTraceSlice (α := α) ha b := by
  rw [isTraceSlice_iff ha hc ht W]
  constructor
  · rintro ⟨V,hV,_⟩ X f g
    rw [traceProduct_independent X (W X) (V X) hc ht,traceProduct,hV,hV]
  · intro h
    have he X := (existsUnique_orientedTrace_iff X (W X) hc ht (b X)).mpr (h X)
    choose V hV using fun X => (he X).exists
    exact ⟨V,hV,fun V' hV' => funext fun X => (he X).unique (hV' X) (hV X)⟩

include hc ht W in
theorem existsUnique_traceIntegrals_iff [Finite (F.OrientedClasses.{u,v,w} μ φ)]
    {S : Type r} [MeasurableSpace S] (ν : Measure S)
    (D : F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1 → S → ℂ) :
    (∃! V : F.RowLifts.{u,v,w} μ φ α, ∀ f X,
      TraceIntegral ν (D X f) (orientedTrace X (V X) (-1) f)) ↔
      (∀ X f, Integrable (D X f) ν) ∧ IsTraceSlice (α := α) ha (fun X f => ∫ y, D X f y ∂ν) := by
  rw [← existsUnique_traceRows_iff ha hc ht W]
  constructor
  · rintro ⟨V,hV,hu⟩
    exact ⟨fun X f => (hV f X).1,V,fun X f => (hV f X).2,
      fun V' hV' => hu V' (fun f X => ⟨(hV f X).1,hV' X f⟩)⟩
  · rintro ⟨hi,V,hV,hu⟩
    exact ⟨V,fun f X => ⟨hi X f,hV X f⟩,fun V' hV' => hu V' (fun X f => (hV' f X).2)⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
