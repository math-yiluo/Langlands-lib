import Langlands.Endoscopy.Real.ProductRealRotationTraceSlice

/-! # Twisted integral comparisons for full orthogonal lifts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive _root_.InnerProductSpace
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  {Y : FullSigns hn φ C} (ρ : RowExtensions.{u,v,w} F μ Y z)

namespace RotationModel

/-- Sum the component labels times the integrated traces of the labelled full orthogonal
extensions on the inverse component. -/
def orthogonalTraceTransform (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
    (ρ : RowExtensions.{u,v,w} F μ Y z)
    (V : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val)
    (a : ℤˣ) (f : TestFunction R 1) : PairSigns m → ℂ :=
  extendedTransform ρ a (fun X => orientedTrace X
    ((M.orthogonalLabels E hm hm' Y X (V X) (ρ X)).toLift E hm) a⁻¹ f)

theorem orthogonalTraceTransform_eq
    (V : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val)
    (a : ℤˣ) (f : TestFunction R 1) :
    M.orthogonalTraceTransform E hm hm' ρ V a f =
      traceTransform (fun X => (V X).toLift E hm) ρ a f := by
  rw [orthogonalTraceTransform,traceTransform_extended]
  simp only [orthogonalLabels_toLift]

open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
variable [NeZero m] [μ.IsHaarMeasure] {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {a : Move s} (ha : OrientedSpectrum φ (C.exponent a))
  {j : Chart d (alternating m)} {J : ComplexChart j} {L : Module.Dual ℂ (algebra m)}
  (hL : C.StableSource hn E J L)
  (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
  {S : Type l} [MeasurableSpace S] (ν : Measure S) (weight : TestFunction R 1 → S → ℂ)
  (t : S → PairSigns m) (δ : S → EvenOrthogonal.full m d) (p : S → CompactElliptic m)
  (V : S → PairSigns m → ℂ)

include B hP hind h hx hφ ha hL in
/-- A single test criterion for one family of full orthogonal lifts working for all
smooth tests and all sign vectors. -/
theorem existsUnique_orthogonalTraceTransform_iff
    (hreg : ∀ f, ∀ᵐ y ∂ν, weight f y ≠ 0 →
      (∃ (i : Chart d (t y)) (I : ComplexChart i), I.Realizes (δ y) (p y)) ∧
      Function.Injective (eigenvalues (includeCircle m (p y))) ∧
      C.FactoredComparison hn E J L η (t y) (δ y) (p y) (V y)) :
    (∃! W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val, ∀ f r,
      TraceIntegral ν (fun y => weight f y * V y r)
        (M.orthogonalTraceTransform E hm hm' ρ W (-1) f r)) ↔
    let b := fun (X : F.OrientedClasses.{u,v,w} μ φ) f y =>
      weight f y * twistedValue hn z (t y) (C.shiftedWeight hn) (p y) X
    (∀ X f, Integrable (b X f) ν) ∧
      IsTraceSlice (α := M.mirrorAction E) (M.mirrorAction_continuous E hm hm' (-1))
        (fun X f => ∫ y, b X f y ∂ν) := by
  let ho := OrderedPresentation.nonempty h hx ha hn
  have hs := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  obtain ⟨U⟩ := rowLifts_nonempty.{u,v,w,r} (C := C) (μ := μ) M E hm hm' hP hind h hx hφ
  let eV : ((X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val) ≃
      F.RowLifts.{u,v,w} μ φ (M.mirrorAction E) :=
    Equiv.piCongrRight fun X => M.liftEquiv (π := X.out.val) E hm hm'
  let b := fun (X : F.OrientedClasses.{u,v,w} μ φ) f y =>
    weight f y * twistedValue hn z (t y) (C.shiftedWeight hn) (p y) X
  refine Iff.trans ?_ (existsUnique_traceIntegrals_iff
    (M.mirrorAction_continuous E hm hm' (-1)) hc ht U ν b)
  apply eV.existsUnique_congr
  intro W
  refine forall_congr' fun f => ?_
  rw [orthogonalTraceTransform_eq]
  exact traceTransform_factored_iff B ho (eV W) ρ f hs ν hL η (weight f) t δ p V (hreg f)

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
