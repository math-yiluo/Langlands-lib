import Langlands.Endoscopy.Real.ProductRealRotationTraceInterpolation
import Langlands.Endoscopy.Real.ProductRealRotationTraceOrdinary

/-! # A common normalizing test for the full family of lifts -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open Filter SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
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
namespace RotationModel
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
variable {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  {Y : FullSigns hn φ C} (ρ : RowExtensions.{u,v,w} F μ Y z)
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P) [μ.IsHaarMeasure]
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (hφ : φ.Stable) {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))

local notation "L" => M.regularLocus E hm hm'
local notation "β" => C.shiftedWeight hn

/-- One test supported on the locus of simple squares with integral one against
all intrinsic Weyl entries of the permitted signature. -/
def commonAverageTests (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
    (C : Chamber s k) (μ : Measure R.zeroGroup) : Set (TestFunction R 1) :=
  {f ∈ sliceTests (M.squareLocus E hm hm') | ∀ y : RotationSigns z,
    slicePairing μ (M.regularSlice E hm hm' (C.shiftedWeight hn) y.val) f = 1}

include hind hP h hx hφ in
theorem commonAverageTests_nonempty : (M.commonAverageTests E hm hm' C μ).Nonempty := by
  have := R.locallyCompactSpace_zeroGroup
  have h₀ := (Chamber.stable_iff_last_zero h hx C hn).mp hφ
  obtain ⟨f,hf,hf'⟩ := M.regularSlice_interpolate μ E hm hm' hind hP (C.descending_strictAnti hn)
    (C.descending_pos hn) (fun _ => 1)
  refine ⟨f,hf,fun y => ?_⟩
  rw [Chamber.shiftedWeight,← (Chamber.stableWeight_descending_iff (C := C) (hn := hn)).mpr h₀]
  exact hf' y

variable {f : TestFunction R 1} (hf : f ∈ M.commonAverageTests E hm hm' C μ)

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsHaarMeasure] in
include hf in
theorem regularAverageTests_const :
    (fun _ => f) ∈ M.regularAverageTests.{u,v,w} E hm hm' C μ φ :=
  fun X => ⟨Set.Subset.trans hf.1 (M.squareLocus_subset E hm hm'),hf.2 (supportSigns hn z X)⟩

include hind hP h hx hφ B hf in
theorem existsUnique_realizesRegular_common_iff :
    (∃! W, M.RealizesRegular E hm hm' ρ β W) ↔
      ∀ X : F.OrientedClasses.{u,v,w} μ φ, ∃ v : X.out.val.Space, v ≠ 0 ∧
        MatchesLocalAverage (M.mirrorAction_continuous E hm hm' (-1)) X v L
          (M.regularSlice E hm hm' β (supportSigns hn z X).val) f := by
  rw [M.existsUnique_realizesRegular_ordinary_iff E hm hm' ρ hind hP h hx hφ B
    (M.regularAverageTests_const E hm hm' hf)]
  constructor
  · intro hA X
    let : Nontrivial X.out.val.Space := (oriented_discreteTerm X).irreducible.1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.out.val.Space)
    exact ⟨v,hv,hA X v hv⟩
  intro hA X w hw
  obtain ⟨v,hv,hv'⟩ := hA X
  obtain ⟨U⟩ := rowLifts_nonempty.{u,v,w,r} (C := C) (μ := μ) M E hm hm' hP hind h hx hφ
  have he := (traceAverage_eq (M.mirrorAction_continuous E hm hm' (-1)) X (U X) hc ht hw).trans
    (traceAverage_eq (M.mirrorAction_continuous E hm hm' (-1)) X (U X) hc ht hv).symm
  unfold MatchesLocalAverage
  rw [he]
  exact hv'

variable {W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val}
  (hW : M.RealizesRegular E hm hm' ρ (C.shiftedWeight hn) W)

include hind hP h hx hφ B in
theorem realizesRegular_iff_of_stable (V : (X : F.OrientedClasses.{u,v,w} μ φ) →
    M.OrthogonalLift X.out.val) :
    M.RealizesRegular E hm hm' ρ β V ↔ ∀ X, HasTraceRestriction X ((V X).toLift E hm) L
      (M.regularSlice E hm hm' β (supportSigns hn z X).val) := by
  let a : Move s := (1,fun _ => false)
  have ha : OrientedSpectrum φ (C.exponent a) :=
    (OrientedSpectrum.iff_signed h hx hφ).mpr (C.ordered_spectrum hx)
  let o := OrderedPresentation.nonempty h hx ha hn
  have hs := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  exact M.realizesRegular_iff E hm hm' ρ β B o hs V

include hind hP h hx hφ B hW in
theorem realizesRegular_on_sliceTests {g : TestFunction R 1} (hg : g ∈ sliceTests L)
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    orientedTrace X ((W X).toLift E hm) (-1) g =
      slicePairing μ (M.regularSlice E hm hm' β (supportSigns hn z X).val) g := by
  have h₁ := M.realizesRegular_iff_of_stable E hm hm' ρ hind hP h hx hφ B W
  have h₂ := Iff.mp h₁ hW
  have ho := M.isOpen_regularLocus E hm hm' hind hP
  exact HasTraceRestriction.on_sliceTests (f := g) (h₂ X) ho hg

include hind hP h hx hφ B hf hW in
theorem eq_realizing_iff_trace_one (V : (X : F.OrientedClasses.{u,v,w} μ φ) →
    M.OrthogonalLift X.out.val) : V = W ↔ ∀ X, orientedTrace X ((V X).toLift E hm) (-1) f = 1 := by
  have htW (X : F.OrientedClasses.{u,v,w} μ φ) : orientedTrace X ((W X).toLift E hm) (-1) f = 1 :=
    (M.realizesRegular_on_sliceTests E hm hm' ρ hind hP h hx hφ B hW
      (M.regularAverageTests_const E hm hm' hf X).1 X).trans (hf.2 _)
  refine ⟨fun h => h.symm ▸ htW,fun htV => ?_⟩
  funext X
  apply (M.liftEquiv (π := X.out.val) E hm hm').injective
  apply orientedTrace_injective X hc ht
  funext g
  have he := congrFun (congrFun (traceProduct_independent X ((V X).toLift E hm)
    ((W X).toLift E hm) hc ht) f) g
  rw [traceProduct,traceProduct,htV,htW,one_mul,one_mul] at he
  exact he

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
