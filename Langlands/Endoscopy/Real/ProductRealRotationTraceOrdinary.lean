import Langlands.Endoscopy.Real.ProductRealRotationTraceOpen
import Langlands.Endoscopy.Real.ProductRealRotationTraceProducts
import Langlands.Endoscopy.Real.ProductRealRotationTraceLocalAverage

/-! # Ordinary averages for the regular elliptic normalization -/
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

/-- One test for each class, supported on the regular elliptic locus and normalized
against its intrinsic Weyl entry. -/
def regularAverageTests (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (C : Chamber s k)
    (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ) :
    Set (F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1) :=
  {κ | ∀ X, κ X ∈ unitPairingTests μ (M.regularLocus E hm hm')
    (M.regularSlice E hm hm' (C.shiftedWeight hn) (supportSigns hn z X).val)}

/-- Each ordinary average with its first test fixed has a global density and
agrees on supported tests with the prescribed regular elliptic entry. -/
def MatchesRegularAverages (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (C : Chamber s k)
    (κ : F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1) : Prop :=
  ∀ (X : F.OrientedClasses.{u,v,w} μ φ) (v : X.out.val.Space), v ≠ 0 →
    MatchesLocalAverage (M.mirrorAction_continuous E hm hm' (-1)) X v (M.regularLocus E hm hm')
      (M.regularSlice E hm hm' (C.shiftedWeight hn) (supportSigns hn z X).val) (κ X)

omit [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsHaarMeasure] in
include h hx hφ in
private theorem shifted_none : β none = 0 := by
  have h₀ := (Chamber.stable_iff_last_zero h hx C hn).mp hφ
  change C.weight (chamberOrder hn none) - _ = 0
  rw [h₀,Nat.zero_sub]

include h hx hφ hP hind in
theorem regularAverageTests_nonempty :
    (M.regularAverageTests.{u,v,w} E hm hm' C μ φ).Nonempty := by
  have := R.locallyCompactSpace_zeroGroup
  have h₀ := (Chamber.stable_iff_last_zero h hx C hn).mp hφ
  have aux (X : F.OrientedClasses.{u,v,w} μ φ) := unitPairingTests_nonempty (connectedRealPointsInnerType A G R hc)
    (M.isOpen_regularLocus E hm hm' hind hP)
    (M.continuousOn_regularSlice E hm hm' hind hP (shifted_none (C := C) (hn := hn) h hx hφ) (supportSigns hn z X).val)
    (M.regularSlice_shifted_not_ae_zero (μ := μ) E hm hm' hind hP h₀ (supportSigns hn z X))
  exact ⟨fun X => (aux X).choose,fun X => (aux X).choose_spec⟩

include h hx hφ hP hind B in
theorem existsUnique_realizesRegular_ordinary_iff {κ : F.OrientedClasses.{u,v,w} μ φ → TestFunction R 1}
    (hκ : κ ∈ M.regularAverageTests E hm hm' C μ φ) :
    (∃! W, M.RealizesRegular E hm hm' ρ β W) ↔ M.MatchesRegularAverages E hm hm' C κ := by
  let a : Move s := (1,fun _ => false)
  have ha : OrientedSpectrum φ (C.exponent a) :=
    (OrientedSpectrum.iff_signed h hx hφ).mpr (C.ordered_spectrum hx)
  let o := OrderedPresentation.nonempty h hx ha hn
  have hs := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  have h₀ := (Chamber.stable_iff_last_zero h hx C hn).mp hφ
  have ho := M.isOpen_regularLocus E hm hm' hind hP
  have hr := M.realizesRegular_iff E hm hm' ρ β B o hs
  rw [M.existsUnique_realizesRegular_shifted_iff E hm hm' ρ B o hs hind hP h₀]
  constructor
  · rintro ⟨W,hW⟩ X v hv
    exact ((hr W).mp hW X).matchesLocalAverage _ hc ht ho hv (hκ X)
  intro hA
  obtain ⟨U⟩ := rowLifts_nonempty.{u,v,w,r} (C := C) (μ := μ) M E hm hm' hP hind h hx hφ
  have hex (X : F.OrientedClasses.{u,v,w} μ φ) : ∃ V : UnitaryLift (M.mirrorAction E) X.out.val,
      HasTraceRestriction X V L (M.regularSlice E hm hm' β (supportSigns hn z X).val) := by
    let : Nontrivial X.out.val.Space := (oriented_discreteTerm X).irreducible.1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.out.val.Space)
    have hcont := M.continuousOn_regularSlice E hm hm' hind hP (shifted_none (C := C) (hn := hn) h hx hφ)
      (supportSigns hn z X).val
    exact ((matchesLocalAverage_iff _ hc ht (U X) ho hcont hv (hκ X)).mp (hA X v hv)).exists
  choose V hV using hex
  let W (X : F.OrientedClasses.{u,v,w} μ φ) := (M.liftEquiv (π := X.out.val) E hm hm').symm (V X)
  refine ⟨W,(hr W).mpr fun X => ?_⟩
  change HasTraceRestriction X (M.liftEquiv E hm hm' (W X)) _ _
  rw [show M.liftEquiv E hm hm' (W X) = V X from Equiv.apply_symm_apply _ _]
  exact hV X

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
