import Langlands.Endoscopy.Real.ProductRealRotationTraceIntrinsic
import Langlands.Endoscopy.Real.ProductRealRotationTraceRegion

/-! # Extending the intrinsic regular values across the negative component -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive _root_.InnerProductSpace
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r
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
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin

/-- Use the intrinsic sign transform on the regular compact chart locus and the
supplied sign array everywhere else in the negative component. -/
def extendRegular (b : EvenOrthogonal.Half m → ℕ) (V : NegativeCoset m d → PairSigns m → ℂ)
    (δ : NegativeCoset m d) : PairSigns m → ℂ :=
  if ∃ a, RegularCoordinates δ.val a then regularTransform b δ.val else V δ

variable (b : EvenOrthogonal.Half m → ℕ) (V : NegativeCoset m d → PairSigns m → ℂ)

local notation "S" => M.regularLocus E hm hm'
local notation "δ" => M.negativeCoset E hm hm'

theorem extendRegular_of_mem {g : R.zeroGroup} (hg : g ∈ S) :
    extendRegular b V (δ g) = regularTransform b (δ g).val :=
  ite_eq_left (exists_regularCoordinates_iff.mpr hg)

theorem extendRegular_of_notMem {g : R.zeroGroup} (hg : g ∉ S) :
    extendRegular b V (δ g) = V (δ g) :=
  ite_eq_right (fun h => hg (exists_regularCoordinates_iff.mp h))

theorem measurable_extendRegular (hb : b none = 0) (r : PairSigns m)
    (hV : Measurable fun g : R.zeroGroup => V (δ g) r) :
    Measurable (fun g : R.zeroGroup => extendRegular b V (δ g) r) := by
  have h : Measurable (Set.piecewise S (fun g => regularTransform b (δ g).val r)
      (fun g => V (δ g) r)) := (M.measurable_regularTransform E hm hm' hb r).piecewise
    (M.measurableSet_regularLocus E hm hm') hV
  convert h using 1
  funext g
  by_cases hg : g ∈ S
  · rw [Set.piecewise_eq_of_mem _ _ _ hg,M.extendRegular_of_mem E hm hm' b V hg]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hg,M.extendRegular_of_notMem E hm hm' b V hg]

section Source
variable [NeZero m] {j : Chart d (alternating m)} {J : ComplexChart j} {L : Module.Dual ℂ (algebra m)}

theorem isFactoredOn_extendRegular (hL : C.StableSource hn E J L)
    (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ) :
    M.IsFactoredOn E hm hm' μ C J L η (extendRegular (C.shiftedWeight hn) V) S
      (fun g => (selectedCoordinates (δ g).val).1) (fun g => (selectedCoordinates (δ g).val).2) := by
  unfold IsFactoredOn
  filter_upwards [ae_restrict_mem (M.measurableSet_regularLocus E hm hm')] with g hg
  obtain ⟨⟨i,I,hδ⟩,hu⟩ := selectedCoordinates_spec (exists_regularCoordinates_iff.mpr hg)
  exact ⟨⟨i,I,hδ⟩,hu,(hL.factoredComparison_iff_regularTransform η hδ hu _).mpr
    (M.extendRegular_of_mem E hm hm' _ V hg)⟩

end Source

variable [μ.IsHaarMeasure] {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {a : Move s} (ha : OrientedSpectrum φ (C.exponent a))

include hP hind h hx hφ ha in
theorem existsUnique_extendRegular_iff :
    let v := V ∘ δ
    let o := OrderedPresentation.nonempty h hx ha hn
    let a (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ := recoverTrace e B o (v g)
    let c (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ :=
      fun X => M.regularSlice E hm hm' b (supportSigns hn z X).val g
    (∃! W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val, ∀ f r,
      TraceIntegral μ (fun g => f.val g * extendRegular b V (δ g) r)
        (M.orthogonalTraceTransform E hm hm' ρ W (-1) f r)) ↔
    (∀ᵐ g ∂μ.restrict (S)ᶜ, ∀ r, v g r = alternatingTransform e B o (a g)
      (supportComponent B o (toRotationDual m r))) ∧
    (∀ X, LocallyIntegrable (fun g => c g X) (μ.restrict S) ∧
      LocallyIntegrable (fun g => a g X) (μ.restrict (S)ᶜ)) ∧
    IsTraceSlice (α := M.mirrorAction E) (M.mirrorAction_continuous E hm hm' (-1))
      (fun X f => (∫ g : R.zeroGroup in S, f.val g * c g X ∂μ) +
        ∫ g : R.zeroGroup in (S)ᶜ, f.val g * a g X ∂μ) := by
  intro v o a c
  have hR := connectedRealPointsInnerType A G R hc
  have hs := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  have hS := M.measurableSet_regularLocus E hm hm'
  let u := extendRegular b V ∘ δ
  let A' (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ := recoverTrace e B o (u g)
  have hi (g) (hg : g ∈ S) : A' g = c g := by
    change recoverTrace e B o (extendRegular b V (δ g)) = _
    rw [M.extendRegular_of_mem E hm hm' b V hg,recoverTrace_regularTransform B o hs]
    rfl
  have he : u =ᵐ[μ.restrict (S)ᶜ] v := (ae_restrict_mem hS.compl).mono fun _ hg =>
    M.extendRegular_of_notMem E hm hm' b V hg
  have hi' (X) : (fun g => A' g X) =ᵐ[μ.restrict S] fun g => c g X :=
    (ae_restrict_mem hS).mono fun g hg => congrFun (hi g hg) X
  have he' (X) : (fun g => A' g X) =ᵐ[μ.restrict (S)ᶜ] fun g => a g X :=
    he.mono fun g hg => congrArg (fun p => recoverTrace e B o p X) hg
  refine Iff.trans (M.existsUnique_cosetDensity_iff E hm hm' ρ B hP hind h hx hφ ha (extendRegular b V)) ?_
  refine and_congr ?_ ?_
  · let P (x : PairSigns m → ℂ) := ∀ r, x r = alternatingTransform e B o
      (recoverTrace.{u,v,w} (F := F) (μ := μ) e B o x) (supportComponent B o (toRotationDual m r))
    change (∀ᵐ g ∂μ, P (u g)) ↔ ∀ᵐ g ∂μ.restrict (S)ᶜ, P (v g)
    have hP' : ∀ᵐ g ∂μ.restrict S, P (u g) := by
      filter_upwards [ae_restrict_mem hS] with g hg
      intro r
      change u g r = alternatingTransform e B o (A' g) _
      rw [hi g hg]
      exact (congrFun (M.extendRegular_of_mem E hm hm' b V hg) r).trans
        (regularTransform_eq_alternating (e := e) B o hs r)
    constructor
    · intro h
      filter_upwards [ae_restrict_of_ae h,he] with g hp hg
      exact hg ▸ hp
    · intro h
      apply ae_of_ae_restrict_of_ae_restrict_compl S hP'
      filter_upwards [h,he] with g hp hg
      exact hg.symm ▸ hp
  · have hl (X) : LocallyIntegrable (fun g => A' g X) μ ↔
        LocallyIntegrable (fun g => c g X) (μ.restrict S) ∧
        LocallyIntegrable (fun g => a g X) (μ.restrict (S)ᶜ) := by
      rw [← locallyIntegrable_congr (hi' X),← locallyIntegrable_congr (he' X)]
      simp only [locallyIntegrable_iff_tests hR,← forall_and]
      refine forall_congr' fun f => ?_
      change Integrable _ μ ↔ IntegrableOn _ S μ ∧ IntegrableOn _ (S)ᶜ μ
      rw [← integrableOn_union,Set.union_compl_self,integrableOn_univ]
    rw [← forall_congr' hl]
    refine and_congr_right fun hloc => ?_
    apply iff_of_eq
    apply congrArg (IsTraceSlice (α := M.mirrorAction E) (M.mirrorAction_continuous E hm hm' (-1)))
    funext X f
    rw [← integral_add_compl hS ((locallyIntegrable_iff_tests hR _).mp (hloc X) f)]
    exact congrArg₂ (· + ·)
      (integral_congr_ae ((hi' X).mono fun g hg => congrArg (f.val g * ·) hg))
      (integral_congr_ae ((he' X).mono fun g hg => congrArg (f.val g * ·) hg))

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
