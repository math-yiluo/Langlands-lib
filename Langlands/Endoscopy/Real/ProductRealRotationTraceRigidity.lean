import Langlands.Endoscopy.Real.ProductRealRotationTraceCompletion
import Langlands.Endoscopy.Real.ProductRealRotationTraceRestriction

/-! # Determining orthogonal lifts from regular elliptic values -/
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

local notation "S" => M.regularLocus E hm hm'
local notation "δ" => M.negativeCoset E hm hm'

/-- Some choice of values on the rest of the negative component completes the
regular elliptic values to densities for the sign transforms of these lifts. -/
def RealizesRegular (b : EvenOrthogonal.Half m → ℕ)
    (W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val) : Prop :=
  ∃ V : NegativeCoset m d → PairSigns m → ℂ, ∀ f r,
    TraceIntegral μ (fun g => f.val g * extendRegular b V (δ g) r)
      (M.orthogonalTraceTransform E hm hm' ρ W (-1) f r)

variable (b : EvenOrthogonal.Half m → ℕ) {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (o : Nonempty (OrderedPresentation hn φ))
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))

include B o hs in
theorem realizesRegular_iff
    (W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val) :
    M.RealizesRegular E hm hm' ρ b W ↔ ∀ X, HasTraceRestriction X ((W X).toLift E hm)
      S (M.regularSlice E hm hm' b (supportSigns hn z X).val) := by
  let U : F.RowLifts.{u,v,w} μ φ (M.mirrorAction E) := fun X => (W X).toLift E hm
  let c (X : F.OrientedClasses.{u,v,w} μ φ) := M.regularSlice E hm hm' b (supportSigns hn z X).val
  have hS := M.measurableSet_regularLocus E hm hm'
  unfold RealizesRegular
  simp only [orthogonalTraceTransform_eq]
  constructor
  · rintro ⟨V,hV⟩ X
    refine ⟨fun g => recoverTrace e B o (extendRegular b V (δ g)) X,?_,?_⟩
    · filter_upwards [ae_restrict_mem hS] with g hg
      rw [M.extendRegular_of_mem E hm hm' b V hg,recoverTrace_regularTransform B o hs]
      rfl
    · intro f
      simpa only [inv_neg,inv_one,U,Function.comp_apply] using traceTransform_recoverTrace (e := e) B o U ρ (-1) f hs
        (extendRegular b V ∘ δ) (hV f) X
  · intro h
    choose a ha ht' using h
    let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
    let T (g : R.zeroGroup) (r : PairSigns m) := alternatingTransform e B o (fun X => a X g)
      (supportComponent B o (toRotationDual m r))
    let V := T ∘ (δ).symm
    have he : (extendRegular b V ∘ δ) =ᵐ[μ] T := by
      apply ae_of_ae_restrict_of_ae_restrict_compl S
      · have hall : ∀ᵐ g ∂μ.restrict S, ∀ X, a X g = c X g := ae_all_iff.mpr ha
        filter_upwards [ae_restrict_mem hS,hall] with g hg he
        change extendRegular b V (δ g) = T g
        rw [M.extendRegular_of_mem E hm hm' b V hg]
        funext r
        unfold T
        rw [show (fun X => a X g) = (fun X => c X g) from funext he]
        exact regularTransform_eq_alternating (e := e) B o hs r
      · filter_upwards [ae_restrict_mem hS.compl] with g hg
        change extendRegular b V (δ g) = T g
        rw [M.extendRegular_of_notMem E hm hm' b V hg]
        exact congrArg T ((δ).symm_apply_apply g)
    refine ⟨V,fun f => ?_⟩
    have ht'' (X) := ht' X f
    refine (traceTransform_density_iff (e := e) B o U ρ (-1) f hs μ
      (fun g X => f.val g * a X g) (fun g r => f.val g * extendRegular b V (δ g) r) ?_).mpr ?_
    · intro r
      filter_upwards [he] with g hg
      change extendRegular b V (δ g) = T g at hg
      rw [hg]
      simp only [T,alternatingTransform,finsum_eq_sum_of_fintype,Finset.mul_sum,
        mul_left_comm (f.val g)]
    · simpa only [inv_neg,inv_one,U] using ht''

include B o hs in
/-- The complement may vary with the family. Uniqueness is only asserted for the lifts. -/
theorem existsUnique_realizesRegular_iff :
    (∃! W, M.RealizesRegular E hm hm' ρ b W) ↔
      (∃ W, M.RealizesRegular E hm hm' ρ b W) ∧
      ∀ X : F.OrientedClasses.{u,v,w} μ φ,
        ¬ M.regularSlice E hm hm' b (supportSigns hn z X).val =ᵐ[μ.restrict S] 0 := by
  have hv := M.realizesRegular_iff E hm hm' ρ b B o hs
  constructor
  · rintro ⟨W,hW,hu⟩
    refine ⟨⟨W,hW⟩,fun X => ?_⟩
    have hw := (hv W).mp hW
    let L := M.liftEquiv (π := X.out.val) E hm hm'
    refine ((existsUnique_traceRestriction_iff (α := M.mirrorAction E) hc ht X S _).mp
      ⟨L (W X),hw X,?_⟩).2
    intro U hU
    let W' := Function.update W X (L.symm U)
    have he : W' = W := by
      apply hu
      apply (hv W').mpr
      intro Z
      by_cases hz : Z = X
      · subst Z
        change HasTraceRestriction X (L (W' X)) S _
        rw [show W' X = L.symm U from Function.update_self _ _ _,Equiv.apply_symm_apply]
        exact hU
      · rw [show W' Z = W Z from Function.update_of_ne hz _ _]
        exact hw Z
    have he' := congrArg L (congrFun he X)
    rwa [show W' X = L.symm U from Function.update_self _ _ _,Equiv.apply_symm_apply] at he'
  · rintro ⟨⟨W,hW⟩,hnz⟩
    refine ⟨W,hW,fun W' hW' => ?_⟩
    funext X
    apply (M.liftEquiv (π := X.out.val) E hm hm').injective
    exact ((hv W').mp hW' X).unique hc ht ((hv W).mp hW X) (hnz X)

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
