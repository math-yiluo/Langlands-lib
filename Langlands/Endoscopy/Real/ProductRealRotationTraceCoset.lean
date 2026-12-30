import Langlands.Endoscopy.Real.ProductRealRotationTraceRecovery
import Langlands.Endoscopy.Real.ProductRealRotationTraceComparison

/-! # Full sign densities on the determinant minus one component -/
noncomputable section
set_option autoImplicit false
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

/-- The determinant minus one component of the real orthogonal group. -/
abbrev NegativeCoset (m : ℕ) (d : ℝˣ) :=
  {δ : EvenOrthogonal.full m d // (EvenOrthogonal.det m d δ).val = -1}

/-- Coordinates for the negative coset, carrying the norm-one group variable to the
argument of the twisted character. -/
def negativeCoset (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) :
    R.zeroGroup ≃ₜ NegativeCoset m d where
  toFun g := ⟨M.mirrorEquiv E ⟨g.val,-1⟩,by
    refine (M.det_mirrorAssemble E ⟨g.val,-1⟩).trans ?_
    simp⟩
  invFun δ := (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm ((M.mirrorEquiv E).symm δ.val).left
  left_inv g := by
    simp only [MulEquiv.symm_apply_apply]
    rfl
  right_inv δ := by
    apply Subtype.ext
    let x := (M.mirrorEquiv E).symm δ.val
    have he : M.mirrorEquiv E x = δ.val := MulEquiv.apply_symm_apply _ _
    have hr : x.right = -1 := by
      apply Units.ext
      apply Int.cast_injective (α := ℝ)
      rw [← M.det_mirrorAssemble E]
      change (EvenOrthogonal.det m d (M.mirrorEquiv E x)).val = _
      rw [he,δ.property]
      simp
    change M.mirrorEquiv E ⟨x.left,-1⟩ = δ.val
    rw [← hr]
    exact he
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (M.mirrorEquiv_continuous E hm).comp
    apply (homeomorphProd _).isEmbedding.isInducing.continuous_iff.mpr
    exact continuous_subtype_val.prodMk continuous_const
  continuous_invFun := (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm.continuous.comp
    ((continuous_left _).comp ((M.mirrorEquiv_symm_continuous E hm').comp continuous_subtype_val))

theorem negativeCoset_apply (g : R.zeroGroup) :
    (M.negativeCoset E hm hm' g).val = M.inclusion g * E.realMirror := by
  change M.mirrorEquiv E ⟨g.val,-1⟩ = _
  rw [mirrorEquiv_apply,E.mirrorComponent_neg]
  rfl

theorem negativeCoset_cartan (t : R.cartanSubgroup 𝔥) :
    E.Realizes (M.negativeCoset E hm hm' t.val).val (F.toTorus hc ht t ∘ chamberOrder hn) :=
  M.mirrorEquiv_realizes E t

private theorem unique_and {ι : Type*} {P : Prop} {Q : ι → Prop} :
    (∃! i, P ∧ Q i) ↔ P ∧ ∃! i, Q i := by
  constructor
  · rintro ⟨i,⟨hp,hq⟩,hu⟩
    exact ⟨hp,i,hq,fun j hj => hu j ⟨hp,hj⟩⟩
  · rintro ⟨hp,i,hq,hu⟩
    exact ⟨i,⟨hp,hq⟩,fun j hj => hu j hj.2⟩

variable [μ.IsHaarMeasure] {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {a : Move s} (ha : OrientedSpectrum φ (C.exponent a))
  (V : NegativeCoset m d → PairSigns m → ℂ)

include B hP hind h hx hφ ha in
/-- Characterize unique realization on all smooth tests for arbitrary proposed densities
on the negative coset. -/
theorem existsUnique_cosetDensity_iff :
    let v := V ∘ M.negativeCoset E hm hm'
    let ho := OrderedPresentation.nonempty h hx ha hn
    let b (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ := recoverTrace e B ho (v g)
    (∃! W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val, ∀ f r,
      TraceIntegral μ (fun g => f.val g * v g r)
        (M.orthogonalTraceTransform E hm hm' ρ W (-1) f r)) ↔
    (∀ᵐ g ∂μ, ∀ t, v g t = alternatingTransform e B ho (b g)
      (supportComponent B ho (toRotationDual m t))) ∧
    (∀ X, LocallyIntegrable (fun g => b g X) μ) ∧
      IsTraceSlice (α := M.mirrorAction E) (M.mirrorAction_continuous E hm hm' (-1))
        (fun X f => ∫ g : R.zeroGroup, f.val g * b g X ∂μ) := by
  intro v ho b
  have hs := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  obtain ⟨U⟩ := rowLifts_nonempty.{u,v,w,r} (C := C) (μ := μ) M E hm hm' hP hind h hx hφ
  let eV : ((X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val) ≃
      F.RowLifts.{u,v,w} μ φ (M.mirrorAction E) :=
    Equiv.piCongrRight fun X => M.liftEquiv (π := X.out.val) E hm hm'
  have hR := connectedRealPointsInnerType A G R hc
  have hl : (∀ X, LocallyIntegrable (fun g => b g X) μ) ↔
      ∀ X (f : TestFunction R 1), Integrable (fun g : R.zeroGroup => f.val g * b g X) μ :=
    forall_congr' fun X => locallyIntegrable_iff_tests hR _
  rw [hl,← existsUnique_traceIntegrals_iff (M.mirrorAction_continuous E hm hm' (-1)) hc ht U μ
    (fun X f g => f.val g * b g X),← unique_and]
  apply eV.existsUnique_congr
  intro W
  simp only [orthogonalTraceTransform_eq]
  have H := traceTransform_represents_iff (e := e) B ho (eV W) ρ (-1) hs v hR
  simp only [inv_neg,inv_one] at H
  exact H

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
