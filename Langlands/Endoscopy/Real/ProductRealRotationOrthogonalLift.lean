import Langlands.Endoscopy.Real.ProductRealRotationMirrorGroup
import Langlands.Endoscopy.Real.ProductRealRotationTraceTransform

/-! # Unitary lifts of oriented representatives to the full orthogonal group -/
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
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e) {π : HilbertRepresentation.{v,w} G}

open EvenOrthogonal (full special)
namespace RotationModel

/-- The embedding into the full real orthogonal group coming from the model. -/
def inclusion (M : F.RotationModel hc ht hn e) : G →* full m d :=
  (special m d).subtype.comp M.groupIso.toMonoidHom

/-- Extensions to the full orthogonal group with the original action on the same space. -/
structure OrthogonalLift (M : F.RotationModel hc ht hn e) (π : HilbertRepresentation.{v,w} G) where
  action : full m d →* (π.Space →L[ℂ] π.Space)
  restrict : action.comp M.inclusion = π.action
  continuous : Langlands.Archimedean.IsContinuousRepresentation action
  unitary : ∀ p x y, ⟪action p x, action p y⟫_ℂ = ⟪x, y⟫_ℂ

namespace OrthogonalLift

variable {M}

abbrev rep (V : M.OrthogonalLift π) : HilbertRepresentation.{0,w} (full m d) where
  Space := π.Space
  action := V.action
  continuous_action := V.continuous

theorem irreducible (V : M.OrthogonalLift π) (hi : π.IsIrreducible) : V.rep.IsIrreducible := by
  refine ⟨hi.1,fun W hW hw => hi.2 W hW ?_⟩
  intro g x hx
  rw [← V.restrict]
  exact hw (M.inclusion g) x hx

/-- Pull a full orthogonal action back along the chart assembly map. -/
def toLift (hm : Continuous M.iso) (V : M.OrthogonalLift π) : UnitaryLift (M.mirrorAction E) π where
  action := V.action.comp (M.mirrorEquiv E).toMonoidHom
  restrict := by
    apply MonoidHom.ext
    intro g
    change V.action (M.mirrorEquiv E (inl g)) = _
    rw [M.mirrorEquiv_inl]
    exact DFunLike.congr_fun V.restrict g
  continuous := V.continuous.comp (((M.mirrorEquiv_continuous E hm).comp continuous_fst).prodMk continuous_snd)
  unitary x := V.unitary _

/-- Extend over the full orthogonal group using the inverse of the chart assembly map. -/
def ofLift (hm' : Continuous M.iso.symm) (U : UnitaryLift (M.mirrorAction E) π) : M.OrthogonalLift π where
  action := U.action.comp (M.mirrorEquiv E).symm.toMonoidHom
  restrict := by
    apply MonoidHom.ext
    intro g
    change U.action ((M.mirrorEquiv E).symm (M.groupIso g).val) = _
    rw [← M.mirrorEquiv_inl E g,MulEquiv.symm_apply_apply]
    exact DFunLike.congr_fun U.restrict g
  continuous := U.continuous.comp (((M.mirrorEquiv_symm_continuous E hm').comp continuous_fst).prodMk continuous_snd)
  unitary x := U.unitary _

end OrthogonalLift

variable (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

/-- The two presentations of lifts are equivalent on the fixed Hilbert space. -/
def liftEquiv (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) :
    M.OrthogonalLift π ≃ UnitaryLift (M.mirrorAction E) π where
  toFun := OrthogonalLift.toLift E hm
  invFun := OrthogonalLift.ofLift E hm'
  left_inv := by
    rintro ⟨ρ,hr,hc,hu⟩
    have hρ : (ρ.comp (M.mirrorEquiv E).toMonoidHom).comp (M.mirrorEquiv E).symm.toMonoidHom = ρ := by
      ext g : 1
      exact congrArg ρ ((M.mirrorEquiv E).apply_symm_apply g)
    simp only [OrthogonalLift.toLift,OrthogonalLift.ofLift,hρ]
  right_inv := by
    rintro ⟨ρ,hr,hc,hu⟩
    have hρ : (ρ.comp (M.mirrorEquiv E).symm.toMonoidHom).comp (M.mirrorEquiv E).toMonoidHom = ρ := by
      ext g : 1
      exact congrArg ρ ((M.mirrorEquiv E).symm_apply_apply g)
    simp only [OrthogonalLift.toLift,OrthogonalLift.ofLift,hρ]

theorem toLift_component (hm : Continuous M.iso) (V : M.OrthogonalLift π) (a : ℤˣ) :
    (V.toLift E hm).action (inr a) = V.action (E.mirrorComponent a) := by
  change V.action ((M.groupIso 1).val * E.mirrorComponent a) = _
  rw [map_one,Subgroup.coe_one,one_mul]

theorem toLift_cartan (hm : Continuous M.iso) (V : M.OrthogonalLift π) (t : R.cartanSubgroup 𝔥)
    {δ : full m d} (hδ : E.Realizes δ (F.toTorus hc ht t ∘ chamberOrder hn)) :
    (V.toLift E hm).action ⟨t.val.val,-1⟩ = V.action δ := by
  change V.action (M.mirrorEquiv E _) = _
  apply congrArg V.action
  exact (show ExtendsReal _ _ from M.mirrorEquiv_realizes E t).unique hδ

section
variable (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure] {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)

include C hP hind h hx hφ hm hm' in
theorem rowLifts_nonempty : Nonempty (F.RowLifts.{u,v,w} μ φ (M.mirrorAction E)) := by
  exact ⟨fun X => (oriented_lift (C := C) hc ht hP hind h hx hφ M E
    (M.mirrorAction_marked E hind hm hm') X).some⟩

include C hP hind h hx hφ hm hm' E in
theorem orthogonalLifts_nonempty :
    Nonempty ((X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val) := by
  obtain ⟨U⟩ := rowLifts_nonempty.{u,v,w,r} (C := C) (μ := μ) M E hm hm' hP hind h hx hφ
  exact ⟨fun X => OrthogonalLift.ofLift E hm' (U X)⟩

end

theorem orthogonalTrace_spec (hm : Continuous M.iso) (X : F.OrientedClasses.{u,v,w} μ φ)
    (V : M.OrthogonalLift X.out.val) (a : ℤˣ) (f : TestFunction R 1) :
    HasTwistedTraceOn X.out.val.action R.zeroGroup μ f.val (V.action (E.mirrorComponent a))
      (orientedTrace X (V.toLift E hm) a f) := by
  rw [← M.toLift_component E hm V a]
  exact orientedTrace_spec X _ a f

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
