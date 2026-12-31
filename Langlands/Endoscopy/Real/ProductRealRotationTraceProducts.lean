import Langlands.Endoscopy.Real.ProductRealRotationTraceRecovery
import Langlands.Endoscopy.Real.ProductRealRotationTraceNormalization
import Langlands.Endoscopy.Real.ProductRealRotationTraceRigidity
import Langlands.Endoscopy.Real.ProductRealRotationTraceHaar

/-! # Normalizing lifts by products on the regular locus -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open Filter SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {X : F.OrientedClasses.{u,v,w} μ φ} {U V : UnitaryLift α X.out.val}
  {S : Set R.zeroGroup} {c : R.zeroGroup → ℂ}

/-- A single lift has a global trace density whose two-point products agree with the
prescribed ones on the region, using successive almost everywhere quantifiers. -/
def HasTraceProductRestriction (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val)
    (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) : Prop :=
  ∃ a : R.zeroGroup → ℂ, HasTraceRestriction X U S a ∧
    ∀ᵐ g ∂μ.restrict S, ∀ᵐ h ∂μ.restrict S, a g * a h = c g * c h

/-- Use three good pairs to recover a square without specializing an almost everywhere
identity to the diagonal. -/
theorem ae_eq_or_neg_of_pair_products {D : Type*} {l : Filter D} {a c : D → ℂ}
    (hn : ¬ c =ᶠ[l] 0) (h : ∀ᶠ g in l, ∀ᶠ t in l, a g * a t = c g * c t) :
    a =ᶠ[l] c ∨ a =ᶠ[l] -c := by
  have hf : ∃ᶠ g in l, c g ≠ 0 := not_eventually.mp hn
  obtain ⟨g,hg,hg'⟩ := (hf.and_eventually h).exists
  obtain ⟨t,ht,hgt,ht'⟩ := (hf.and_eventually (hg'.and h)).exists
  obtain ⟨r,hr,hgr,htr⟩ := (hf.and_eventually (hg'.and ht')).exists
  have he : a g ^ 2 = c g ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero ht hr)
    calc
      _ = a g * a t * (a g * a r) := by rw [mul_mul_mul_comm,htr,sq]
      _ = _ := by rw [hgt,hgr,mul_mul_mul_comm,sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · left
    filter_upwards [hg'] with x hx
    rw [he] at hx
    exact mul_left_cancel₀ hg hx
  · right
    filter_upwards [hg'] with x hx
    rw [he,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at hx
    exact mul_left_cancel₀ hg hx

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

include hc ht in
theorem hasTraceProductRestriction_iff (U : UnitaryLift α X.out.val)
    (hn : ¬ c =ᵐ[μ.restrict S] 0) : HasTraceProductRestriction X U S c ↔
      ∃! V : UnitaryLift α X.out.val, HasTraceRestriction X V S c := by
  rw [existsUnique_traceRestriction_iff hc ht,and_iff_left hn]
  constructor
  · rintro ⟨a,ha,h⟩
    rcases ae_eq_or_neg_of_pair_products hn h with he|he
    · exact ⟨U,ha.congr he⟩
    · let ν := Units.map (Int.castRingHom ℂ).toMonoidHom
      refine ⟨U.twist ν,(ha.twist ν).congr ?_⟩
      filter_upwards [he] with g hg
      simp [ν,hg]
  · rintro ⟨V,hV⟩
    obtain ⟨ν,hν⟩ := (V.twistEquiv (oriented_discreteTerm X).irreducible
      ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))).surjective U
    change V.twist ν = U at hν
    subst U
    refine ⟨_,hV.twist ν,Eventually.of_forall fun g => Eventually.of_forall fun t => ?_⟩
    rw [mul_mul_mul_comm,← Units.val_mul,← map_mul,Int.units_mul_self,map_one,Units.val_one,one_mul]

namespace RotationModel
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
variable {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  {Y : FullSigns hn φ C} (ρ : RowExtensions.{u,v,w} F μ Y z)
  {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n)) (o : Nonempty (OrderedPresentation hn φ))
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P) [μ.IsOpenPosMeasure]
  (h₀ : C.weight (chamberOrder hn none) = 0)

include hind hP h₀ in
theorem regularSlice_shifted_not_ae_zero (y : RotationSigns z) :
    ¬ M.regularSlice E hm hm' (C.shiftedWeight hn) y.val =ᵐ[μ.restrict (M.regularLocus E hm hm')] 0 := by
  rw [Chamber.shiftedWeight,← (Chamber.stableWeight_descending_iff (C := C) (hn := hn)).mpr h₀]
  exact (M.regularSlice_not_ae_zero_iff E hm hm' hind hP (C.descending_strictAnti hn)
    (C.descending_pos hn) μ).mpr y.property

include B o hs hind hP h₀ in
theorem existsUnique_realizesRegular_shifted_iff :
    (∃! W, M.RealizesRegular E hm hm' ρ (C.shiftedWeight hn) W) ↔
      ∃ W, M.RealizesRegular E hm hm' ρ (C.shiftedWeight hn) W := by
  rw [M.existsUnique_realizesRegular_iff E hm hm' ρ _ B o hs]
  exact and_iff_left fun X => M.regularSlice_shifted_not_ae_zero E hm hm' hind hP h₀
    (supportSigns hn z X)

include B o hs hind hP h₀ in
theorem existsUnique_realizesRegular_products_iff
    (U : F.RowLifts.{u,v,w} μ φ (M.mirrorAction E)) :
    (∃! W, M.RealizesRegular E hm hm' ρ (C.shiftedWeight hn) W) ↔
      ∀ X, HasTraceProductRestriction X (U X) (M.regularLocus E hm hm')
        (M.regularSlice E hm hm' (C.shiftedWeight hn) (supportSigns hn z X).val) := by
  rw [M.existsUnique_realizesRegular_shifted_iff E hm hm' ρ B o hs hind hP h₀]
  have hr := M.realizesRegular_iff E hm hm' ρ (C.shiftedWeight hn) B o hs
  have hp (X : F.OrientedClasses.{u,v,w} μ φ) := hasTraceProductRestriction_iff hc ht (X := X) (U X)
    (M.regularSlice_shifted_not_ae_zero (μ := μ) E hm hm' hind hP h₀ (supportSigns hn z X))
  constructor
  · rintro ⟨W,hW⟩ X
    have h := (hr W).mp hW X
    exact (hp X).mpr ⟨_,h,fun V hV => hV.unique hc ht h
      (M.regularSlice_shifted_not_ae_zero E hm hm' hind hP h₀ (supportSigns hn z X))⟩
  · intro h
    choose V hV using fun X => ((hp X).mp (h X)).exists
    let W (X : F.OrientedClasses.{u,v,w} μ φ) := (M.liftEquiv (π := X.out.val) E hm hm').symm (V X)
    refine ⟨W,(hr W).mpr fun X => ?_⟩
    change HasTraceRestriction X (M.liftEquiv E hm hm' (W X)) _ _
    rw [show M.liftEquiv E hm hm' (W X) = V X from Equiv.apply_symm_apply _ _]
    exact hV X

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
