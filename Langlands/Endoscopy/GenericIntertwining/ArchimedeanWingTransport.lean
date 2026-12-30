import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingExchange
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTransport

/-! # Dual transport between the two maximal isotropic completions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight MatrixWeight ClassicalForm
open Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.Endoscopy.Parameter (LRep)
open ComplexClassical (TorusCharacter glParameter)
open scoped _root_.Matrix Classical

universe w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

/-- The dual level for the completion obtained by exchanging the middle axes. -/
def otherWingLevel : Levi .even (m+1) where
  level := (swapLast (m+1)).act (wingLevel c).level
  galois := Signed.identity (m+1)
  extended := false

theorem otherWingLevel_fits : Twist.Fits .split (otherWingLevel c) :=
  Signed.act_identity

theorem otherWingLevel_exponent (i : Fin (size .even (m+1))) :
    exponent .even (otherWingLevel c).level i =
      -SplitBC.cutLabel .sp c.finish (epsilonPerm m true i) := by
  have h := Even.Geometry.exponent_row (swapLast (m+1)) (Even.Geometry.raw c.finish)
    (epsilonPerm m true i)
  erw [Even.Geometry.perm_swap (epsilonPerm m true i), Even.Geometry.raw_exp] at h
  erw [Equiv.swap_apply_self] at h
  exact h

theorem wingLevel_standard : (wingLevel c).Standard := by
  refine ⟨?_, (Finset.image_congr (g := id) (fun x _ => Signed.act_identity x)).trans
    Finset.image_id, Signed.act_identity _⟩
  intro r hr
  rcases Coroot.positive_iff.mp hr with ⟨i,j,h,rfl⟩ | ⟨_,i,j,h,rfl⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;>
    try cases e
  · have hle : Even.Geometry.raw c.finish j ≤ Even.Geometry.raw c.finish i := neg_le_neg
      (SplitBC.cutLabel_monotone _ (show SplitBC.row .sp i ≤ SplitBC.row .sp j from h.le))
    simpa [axis, wingLevel, sub_dotProduct] using hle
  · simpa only [axis, wingLevel, add_dotProduct, single_dotProduct, one_mul] using
      add_nonneg (Even.Geometry.raw_nonneg c.finish i) (Even.Geometry.raw_nonneg c.finish j)

theorem otherWingLevel_standard : (otherWingLevel c).Standard := by
  refine ⟨?_, (Finset.image_congr (g := id) (fun x _ => Signed.act_identity x)).trans
    Finset.image_id, Signed.act_identity _⟩
  intro r hr
  rw [← Even.Geometry.swap_positive] at hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  rw [otherWingLevel, Signed.dotProduct_act]
  exact (wingLevel_standard c).1 x hx

theorem wingLevel_relative : (wingLevel c).FullRelative (otherWingLevel c) (swapLast (m+1)) := by
  refine ⟨⟨(fun h => by cases h), fun x => ?_, ?_⟩, rfl, fun h => by cases h⟩
  · simp only [wingLevel, otherWingLevel, Signed.act_identity]
  · ext x
    unfold Levi.pos
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hy
      exact ⟨by rw [← Even.Geometry.swap_positive]; exact Finset.mem_image_of_mem _ hp,
        by rw [otherWingLevel, Signed.dotProduct_act, hz]⟩
    · rintro ⟨hp,hz⟩
      rw [← Even.Geometry.swap_positive] at hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
      rw [otherWingLevel, Signed.dotProduct_act] at hz
      exact ⟨y, Finset.mem_filter.mpr ⟨hy,hz⟩, rfl⟩

section Transport

variable {G : Type} [Group G] [TopologicalSpace G]
    (Φ : Parameter (wingLevel c) .split (1 : G →ₜ* ℂˣ))

/-- Transport the parameter to the second completion by the relative Tits lift. -/
def exchangeWingParameter : Parameter (otherWingLevel c) .split (1 : G →ₜ* ℂˣ) :=
  Φ.transport (wingLevel_fits c) (otherWingLevel_fits c) (wingLevel_relative c).1

theorem exchangeWingParameter_bounded : (exchangeWingParameter c Φ).Bounded ↔ Φ.Bounded :=
  Φ.transport_bounded (wingLevel_fits c) (otherWingLevel_fits c) (wingLevel_relative c).1

theorem exchangeWingParameter_apply (g : G) :
    (exchangeWingParameter c Φ).toFun g = evenExchange m * Φ.toFun g * (evenExchange m)⁻¹ := by
  apply Units.ext
  exact (Φ.transport_swapLast (wingLevel_fits c) (otherWingLevel_fits c)
    (wingLevel_relative c).1 g).trans (twistGroup_orthogonal _)

end Transport

open Langlands.Shimura

local notation "hp" => isPositive_ofStar_complexMatrix (SplitBC.size SplitBC.Family.sp (m+1))

theorem exchangeWingAssembly_apply {G : Type} [Group G] [TopologicalSpace G]
    (φ : ∀ i : c.finish.ends, G →* GL (Fin (c.finish.width i)) ℂ)
    (hc : ∀ i, Continuous (φ i)) (g : G) :
    (exchangeWingParameter c (wingAssembly c φ hc)).toFun g =
      (otherSpecialEquiv c hp (fun i => φ i g)).val.val := by
  rw [exchangeWingParameter_apply]
  rfl

variable {M : Type} [Group M] [TopologicalSpace M]
    {π : HilbertRepresentation.{0,w} M}

theorem realOtherWingParameter {e : c.finish.Blocks ℝ ≃ₜ* M}
    {φ : ∀ i : c.finish.ends, LRep .archimedean RealWeil (c.finish.width i)}
    (h : IsRealProductParameter e π φ) :
    ∃ Φ : Parameter (otherWingLevel c) .split (1 : RealWeil →ₜ* ℂˣ),
      Φ.Bounded ∧ ∀ g, Φ.toFun g = (otherSpecialEquiv c hp (fun i => (φ i).val g)).val.val := by
  obtain ⟨Φ, hΦ, he⟩ := realWingParameter c h
  refine ⟨exchangeWingParameter c Φ, (exchangeWingParameter_bounded c Φ).mpr hΦ, fun g => ?_⟩
  rw [exchangeWingParameter_apply, he]
  rfl

theorem complexOtherWingParameter {e : c.finish.Blocks ℂ ≃ₜ* M}
    {χ : ∀ i : c.finish.ends, TorusCharacter (c.finish.width i)}
    (h : IsComplexProductParameter e π χ) :
    ∃ Φ : Parameter (otherWingLevel c) .split (1 : ComplexWeil →ₜ* ℂˣ),
      Φ.Bounded ∧ ∀ g, Φ.toFun g =
        (otherSpecialEquiv c hp (fun i => glParameter (χ i) g)).val.val := by
  obtain ⟨Φ, hΦ, he⟩ := complexWingParameter c h
  refine ⟨exchangeWingParameter c Φ, (exchangeWingParameter_bounded c Φ).mpr hΦ, fun g => ?_⟩
  rw [exchangeWingParameter_apply, he]
  rfl

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
