import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPlaneProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductPermutation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingDual

/-! # Twisting along the final split orthogonal plane -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.Weil.Archimedean
open Langlands.Endoscopy.Parameter (LRep)
open ArchimedeanGLFactor ClassicalAdjoint ComplexClassical
open EvenOrthogonal.MatrixModel (mid)
open scoped _root_.Matrix Classical

universe w
variable {m : ℕ} (c : EvenOrthogonal.Cuts m) (hc : c.last = m) (t : ℝ)

/-- The twist exponent is supported on the coordinate of the residual plane. -/
def planeWeight (i : c.finish.ends) : ℝ := if i = planeEnd c then t else 0

/-- Central element of the GL product for a given Weil norm. -/
def planePower (r : ℝˣ) : c.finish.Blocks ℂ := fun i =>
  Units.map (Matrix.scalar (Fin (c.finish.width i)) : ℂ →+* _).toMonoidHom
    (Units.mk0 (((r : ℝ) : ℂ) ^ ((planeWeight c t i : ℂ) * Complex.I))
      (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr r.ne_zero))))

private theorem planePower_val (r : ℝˣ) (i : c.finish.ends) :
    (planePower c t r i).val = (((r : ℝ) : ℂ) ^ ((planeWeight c t i : ℂ) * Complex.I)) •
        (1 : Matrix (Fin (c.finish.width i)) (Fin (c.finish.width i)) ℂ) := by
  change Matrix.scalar _ _ = _
  rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rfl

theorem planePower_mul (r : ℝˣ) (a : c.finish.Blocks ℂ) (i : c.finish.ends) :
    ((planePower c t r * a) i).val = (((r : ℝ) : ℂ) ^ ((planeWeight c t i : ℂ) * Complex.I)) •
      (a i).val := by
  rw [Pi.mul_apply, Units.val_mul, planePower_val, smul_mul_assoc, one_mul]

theorem planePower_commute (r : ℝˣ) (a : c.finish.Blocks ℂ) :
    Commute (wingMatrix c (planePower c t r)) (wingMatrix c a) := by
  apply Commute.map
  change planePower c t r * a = a * planePower c t r
  funext i
  apply Units.ext
  rw [planePower_mul, Pi.mul_apply, Units.val_mul, planePower_val, mul_smul_comm, mul_one]

private theorem permuteBlocks_id {ι : Type} (a : ι → ℕ) (T : ℕ → Type) (x : ∀ i, T (a i)) :
    permuteBlocks (n := a) (Equiv.refl ι) rfl T x = x := by
  funext i
  exact permuteBlocks_apply (n := a) (Equiv.refl ι) rfl T x i

section Real

local notation "hp" => isPositive_ofStar_realMatrix (SplitBC.size SplitBC.Family.sp (m+1))
local notation "P" => splitEvenPair c hp
local notation "E" => planeProductEquiv c hp hc

/-- Twist on the original real Levi, evaluated through its completed chart. -/
def realPlaneTwist (π : HilbertRepresentation.{0,w} (P).leviSubgroup) :=
  permuteProduct (n := c.finish.width) (Equiv.refl _) rfl E E
    (fun i => realSigned (c.finish.width i) false (planeWeight c t i)) π

set_option maxHeartbeats 600000 in
theorem realPlaneTwist_action (π : HilbertRepresentation.{0,w} (P).leviSubgroup)
    (g : (P).leviSubgroup) (v : π.Space) :
    (realPlaneTwist c hc t π).action g v =
      ((|g.val.val.val (mid m) (mid m)| : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) • π.action g v := by
  let b := (E).symm g
  have hb : E b = g := (E).apply_symm_apply g
  rw [← hb, ← planeProductEquiv_det c hp hc b]
  refine (permuteProduct_action (n := c.finish.width) (Equiv.refl _) rfl E E
    (fun i => realSigned (c.finish.width i) false (planeWeight c t i)) π b v).trans ?_
  change (∏ i, ((|(b i).val.det| : ℝ) : ℂ) ^ ((planeWeight c t i : ℂ) * Complex.I)) •
    π.action (E b) v = _
  rw [Finset.prod_eq_single_of_mem (planeEnd c) (Finset.mem_univ _)]
  · simp [planeWeight]
  · intro i _ hi
    simp [planeWeight, hi]

theorem realPlaneTwist_parameter {π : HilbertRepresentation.{0,w} (P).leviSubgroup}
    {φ : ∀ i : c.finish.ends, LRep .archimedean RealWeil (c.finish.width i)}
    (hφ : IsRealProductParameter E π φ) :
    ∃ ψ, IsRealProductParameter E (realPlaneTwist c hc t π) ψ ∧
      ∃ Φ : Parameter (wingLevel c) .split (1 : RealWeil →ₜ* ℂˣ), Φ.Bounded ∧
        ∀ g, Φ.toFun g = wingMatrix c (fun i => (ψ i).val g) ∧
          Φ.toFun g = wingMatrix c (planePower c t (RealWeil.norm g)) *
            wingMatrix c (fun i => (φ i).val g) := by
  obtain ⟨ψ, hψ, he⟩ := hφ.permute (n := c.finish.width) (Equiv.refl _) rfl E
    (fun _ => false) (planeWeight c t)
  obtain ⟨Φ, hb, hΦ⟩ := realWingParameter c hψ
  refine ⟨ψ, hψ, Φ, hb, fun g => ⟨hΦ g, ?_⟩⟩
  rw [hΦ, ← map_mul]
  apply congrArg (wingMatrix c)
  funext i
  apply Units.ext
  rw [planePower_mul]
  have hi := he i g
  rw [permuteBlocks_id] at hi
  exact hi

end Real

section Complex

local notation "hp" => isPositive_ofStar_complexMatrix (SplitBC.size SplitBC.Family.sp (m+1))
local notation "P" => splitEvenPair c hp
local notation "E" => planeProductEquiv c hp hc

/-- Twist on the original complex Levi using the squared modulus convention. -/
def complexPlaneTwist (π : HilbertRepresentation.{0,w} (P).leviSubgroup) :=
  permuteProduct (n := c.finish.width) (Equiv.refl _) rfl E E
    (fun i => complexSigned (c.finish.width i) false false (planeWeight c t i)) π

set_option maxHeartbeats 600000 in
theorem complexPlaneTwist_action (π : HilbertRepresentation.{0,w} (P).leviSubgroup)
    (g : (P).leviSubgroup) (v : π.Space) :
    (complexPlaneTwist c hc t π).action g v =
      (‖g.val.val.val (mid m) (mid m)‖ : ℂ) ^ (2 * ((t : ℂ) * Complex.I)) • π.action g v := by
  let b := (E).symm g
  have hb : E b = g := (E).apply_symm_apply g
  rw [← hb, ← planeProductEquiv_det c hp hc b]
  refine (permuteProduct_action (n := c.finish.width) (Equiv.refl _) rfl E E
    (fun i => complexSigned (c.finish.width i) false false (planeWeight c t i)) π b v).trans ?_
  change (∏ i, (complexSigned (c.finish.width i) false false (planeWeight c t i)).χ (b i)) •
    π.action (E b) v = _
  have hv (i : c.finish.ends) :
      (complexSigned (c.finish.width i) false false (planeWeight c t i)).χ (b i) =
        (‖(b i).val.det‖ : ℂ) ^ (2 * ((planeWeight c t i : ℂ) * Complex.I)) :=
    complex_det_character _ _
  simp_rw [hv]
  rw [Finset.prod_eq_single_of_mem (planeEnd c) (Finset.mem_univ _)]
  · simp [planeWeight]
  · intro i _ hi
    simp [planeWeight, hi]

theorem complexPlaneTwist_parameter {π : HilbertRepresentation.{0,w} (P).leviSubgroup}
    {χ : ∀ i : c.finish.ends, TorusCharacter (c.finish.width i)}
    (hχ : IsComplexProductParameter E π χ) :
    let ξ := fun i => shiftCharacters (χ i) (planeWeight c t i)
    IsComplexProductParameter E (complexPlaneTwist c hc t π) ξ ∧
      ∃ Φ : Parameter (wingLevel c) .split (1 : ComplexWeil →ₜ* ℂˣ), Φ.Bounded ∧
        ∀ g, Φ.toFun g = wingMatrix c (fun i => glParameter (ξ i) g) ∧
          Φ.toFun g = wingMatrix c (planePower c t (complexNorm g)) *
            wingMatrix c (fun i => glParameter (χ i) g) := by
  have hξ := hχ.permute (n := c.finish.width) (Equiv.refl _) rfl E
    (fun _ => false) (fun _ => false) (planeWeight c t)
  unfold permuteCharacters at hξ
  rw [permuteBlocks_id] at hξ
  obtain ⟨Φ, hb, hΦ⟩ := complexWingParameter c hξ
  refine ⟨hξ, Φ, hb, fun g => ⟨hΦ g, ?_⟩⟩
  rw [hΦ, ← map_mul]
  apply congrArg (wingMatrix c)
  funext i
  apply Units.ext
  rw [planePower_mul]
  exact glParameter_shiftCharacters (χ i) (planeWeight c t i) g

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
