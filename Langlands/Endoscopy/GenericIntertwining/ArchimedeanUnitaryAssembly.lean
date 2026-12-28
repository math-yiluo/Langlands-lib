import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitaryDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

/-! # Assembly of unitary Levi parameters over the real Weil group

Restriction of scalars uses the two representatives `1,j`. Taking the complex
part after left multiplication by `j` includes the factor from `j² = -1`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight MatrixWeight
open Langlands.Weil.Archimedean RealWeil
open SplitBC (Family Index blockPos)
open Langlands.Endoscopy.Parameter (ComplexGL BoundedOnWeil)
open Langlands.Endoscopy.Parameter.UnitaryExtension (theta action)
open Langlands.Endoscopy.Real.TemperedParameter (UnitaryParameter theta_matrix)
open Langlands.Endoscopy.Real.Unitary (restriction H jLift mem_H)
open ArchimedeanClassical (component)
open scoped _root_.Matrix Classical

theorem realComponent_eq_one (w : RealWeil) : component w = 1 ↔ w.parity = false := by
  change (if w.parity then (-1 : ℂˣ) else 1) = 1 ↔ _
  cases w.parity <;> simp

/-- The second complex coordinate in the induction from the complex Weil group. -/
def secondPart (w : RealWeil) : ComplexWeil := (j * w).complexPart

theorem continuous_secondPart : Continuous secondPart :=
  continuous_complexPart.comp (continuous_const.mul continuous_id)

theorem secondPart_ofComplex (z : ComplexWeil) : secondPart (ofComplex z) = star z := by
  change (1 : ℂˣ) * star z * 1 = star z
  simp

theorem secondPart_j : secondPart j = -1 := by rw [secondPart, j_sq]; rfl

private theorem first_mul (w v : RealWeil) : (w * v).complexPart =
    w.complexPart * (if w.parity = false then v.complexPart else secondPart v) := by
  change w.complexPart * (if w.parity then star v.complexPart else v.complexPart) *
    (if w.parity && v.parity then -1 else 1) = w.complexPart * (if w.parity = false then
      v.complexPart else (1 : ℂˣ) * star v.complexPart * (if v.parity then -1 else 1))
  cases w.parity <;> simp

private theorem second_mul (w v : RealWeil) : secondPart (w * v) =
    secondPart w * (if w.parity = false then secondPart v else v.complexPart) := by
  unfold secondPart
  rw [← mul_assoc, first_mul, parity_mul]
  cases w.parity <;> rfl

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (φ : ∀ i : c.ends, ComplexWeil →* ComplexGL (c.width i))
    (ψ : UnitaryParameter (SplitBC.size b (n - c.last)))

/-- The labelled Levi cocycle before the standard matrix embedding. -/
def unitaryLeviWeil (w : RealWeil) : UnitaryDualBlocks b c :=
  ((fun i => φ i w.complexPart, fun i => φ i (secondPart w)), (ψ.param.hom w).left)

theorem unitaryLeviWeil_complex (z : ComplexWeil) :
    unitaryLeviWeil b c φ ψ (ofComplex z) =
      ((fun i => φ i z, fun i => φ i (star z)), restriction ψ.param z) := by
  rw [unitaryLeviWeil, secondPart_ofComplex]
  rfl

theorem unitaryLeviWeil_j : unitaryLeviWeil b c φ ψ j =
    ((1, fun i => φ i (-1)), (ψ.param.hom j).left) := by
  rw [unitaryLeviWeil, secondPart_j]
  exact Prod.ext (Prod.ext (funext fun i => map_one (φ i)) rfl) rfl

private theorem unitary_action {N : ℕ} (w : RealWeil) (g : ComplexGL N) :
    action H jLift.index N w g = if component w = 1 then g else theta _ g := by
  have h : action H jLift.index N w =
      if w.parity = false then 1 else theta N := by
    simp [action, mem_H]
  simp only [h, realComponent_eq_one]
  split <;> rfl

theorem unitaryLeviWeil_mul (w v : RealWeil) :
    unitaryLeviWeil b c φ ψ (w * v) = unitaryLeviWeil b c φ ψ w *
      if component w = 1 then unitaryLeviWeil b c φ ψ v
      else unitaryExchange b c (unitaryLeviWeil b c φ ψ v) := by
  unfold unitaryLeviWeil
  rw [first_mul, second_mul, map_mul, SemidirectProduct.mul_left, ψ.param.proj, unitary_action]
  simp only [realComponent_eq_one]
  split <;> exact Prod.ext (Prod.ext (funext fun i => map_mul (φ i) _ _)
    (funext fun i => map_mul (φ i) _ _)) rfl

theorem continuous_unitaryLeviWeil (hφ : ∀ i, Continuous (φ i)) :
    Continuous (unitaryLeviWeil b c φ ψ) :=
  ((continuous_pi fun i => (hφ i).comp continuous_complexPart).prodMk
    (continuous_pi fun i => (hφ i).comp continuous_secondPart)).prodMk ψ.cont

theorem compact_unitaryLeviWeil (hb : ∀ i, BoundedOnWeil (φ i)) :
    IsCompact (closure (Set.range (unitaryLeviWeil b c φ ψ))) := by
  have h : IsCompact (Set.univ.pi fun i => closure (Set.range (φ i))) := isCompact_univ_pi hb
  have K := (h.prod h).prod ψ.bounded
  refine K.of_isClosed_subset isClosed_closure (closure_minimal ?_ K.isClosed)
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨fun i _ => subset_closure ⟨w.complexPart, rfl⟩,
    fun i _ => subset_closure ⟨secondPart w, rfl⟩⟩, subset_closure ⟨w, rfl⟩⟩

variable (hφ : ∀ i, Continuous (φ i))

/-- The standard matrix of the Levi cocycle with its pinned action. -/
def unitaryAssembly : Parameter (ClassicalTits.Unitary.level b c) .unitary component where
  toFun w := unitaryDualMatrix b c (unitaryLeviWeil b c φ ψ w)
  continuous := (continuous_unitaryDualMatrix b c).comp (continuous_unitaryLeviWeil b c φ ψ hφ)
  dual _ := fun h => (h rfl).elim
  levi _ := unitaryDualMatrix_blocks b c _
  cocycle w v := by
    rw [unitaryLeviWeil_mul, map_mul, Units.val_mul]
    split
    · rfl
    · rw [← theta_unitaryDualMatrix, theta_matrix]; rfl

theorem unitaryAssembly_bounded (hb : ∀ i, BoundedOnWeil (φ i)) :
    (unitaryAssembly b c φ ψ hφ).Bounded := by
  have h := (compact_unitaryLeviWeil b c φ ψ hb).image (continuous_unitaryDualMatrix b c)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  rintro _ ⟨w, rfl⟩
  exact ⟨_, subset_closure ⟨w, rfl⟩, rfl⟩

theorem unitaryAssembly_eq_iff (w : RealWeil) (p : UnitaryDualBlocks b c) :
    (unitaryAssembly b c φ ψ hφ).toFun w = unitaryDualMatrix b c p ↔
      unitaryLeviWeil b c φ ψ w = p := (unitaryDualMatrix_injective b c).eq_iff

theorem unitaryAssembly_block (z : ComplexWeil) (k : c.ends) (i l : Fin (c.width k)) :
    ((unitaryAssembly b c φ ψ hφ).toFun (ofComplex z)).val (blockPos b c k i) (blockPos b c k l) =
      (φ k z).val i l := unitaryDualMatrix_block b c (unitaryLeviWeil b c φ ψ (ofComplex z)) k i l

theorem unitaryAssembly_mid (w : RealWeil) (x y : Index b (n - c.last)) :
    ((unitaryAssembly b c φ ψ hφ).toFun w).val (SplitBC.middlePos b c x) (SplitBC.middlePos b c y) =
      (ψ.param.hom w).left.val x y := unitaryDualMatrix_mid b c (unitaryLeviWeil b c φ ψ w) x y

/-- A single change of basis in each complex GL parameter acts in both
coordinates. The middle factor is conjugated in its own L-group. -/
theorem unitaryAssembly_conjugate
    (φ' : ∀ i : c.ends, ComplexWeil →* ComplexGL (c.width i))
    (ψ' : UnitaryParameter (SplitBC.size b (n - c.last))) (hφ' : ∀ i, Continuous (φ' i))
    (a : c.Blocks ℂ) (g : ComplexGL (SplitBC.size b (n - c.last)))
    (ha : ∀ i z, φ' i z = a i * φ i z * (a i)⁻¹)
    (hg : ∀ w, (ψ'.param.hom w).left =
      g * (ψ.param.hom w).left * action H jLift.index _ w g⁻¹) :
    ∃ u : ComplexGL (SplitBC.size b n),
      Blocks (fun i => restrict (ClassicalTits.Unitary.level b c)
        (weight .linear (SplitBC.size b n) i)) false u.val ∧
      ∀ w, (unitaryAssembly b c φ' ψ' hφ').toFun w =
        u * (show ComplexGL (SplitBC.size b n) from (unitaryAssembly b c φ ψ hφ).toFun w) *
          action H jLift.index _ w u⁻¹ := by
  let p : UnitaryDualBlocks b c := ((a, a), g)
  refine ⟨_, unitaryDualMatrix_blocks b c p, fun w => ?_⟩
  change unitaryDualMatrix b c (unitaryLeviWeil b c φ' ψ' w) =
    unitaryDualMatrix b c p * unitaryDualMatrix b c (unitaryLeviWeil b c φ ψ w) *
      action H jLift.index _ w (unitaryDualMatrix b c p)⁻¹
  have h := hg w
  rw [unitary_action] at h
  rw [unitary_action, ← map_inv, ← map_mul]
  split at h <;> rename_i hw
  · rw [ite_eq_left hw, ← map_mul]
    exact congrArg _ (Prod.ext (Prod.ext (funext fun i => ha i _) (funext fun i => ha i _)) h)
  · rw [ite_eq_right hw, theta_unitaryDualMatrix, ← map_mul]
    exact congrArg _ (Prod.ext (Prod.ext (funext fun i => ha i _) (funext fun i => ha i _)) h)

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
