import Langlands.Algebra.LieCasimir
import Langlands.Shimura.Unitary.ClozelMultiplierNormSmooth
import Langlands.Shimura.Unitary.SimilitudeAutomorphicForms

/-! # The multiplier norm twist on automorphic forms -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Global AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "U" => D.EnvelopingAlgebra
local notation "j" => (UniversalEnvelopingAlgebra.ι ℂ : D.complexLieAlgebra →ₗ⁅ℂ⁆ U)
local notation "G" => D.rationalGroupScheme
local notation "χ" => D.clozelMultiplierNormOnPoints
local notation "T" => D.clozelMultiplierTwistSmooth
local notation "λₑ" => D.clozelMultiplierLieCharacter C

set_option maxHeartbeats 850000 in
private def shiftEnvelopingLie (e : ℕ) (s : ℂ) : D.complexLieAlgebra →ₗ⁅ℂ⁆ U where
  toLinearMap := (j).toLinearMap + (Algebra.linearMap ℂ U).comp (s • λₑ e)
  map_lie' {X Y} := by
    change (j) ⁅X, Y⁆ + algebraMap ℂ U (s * λₑ e ⁅X, Y⁆) =
      ⁅(j) X + algebraMap ℂ U (s * λₑ e X), (j) Y + algebraMap ℂ U (s * λₑ e Y)⁆
    rw [D.clozelMultiplierLieCharacter_lie C, mul_zero, _root_.map_zero, add_zero, (j).map_lie]
    have hleft (c : ℂ) (u : U) : ⁅algebraMap ℂ U c, u⁆ = 0 := by
      change algebraMap ℂ U c * u - u * algebraMap ℂ U c = 0
      rw [Algebra.commutes, sub_self]
    have hright (c : ℂ) (u : U) : ⁅u, algebraMap ℂ U c⁆ = 0 := by
      change u * algebraMap ℂ U c - algebraMap ℂ U c * u = 0
      rw [Algebra.commutes, sub_self]
    simp only [add_lie, lie_add, hleft, hright, add_zero]

private def shiftEnvelopingHom (e : ℕ) (s : ℂ) : U →ₐ[ℂ] U :=
  UniversalEnvelopingAlgebra.lift ℂ (D.shiftEnvelopingLie C e s)

private theorem shiftEnvelopingHom_ι (e : ℕ) (s : ℂ) (X : D.complexLieAlgebra) :
    D.shiftEnvelopingHom C e s ((j) X) =
      (j) X + algebraMap ℂ U (s * λₑ e X) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (D.shiftEnvelopingLie C e s) X

set_option maxHeartbeats 850000 in
private theorem shiftEnvelopingHom_comp_neg (e : ℕ) (s : ℂ) :
    (D.shiftEnvelopingHom C e s).comp (D.shiftEnvelopingHom C e (-s)) = AlgHom.id ℂ U := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext X
  change D.shiftEnvelopingHom C e s (D.shiftEnvelopingHom C e (-s) ((j) X)) = (j) X
  rw [D.shiftEnvelopingHom_ι, map_add, D.shiftEnvelopingHom_ι, AlgHom.commutes,
    add_assoc, ← map_add, neg_mul, add_neg_cancel, map_zero, add_zero]

/-- Shift the Lie generators of the enveloping algebra by the multiplier
differential. The inverse shifts by its negative. -/
def clozelMultiplierEnvelopingShift (e : ℕ) : U ≃ₐ[ℂ] U :=
  AlgEquiv.ofAlgHom (D.shiftEnvelopingHom C e 1) (D.shiftEnvelopingHom C e (-1))
    (D.shiftEnvelopingHom_comp_neg C e 1)
    (by simpa only [neg_neg] using D.shiftEnvelopingHom_comp_neg C e (-1))

theorem clozelMultiplierEnvelopingShift_ι (e : ℕ) (X : D.complexLieAlgebra) :
    D.clozelMultiplierEnvelopingShift C e ((j) X) = (j) X + algebraMap ℂ U (λₑ e X) := by
  change D.shiftEnvelopingHom C e 1 ((j) X) = _
  rw [D.shiftEnvelopingHom_ι, one_mul]

set_option maxHeartbeats 1200000 in
/-- The Lie product rule extends to the whole enveloping algebra. -/
theorem envelopingAction_clozelMultiplierTwistSmooth (e : ℕ) (u : U) (f : D.smoothFunctions) :
    D.envelopingAction C u (T e f) =
      T e (D.envelopingAction C (D.clozelMultiplierEnvelopingShift C e u) f) := by
  let a := D.clozelMultiplierEnvelopingShift C e
  let ρ := D.envelopingAction C
  let S : Subalgebra ℂ U :=
    { carrier := {u | ∀ w : D.smoothFunctions, ρ u (T e w) = T e (ρ (a u) w)}
      mul_mem' := by
        intro x y hx hy w
        change ρ (x * y) (T e w) = T e (ρ (a (x * y)) w)
        simp only [_root_.map_mul, Module.End.mul_apply]
        rw [hy, hx]
      add_mem' := by
        intro x y hx hy w
        change ρ (x + y) (T e w) = T e (ρ (a (x + y)) w)
        simp only [map_add, LinearMap.add_apply]
        rw [hx, hy]
      algebraMap_mem' := by
        intro c w
        change ρ (algebraMap ℂ U c) (T e w) = T e (ρ (a (algebraMap ℂ U c)) w)
        rw [a.commutes, ρ.commutes]
        change c • T e w = T e (c • w)
        exact ((T e).map_smul c w).symm }
  have hS : Algebra.adjoin ℂ (Set.range (j)) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨X, rfl⟩ f
    rw [D.clozelMultiplierEnvelopingShift_ι C, map_add, ρ.commutes, D.envelopingAction_ι,
      LinearMap.add_apply]
    exact D.smoothLie_clozelMultiplierTwistSmooth C e X f
  rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range] at hS
  have hu : u ∈ (⊤ : Subalgebra ℂ U) := by trivial
  exact hS hu f

set_option maxHeartbeats 900000 in
private theorem isCenterFinite_clozelMultiplierTwistSmooth (e : ℕ) {f : D.smoothFunctions}
    (hf : D.IsCenterFinite C f) : D.IsCenterFinite C (T e f) := by
  let a := D.clozelMultiplierEnvelopingShift C e
  let ρ := (D.centerAction C).toMonoidHom
  let W := (orbitSpan ρ f).map (T e)
  have : Module.Finite ℂ (orbitSpan ρ f) := hf
  change Module.Finite ℂ (orbitSpan ρ (T e f))
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  let z' : D.EnvelopingCenter := ⟨a z.val, Subalgebra.mem_center_iff.mpr (by
    intro u
    obtain ⟨v, rfl⟩ := a.surjective u
    rw [← _root_.map_mul, ← _root_.map_mul, Subalgebra.mem_center_iff.mp z.property v])⟩
  change D.envelopingAction C z.val (T e f) ∈ W
  rw [D.envelopingAction_clozelMultiplierTwistSmooth C]
  exact Submodule.mem_map_of_mem (action_mem_orbitSpan ρ z' f)

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
/-- Right translation of a twisted smooth function contributes the value of
the norm twist at the translating element. -/
theorem smoothTranslation_clozelMultiplierTwistSmooth (e : ℕ) (p : D.AdelicPoints)
    (f : D.smoothFunctions) :
    D.smoothTranslation p (T e f) = T e ((χ e p : ℂ) • D.smoothTranslation p f) := by
  apply Subtype.ext
  funext q
  change (χ e (q * p) : ℂ) * f.val (q * p) = (χ e q : ℂ) * ((χ e p : ℂ) * f.val (q * p))
  rw [_root_.map_mul, Units.val_mul, mul_assoc]

set_option maxHeartbeats 1600000 in
private theorem clozelMultiplierTwistSmooth_mem_automorphic (e : ℕ)
    {f : D.smoothFunctions} (hf : f ∈ D.smoothAutomorphicForms C) :
    T e f ∈ D.smoothAutomorphicForms C := by
  obtain ⟨hQ, ⟨K, hK⟩, hKfin, hZ⟩ := (D.mem_smoothAutomorphicForms_iff C f).mp hf
  refine (D.mem_smoothAutomorphicForms_iff C (T e f)).mpr ⟨?_, ?_, ?_,
    D.isCenterFinite_clozelMultiplierTwistSmooth C e hZ⟩
  · intro g₀ p
    have hγ : χ e (D.rationalDiagonal g₀) = 1 := by
      let a := D.rationalPointsEquiv.symm g₀
      have ha := D.adelicPointsContinuousEquiv_rational a
      rw [D.rationalPointsEquiv.apply_symm_apply g₀] at ha
      rw [← ha]
      change D.clozelMultiplierNormTwist e
        (D.adelicPointsContinuousEquiv.symm (D.adelicPointsContinuousEquiv (rational ℚ G a))) = 1
      rw [ContinuousMulEquiv.symm_apply_apply, D.clozelMultiplierNormTwist_rational]
    change (χ e (D.rationalDiagonal g₀ * p) : ℂ) * f.val (D.rationalDiagonal g₀ * p) =
      (χ e p : ℂ) * f.val p
    rw [_root_.map_mul, hγ, one_mul, hQ g₀ p]
  · obtain ⟨L, hL⟩ := D.clozelMultiplierNormOnPoints_exists_open_finite e
    have := D.finite_rat
    refine ⟨⟨K.openSubgroup ⊓ L, K.isCompact.inter_right L.isClosed⟩, fun h hh p => ?_⟩
    have hp : (p.1, p.2 * h) = p * (1, h) := by rw [Prod.mul_def, mul_one]
    have hf' : f.val (p.1, p.2 * h) = f.val p := hK h hh.1 p
    change (χ e (p.1, p.2 * h) : ℂ) * f.val (p.1, p.2 * h) = (χ e p : ℂ) * f.val p
    rw [hf', hp, _root_.map_mul, hL h hh.2, mul_one]
  · let ρ := D.archimedeanTranslation C
    let W := (orbitSpan ρ f).map (T e)
    have : Module.Finite ℂ (orbitSpan ρ f) := hKfin
    change Module.Finite ℂ (orbitSpan ρ (T e f))
    apply Submodule.finiteDimensional_of_le (S₂ := W)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change D.smoothTranslation (k.val, 1) (T e f) ∈ W
    rw [D.smoothTranslation_clozelMultiplierTwistSmooth]
    exact Submodule.mem_map_of_mem
      ((orbitSpan ρ f).smul_mem _ (action_mem_orbitSpan ρ k f))

set_option maxHeartbeats 850000 in
/-- The multiplier norm twist preserves automorphic forms. -/
def clozelMultiplierTwistAutomorphicForms (e : ℕ) : D.automorphicForms C →ₗ[ℂ] D.automorphicForms C :=
  (D.smoothFunctions.subtype ∘ₗ T e ∘ₗ D.automorphicToSmooth C).codRestrict
    (D.automorphicForms C) fun f =>
      (D.mem_automorphicForms_iff_smooth C _).mpr ⟨(T e (D.automorphicToSmooth C f)).property,
        D.clozelMultiplierTwistSmooth_mem_automorphic C e (D.automorphicToSmooth_mem C f)⟩

set_option maxHeartbeats 850000 in
theorem clozelMultiplierTwistAutomorphicForms_injective (e : ℕ) :
    Function.Injective (D.clozelMultiplierTwistAutomorphicForms C e) := by
  intro f g h
  apply Subtype.ext
  funext p
  have h' := congrArg (fun F : D.automorphicForms C => F.val p) h
  change (χ e p : ℂ) * f.val p = (χ e p : ℂ) * g.val p at h'
  exact mul_left_cancel₀ (χ e p).ne_zero h'

end Langlands.Shimura.CentralSimpleUnitaryData
