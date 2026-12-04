import Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCoefficient

/-! # Smooth induction and the tensor action on the norm-one group -/

noncomputable section

open scoped ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {Δ : Subgroup (HarrisUnitaryGroup n I d)} {ρ : Representation ℂ (HarrisUnitaryGroup n I d) W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

local notation "V" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ
local notation "R" => harrisUnitarySmoothRightAction n I d Δ
local notation "dR" => harrisUnitarySmoothLieAction Δ

variable (Δ ρ) in
/-- `W`-valued functions on the group that transform on the left by `ρ` restricted to `Δ` and
are smooth in the exponential charts: for every linear functional `ℓ` and every point `x`, the
function `Y ↦ ℓ(u(exp(Y) x))` is smooth at `0`. -/
def harrisUnitarySmoothInduced : Submodule ℂ (G → W) where
  carrier := {u | (∀ δ : Δ, ∀ g : G, u (δ.val * g) = ρ δ.val (u g)) ∧
    ∀ x : G, ∀ ℓ : W →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun Y : S => ℓ (u (E Y * x))) 0}
  zero_mem' := ⟨by simp, by simp only [Pi.zero_apply, map_zero]; exact fun _ _ => contDiffAt_const⟩
  add_mem' {u u'} hu hu' := by
    refine ⟨fun δ g => ?_, fun x ℓ => ?_⟩
    · simp only [Pi.add_apply, hu.1 δ g, hu'.1 δ g, map_add]
    · simp only [Pi.add_apply, map_add]
      exact (hu.2 x ℓ).add (hu'.2 x ℓ)
  smul_mem' c u hu := by
    refine ⟨fun δ g => ?_, fun x ℓ => ?_⟩
    · simp only [Pi.smul_apply, hu.1 δ g, map_smul]
    · simp only [Pi.smul_apply, map_smul]
      exact (hu.2 x ℓ).const_smul c

local notation "U" => harrisUnitarySmoothInduced Δ ρ

omit [Fintype I] in
private theorem leftQuotientMap_mul_of_mem (δ : Δ) (g : G) : q (δ.val * g) = q g := by
  apply Quotient.sound
  exact QuotientGroup.rightRel_apply.mpr (by simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel,
    one_mul] using
    (Δ.inv_mem δ.property : δ.val⁻¹ ∈ Δ))

variable [Module.Finite ℂ W]

private def pureToInduced (hξ : IsHarrisUnitaryDifferential ρ ξ) (f : V) (w : W) : U :=
  ⟨fun g => f.val (q g) • ρ g w, by
    refine ⟨fun δ g => ?_, fun x ℓ => ?_⟩
    · change f.val (q (δ.val * g)) • ρ (δ.val * g) w = ρ δ.val (f.val (q g) • ρ g w)
      rw [leftQuotientMap_mul_of_mem, map_mul, LinearMap.map_smul, Module.End.mul_apply]
    · simp only [map_smul, smul_eq_mul]
      exact (f.property x).mul (contDiff_harrisUnitaryCoefficient (ℓ := ℓ) hξ w x).contDiffAt⟩

/-- Send a pure tensor `f ⊗ w` to the equivariant coefficient function
`g ↦ f([g]) • ρ(g)w`. -/
def harrisUnitaryTensorToInduced (hξ : IsHarrisUnitaryDifferential ρ ξ) : V ⊗[ℂ] W →ₗ[ℂ] U :=
  TensorProduct.lift
    { toFun f :=
        { toFun w := pureToInduced hξ f w
          map_add' w w' := Subtype.ext (funext fun g => by
            change f.val (q g) • ρ g (w + w') = f.val (q g) • ρ g w + f.val (q g) • ρ g w'
            rw [map_add, smul_add])
          map_smul' c w := Subtype.ext (funext fun g => by
            change f.val (q g) • ρ g (c • w) = c • (f.val (q g) • ρ g w)
            rw [map_smul, smul_comm]) }
      map_add' f f' := by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        funext g
        exact add_smul (f.val (q g)) (f'.val (q g)) (ρ g w)
      map_smul' c f := by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        funext g
        exact mul_smul c (f.val (q g)) (ρ g w) }

@[simp]
theorem harrisUnitaryTensorToInduced_tmul (hξ : IsHarrisUnitaryDifferential ρ ξ)
    (f : V) (w : W) (g : G) :
    (harrisUnitaryTensorToInduced hξ (f ⊗ₜ w)).val g = f.val (q g) • ρ g w := by
  rw [harrisUnitaryTensorToInduced, TensorProduct.lift.tmul]
  rfl

omit [Module.Finite ℂ W] in
private theorem untwist_left_invariant (u : U) (δ : Δ) (g : G) :
    ρ (δ.val * g)⁻¹ (u.val (δ.val * g)) = ρ g⁻¹ (u.val g) := by
  rw [u.property.1, mul_inv_rev, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρ δ.val⁻¹),
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

private theorem untwist_contDiffAt (hξ : IsHarrisUnitaryDifferential ρ ξ) (u : U)
    (x : G) (ℓ : W →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun Y : S => ℓ (ρ (E Y * x)⁻¹ (u.val (E Y * x)))) 0 := by
  let b := Module.finBasis ℂ W
  have he (Y : S) : ℓ (ρ (E Y * x)⁻¹ (u.val (E Y * x))) =
      ∑ i, b.repr (u.val (E Y * x)) i * ℓ (ρ (E Y * x)⁻¹ (b i)) := by
    conv_lhs => rw [← b.sum_repr (u.val (E Y * x))]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [he]
  exact ContDiffAt.sum fun i _ => (u.property.2 x (b.coord i)).mul
    (contDiff_harrisUnitaryCoefficient_inv (ℓ := ℓ) hξ (b i) x).contDiffAt

private def untwistCoordinate (hξ : IsHarrisUnitaryDifferential ρ ξ) (ℓ : W →ₗ[ℂ] ℂ) :
    U →ₗ[ℂ] V where
  toFun u := ⟨descend Δ (fun g => ℓ (ρ g⁻¹ (u.val g)))
      (fun δ g => congrArg ℓ (untwist_left_invariant u δ g)), by
    intro x
    exact untwist_contDiffAt hξ u x ℓ⟩
  map_add' u u' := by
    apply Subtype.ext
    funext z
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    change ℓ (ρ g⁻¹ (u.val g + u'.val g)) = ℓ (ρ g⁻¹ (u.val g)) + ℓ (ρ g⁻¹ (u'.val g))
    simp only [map_add]
  map_smul' c u := by
    apply Subtype.ext
    funext z
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    change ℓ (ρ g⁻¹ (c • u.val g)) = c • ℓ (ρ g⁻¹ (u.val g))
    simp only [map_smul]

@[simp]
private theorem untwistCoordinate_apply (hξ : IsHarrisUnitaryDifferential ρ ξ)
    (ℓ : W →ₗ[ℂ] ℂ) (u : U) (g : G) :
    (untwistCoordinate hξ ℓ u).val (q g) = ℓ (ρ g⁻¹ (u.val g)) := rfl

private def inducedToTensor (hξ : IsHarrisUnitaryDifferential ρ ξ) : U →ₗ[ℂ] V ⊗[ℂ] W :=
  let b := Module.finBasis ℂ W
  ∑ i, ((TensorProduct.mk ℂ V W).flip (b i)).comp (untwistCoordinate hξ (b.coord i))

private theorem inducedToTensor_apply (hξ : IsHarrisUnitaryDifferential ρ ξ) (u : U) :
    inducedToTensor hξ u = ∑ i, untwistCoordinate hξ ((Module.finBasis ℂ W).coord i) u ⊗ₜ
      Module.finBasis ℂ W i := by
  simp only [inducedToTensor, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

private theorem untwistCoordinate_pure (hξ : IsHarrisUnitaryDifferential ρ ξ)
    (ℓ : W →ₗ[ℂ] ℂ) (f : V) (w : W) :
    untwistCoordinate hξ ℓ (harrisUnitaryTensorToInduced hξ (f ⊗ₜ w)) = ℓ w • f := by
  apply Subtype.ext
  funext z
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  change (untwistCoordinate hξ ℓ (harrisUnitaryTensorToInduced hξ (f ⊗ₜ w))).val (q g) =
    ℓ w • f.val (q g)
  rw [untwistCoordinate_apply, harrisUnitaryTensorToInduced_tmul, map_smul,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The diagonal tensor realization of smooth induction. Its inverse takes the
coordinates of the descended function `[g] ↦ ρ(g⁻¹)u(g)`. -/
def harrisUnitarySmoothInductionEquiv (hξ : IsHarrisUnitaryDifferential ρ ξ) :
    V ⊗[ℂ] W ≃ₗ[ℂ] U := by
  refine LinearEquiv.ofLinearMap (harrisUnitaryTensorToInduced hξ) (inducedToTensor hξ) ?_ ?_
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext g
    rw [LinearMap.comp_apply, LinearMap.id_apply, inducedToTensor_apply]
    simp only [map_sum, Submodule.coe_sum, Finset.sum_apply, harrisUnitaryTensorToInduced_tmul,
      untwistCoordinate_apply, Module.Basis.coord_apply]
    simp_rw [← map_smul]
    rw [← map_sum, Module.Basis.sum_repr, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]
  · apply TensorProduct.ext'
    intro f w
    rw [LinearMap.comp_apply, LinearMap.id_apply, inducedToTensor_apply]
    simp only [untwistCoordinate_pure, Module.Basis.coord_apply, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, Module.Basis.sum_repr]

/-- Under the diagonal tensor realization, the original action is right translation of
the equivariant coefficient function. -/
theorem harrisUnitaryTensorToInduced_rightTranslate (hξ : IsHarrisUnitaryDifferential ρ ξ)
    (h g : G) (u : V ⊗[ℂ] W) :
    (harrisUnitaryTensorToInduced hξ (((R).tprod ρ) h u)).val g =
      (harrisUnitaryTensorToInduced hξ u).val (g * h) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, Submodule.coe_add, Pi.add_apply, hu, hu']
  | tmul f w =>
    simp only [Representation.tprod_apply, TensorProduct.map_tmul,
      harrisUnitaryTensorToInduced_tmul,
      harrisUnitarySmoothRightAction_apply, leftQuotientMap_apply, rightTranslate_mk,
      map_mul, Module.End.mul_apply]

/-- The diagonal tensor Lie action differentiates the right translates of the actual
induced coefficient function, for every tangent curve and every coefficient functional. -/
theorem hasDerivAt_harrisUnitaryTensorToInduced (hξ : IsHarrisUnitaryDifferential ρ ξ)
    {γ : ℝ → G} {X : HarrisUnitaryLieAlgebra n I} (hγ : IsHarrisUnitaryTangent γ X)
    (u : V ⊗[ℂ] W) (g : G) (ℓ : W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ ((harrisUnitaryTensorToInduced hξ u).val (g * γ t)))
      (ℓ ((harrisUnitaryTensorToInduced hξ (lieTensorRepresentation dR ξ X u)).val g)) 0 := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    have h := hu.add hu'
    simp only [map_add, Submodule.coe_add, Pi.add_apply]
    exact h
  | tmul f w =>
    have hf := isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction
      (Δ := Δ) γ X hγ f (q g)
    have h := hξ γ X hγ w (ℓ.comp (ρ g))
    have hp := hf.mul h
    simpa only [harrisUnitaryTensorToInduced_tmul, lieTensorRepresentation_tmul,
      leftQuotientMap_apply,
      rightTranslate_mk, map_add, Submodule.coe_add, Pi.add_apply,
      map_smul, smul_eq_mul, LinearMap.comp_apply, hγ.1, map_one, Module.End.one_apply,
      map_mul, Module.End.mul_apply, mul_one, Pi.mul_def] using hp

end Langlands.Shimura
