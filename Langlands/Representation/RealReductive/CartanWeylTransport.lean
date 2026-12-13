import Langlands.Representation.RealReductive.CartanModuleTransport
import Langlands.Algebra.HarishChandra.WeylWallRoundTrip
import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter

/-! # Transport of Weyl orbits and wall shifts -/

noncomputable section

open Langlands.Algebra.HarishChandra

set_option autoImplicit false

namespace Langlands.RealReductive.CartanModuleTransport

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {H K : LieSubalgebra ℂ L} (A : CartanModuleTransport d H K)

/-- Transport forms by pulling back through the inverse Cartan isomorphism. -/
def formEquiv : (H →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (K →ₗ[ℂ] ℂ) :=
  (A.e.ofSubalgebras H K A.map_eq).symm.toLinearEquiv.dualMap

theorem formEquiv_apply (α : H →ₗ[ℂ] ℂ) (x : H) :
    A.formEquiv α (A.e.ofSubalgebras H K A.map_eq x) = α x := by
  change α ((A.e.ofSubalgebras H K A.map_eq).symm _) = _
  rw [LieEquiv.symm_apply_apply]

private theorem conjugate_mem (w : rootReflectionGroup H) :
    (A.formEquiv.symm.trans w.val).trans A.formEquiv ∈ rootReflectionGroup K := by
  obtain ⟨w, hw⟩ := w
  change (A.formEquiv.symm.trans w).trans A.formEquiv ∈ rootReflectionGroup K
  unfold rootReflectionGroup at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, h, x, y, hx, hy, hb, ha, hr⟩ := hw
    apply Subgroup.subset_closure
    refine ⟨A.formEquiv α, A.e.ofSubalgebras H K A.map_eq h, A.e x, A.e y,
      ?_, ?_, by rw [← LieEquiv.map_lie, hb]; rfl, (A.formEquiv_apply α h).trans ha, ?_⟩
    · apply (A.e.mem_weightSpace_apply_iff A.map_eq _ x).mpr
      rwa [show ⇑(A.formEquiv α) ∘ A.e.ofSubalgebras H K A.map_eq = ⇑α from
        funext (A.formEquiv_apply α)]
    · apply (A.e.mem_weightSpace_apply_iff A.map_eq _ y).mpr
      rwa [show (-⇑(A.formEquiv α)) ∘ A.e.ofSubalgebras H K A.map_eq = -⇑α from
        funext fun z => congrArg Neg.neg (A.formEquiv_apply α z)]
    · intro Λ
      change A.formEquiv (w (A.formEquiv.symm Λ)) = _
      rw [hr, map_sub, map_smul, LinearEquiv.apply_symm_apply]
      rfl
  | one =>
    convert (rootReflectionGroup K).one_mem using 1
    exact LinearEquiv.ext A.formEquiv.apply_symm_apply
  | mul x y _ _ hx hy =>
    convert (rootReflectionGroup K).mul_mem hx hy using 1
    ext1 Λ
    change A.formEquiv (x (y _)) = A.formEquiv (x (A.formEquiv.symm (A.formEquiv (y _))))
    rw [LinearEquiv.symm_apply_apply]
  | inv x _ hx => exact (rootReflectionGroup K).inv_mem hx

/-- Conjugate the root reflection action to the second Cartan dual. -/
def weylEquiv : rootReflectionGroup H ≃ rootReflectionGroup K where
  toFun w := ⟨_, A.conjugate_mem w⟩
  invFun w := ⟨_, A.symm.conjugate_mem w⟩
  left_inv w := by
    apply Subtype.ext
    ext1 Λ
    change A.formEquiv.symm (A.formEquiv (w.val (A.formEquiv.symm (A.formEquiv Λ)))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    ext1 Λ
    change A.formEquiv (A.formEquiv.symm (w.val (A.formEquiv (A.formEquiv.symm Λ)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem weylEquiv_apply (w : rootReflectionGroup H) (Λ : H →ₗ[ℂ] ℂ) :
    (A.weylEquiv w).val (A.formEquiv Λ) = A.formEquiv (w.val Λ) := by
  change A.formEquiv (w.val (A.formEquiv.symm (A.formEquiv Λ))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem card_stabilizer (Λ : H →ₗ[ℂ] ℂ) :
    Nat.card {w : rootReflectionGroup H // w.val Λ = Λ} =
      Nat.card {w : rootReflectionGroup K // w.val (A.formEquiv Λ) = A.formEquiv Λ} := by
  apply Nat.card_congr
  refine A.weylEquiv.subtypeEquiv fun w => ?_
  rw [A.weylEquiv_apply, A.formEquiv.injective.eq_iff]

theorem injective_orbit {Λ : H →ₗ[ℂ] ℂ}
    (h : Function.Injective fun w : rootReflectionGroup H => w.val Λ) :
    Function.Injective fun w : rootReflectionGroup K => w.val (A.formEquiv Λ) := by
  intro x y he
  obtain ⟨u, rfl⟩ := A.weylEquiv.surjective x
  obtain ⟨v, rfl⟩ := A.weylEquiv.surjective y
  dsimp only at he
  rw [A.weylEquiv_apply, A.weylEquiv_apply] at he
  exact congrArg A.weylEquiv (h (A.formEquiv.injective he))

theorem uniqueWallShift {I : Type*} {Λ₀ Λ₁ : H →ₗ[ℂ] ℂ} {μ : I → H →ₗ[ℂ] ℂ}
    (h : IsUniqueWallShift (rootReflectionGroup H) Λ₀ Λ₁ μ) :
    IsUniqueWallShift (rootReflectionGroup K) (A.formEquiv Λ₀) (A.formEquiv Λ₁)
      (fun i => A.formEquiv (μ i)) := by
  intro w
  obtain ⟨v, rfl⟩ := A.weylEquiv.surjective w
  obtain ⟨i, hi, hu⟩ := h v
  refine ⟨i, by rw [A.weylEquiv_apply, A.weylEquiv_apply, ← map_add, hi], ?_⟩
  rintro j ⟨s, hs⟩
  obtain ⟨t, rfl⟩ := A.weylEquiv.surjective s
  rw [A.weylEquiv_apply, ← map_add, A.weylEquiv_apply] at hs
  exact hu j ⟨t, A.formEquiv.injective hs⟩

theorem weight {v : V} {μ : H →ₗ[ℂ] ℂ} (hv : ∀ x : H, d x v = μ x • v) (y : K) :
    d y (A.T v) = A.formEquiv μ y • A.T v := by
  obtain ⟨x, rfl⟩ := (A.e.ofSubalgebras H K A.map_eq).surjective y
  change d (A.e x) (A.T v) = A.formEquiv μ (A.e.ofSubalgebras H K A.map_eq x) • A.T v
  rw [A.intertwines, hv, map_smul, A.formEquiv_apply]

theorem parameterCharacter [FiniteDimensional ℂ L] (hH : IsSplitCartan H)
    (hK : IsSplitCartan K) (Λ : H →ₗ[ℂ] ℂ) :
    highestWeightParameterCharacter hK (A.formEquiv Λ) =
      highestWeightParameterCharacter hH Λ := by
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  obtain ⟨C⟩ := hK.nonempty_weightBasis
  obtain ⟨X, hX⟩ := B.exists_isRealRegular
  obtain ⟨Y, hY⟩ := C.exists_isRealRegular
  apply AlgHom.ext
  intro z
  rw [highestWeightParameterCharacter_eq_verma hK hY C,
    highestWeightParameterCharacter_eq_verma hH hX B]
  have he := B.shiftedVermaCentralCharacter_mapLieEquiv A.e A.map_eq C hH hK hX hY Λ z
  rw [A.fixes] at he
  exact he

end Langlands.RealReductive.CartanModuleTransport
