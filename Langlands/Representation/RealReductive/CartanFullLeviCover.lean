import Langlands.Representation.RealReductive.CartanFullLeviRoots

/-! # The ρ-cover of the attaching Cartan in the full Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))

local notation "L" => P.leviGroup
local notation "L₀" => P.zeroLevi
local notation "B" => P.leviCartan 𝔥
local notation "B₀" => P.zeroLeviCartan hLie 𝔥
local notation "S" => P.fullLeviPositiveSystem Φ
local notation "S₀" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "e" => P.leviCartanGroupEquiv h𝔥 hSplit hLie

private theorem leviRhoSquareCharacter_eq (b : (L).cartanSubgroup B) :
    (L).rhoSquareCharacter B S b = (L₀).rhoSquareCharacter B₀ S₀ (e b) := by
  simp only [rhoSquareCharacter_apply]
  exact P.leviCartanRootCharacter_prod_eq h𝔥 hSplit hLie id Φ b

/-- The identification of the Levi Cartan subgroups lifts with the same second
coordinate to their ρ-covers. -/
def leviCartanCoverEquiv : (L).rhoCover B S ≃ₜ* (L₀).rhoCover B₀ S₀ := by
  have h (x : (L).rhoCover B S) : (e x.val.1, x.val.2) ∈ (L₀).rhoCover B₀ S₀ :=
    x.property.trans (P.leviRhoSquareCharacter_eq h𝔥 hSplit hLie Φ x.val.1)
  have hi (x : (L₀).rhoCover B₀ S₀) : ((e).symm x.val.1, x.val.2) ∈ (L).rhoCover B S := by
    rw [mem_rhoCover, P.leviRhoSquareCharacter_eq h𝔥 hSplit hLie Φ, (e).apply_symm_apply]
    exact x.property
  refine
    { toFun := fun x => ⟨(e x.val.1, x.val.2), h x⟩
      invFun := fun x => ⟨((e).symm x.val.1, x.val.2), hi x⟩
      left_inv := fun _ => Subtype.ext (Prod.ext ((e).symm_apply_apply _) rfl)
      right_inv := fun _ => Subtype.ext (Prod.ext ((e).apply_symm_apply _) rfl)
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul (e) _ _) rfl)
      continuous_toFun := (((e).continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (((e).symm.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }

local notation "E" => P.leviCartanCoverEquiv h𝔥 hSplit hLie Φ

@[simp] theorem coe_leviCartanCoverEquiv (x : (L).rhoCover B S) :
    (E x).val = (e x.val.1, x.val.2) := rfl

@[simp] theorem coe_leviCartanCoverEquiv_symm (x : (L₀).rhoCover B₀ S₀) :
    ((E).symm x).val = ((e).symm x.val.1, x.val.2) := rfl

theorem leviWeylDenominator_eq (x : (L).rhoCover B S) :
    (L).weylDenominator B S x = (L₀).weylDenominator B₀ S₀ (E x) := by
  simp only [weylDenominator, coe_leviCartanCoverEquiv]
  exact congrArg ((x.val.2 : ℂ) * ·)
    (P.leviCartanRootCharacter_prod_eq h𝔥 hSplit hLie (fun z : ℂˣ => 1 - (z⁻¹ : ℂˣ).val) Φ x.val.1)

private theorem mem_rhoCoverRegularSet_iff_denominator_ne_zero
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (T : RealReductiveGroup 𝔸 H) {𝔞 : LieSubalgebra ℝ T.lieAlgebra}
    {Q : Finset (𝔞 →ₗ[ℝ] ℂ)} (x : T.rhoCover 𝔞 Q) :
    x ∈ T.rhoCoverRegularSet 𝔞 Q ↔ T.weylDenominator 𝔞 Q x ≠ 0 := by
  have hunit : (x.val.2 : ℂ) ≠ 0 := x.val.2.ne_zero
  simp only [rhoCoverRegularSet, Set.mem_ofPred, weylDenominator, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, sub_ne_zero]
  rw [and_iff_right hunit]
  apply forall_congr' fun α => imp_congr_right fun _ => ?_
  rw [ne_comm, ← Units.val_one]
  simp only [ne_eq, Units.val_inj, eq_comm (a := (1 : ℂˣ)), inv_eq_one]

theorem leviCartanCoverEquiv_mem_regular_iff (x : (L).rhoCover B S) :
    E x ∈ (L₀).rhoCoverRegularSet B₀ S₀ ↔ x ∈ (L).rhoCoverRegularSet B S := by
  rw [mem_rhoCoverRegularSet_iff_denominator_ne_zero, mem_rhoCoverRegularSet_iff_denominator_ne_zero,
    P.leviWeylDenominator_eq h𝔥 hSplit hLie Φ x]

theorem isGenuineRhoCoverCharacter_comp_leviCartanCoverEquiv
    (ψ : (L₀).rhoCover B₀ S₀ →* ℂˣ) (hψ : (L₀).IsGenuineRhoCoverCharacter B₀ S₀ ψ) :
    (L).IsGenuineRhoCoverCharacter B S (ψ.comp (E).toMulEquiv.toMonoidHom) :=
  ⟨hψ.1.comp (E).continuous, fun x y hxy hflip => hψ.2 (E x) (E y)
    (congrArg (e) hxy) hflip⟩

theorem isGenuineRhoCoverCharacter_comp_leviCartanCoverEquiv_symm
    (ψ : (L).rhoCover B S →* ℂˣ) (hψ : (L).IsGenuineRhoCoverCharacter B S ψ) :
    (L₀).IsGenuineRhoCoverCharacter B₀ S₀ (ψ.comp (E).symm.toMulEquiv.toMonoidHom) :=
  ⟨hψ.1.comp (E).symm.continuous, fun x y hxy hflip => hψ.2 ((E).symm x) ((E).symm y)
    (congrArg (e).symm hxy) hflip⟩

end Langlands.RealReductive.ParabolicPair
