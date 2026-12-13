import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv
import Langlands.Representation.RealReductive.CompactCartanRootPlane
import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

noncomputable section
set_option autoImplicit false

open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
open private imaginaryRootPlane_bracket from
  Langlands.Representation.RealReductive.CompactCartanRootPlane
open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

/-- The complexified differential of a covering with specified Cartan equivalence. -/
def complexLieEquiv (hp : IsCompactCartanCover R S 𝔱 𝔰 p e) :
    S.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  Langlands.Algebra.LieEnvelopingEquiv.complex (hp.1.lieEquiv R S)

/-- Precomposition of Cartan forms with the Cartan equivalence. -/
def formEquiv (e : 𝔰 ≃ₗ[ℝ] 𝔱) : (𝔱 →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (𝔰 →ₗ[ℝ] ℂ) :=
  LinearEquiv.congrLeft ℂ ℂ e.symm

local notation "J" => hp.complexLieEquiv
local notation "F" => formEquiv e

@[simp] theorem formEquiv_apply (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔰) : F α X = α (e X) := rfl

theorem rho_image (e : 𝔰 ≃ₗ[ℝ] 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ.Finite) :
    rho (formEquiv e '' Δ) = formEquiv e (rho Δ) := by
  rw [rho, rho, map_smul, finsum_mem_image (formEquiv e).injective.injOn]
  exact congrArg ((2⁻¹ : ℂ) • ·) ((formEquiv e).toAddEquiv.map_finsum_mem (fun α => α) hΔ).symm

include hp

@[simp] theorem complexLieEquiv_tmul (z : ℂ) (X : S.lieAlgebra) :
    J (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] hp.1.lieEquiv R S X := rfl

theorem complexLieEquiv_adjoint (g : H) (Y : S.complexLieAlgebra) :
    J (S.complexAdjoint g Y) = R.complexAdjoint (p g) (J Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
    simp only [complexAdjoint_tmul, complexLieEquiv_tmul]
    exact congrArg (fun Z => c ⊗ₜ[ℝ] Z) (hp.1.lieEquiv_adjoint R S g X)
  | add X Y hX hY => simp only [map_add, hX, hY]

theorem map_rootSpace (α : 𝔱 →ₗ[ℝ] ℂ) :
    (S.rootSpace 𝔰 (F α)).map (J).toLinearEquiv.toLinearMap = R.rootSpace 𝔱 α := by
  ext Z
  obtain ⟨Y, rfl⟩ := (J).surjective Z
  rw [Submodule.mem_map, R.mem_rootSpace]
  constructor
  · rintro ⟨U, hU, hUY⟩ X
    obtain rfl : U = Y := (J).injective hUY
    have hY := (S.mem_rootSpace _).mp hU
    obtain ⟨U, rfl⟩ := e.surjective X
    simpa only [LieEquiv.map_lie, complexLieEquiv_tmul, hp.lieEquiv_apply, map_smul,
      formEquiv_apply] using! congrArg (J) (hY U)
  · intro hY
    refine ⟨Y, (S.mem_rootSpace _).mpr ?_, rfl⟩
    intro X
    apply (J).injective
    change J ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : S.lieAlgebra), Y⁆ = J (F α X • Y)
    rw [LieEquiv.map_lie, complexLieEquiv_tmul, hp.lieEquiv_apply, map_smul]
    exact hY (e X)

theorem map_kAlgebra : S.kAlgebra.toSubmodule.map (J).toLinearEquiv.toLinearMap =
    R.kAlgebra.toSubmodule := by
  rw [R.kAlgebra_toSubmodule_eq_span, S.kAlgebra_toSubmodule_eq_span,
    Submodule.map_span, Set.image_image]
  congr 1
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨hp.1.lieEquiv R S X, (hp.lieEquiv_mem_realKAlgebra_iff X).mpr hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨U, rfl⟩ := (hp.1.lieEquiv R S).surjective X
    exact ⟨U, (hp.lieEquiv_mem_realKAlgebra_iff U).mp hX, rfl⟩

theorem isRoot_iff (α : 𝔱 →ₗ[ℝ] ℂ) : S.IsRoot 𝔰 (F α) ↔ R.IsRoot 𝔱 α := by
  unfold IsRoot
  rw [← (F).map_zero, ← hp.map_rootSpace α, ← Submodule.map_bot (J).toLinearEquiv.toLinearMap]
  exact and_congr (not_congr (F).injective.eq_iff)
    (not_congr (Submodule.map_injective_of_injective (J).toLinearEquiv.injective).eq_iff.symm)

theorem isCompactRoot_iff (α : 𝔱 →ₗ[ℝ] ℂ) :
    S.IsCompactRoot 𝔰 (F α) ↔ R.IsCompactRoot 𝔱 α := by
  unfold IsCompactRoot
  rw [hp.isRoot_iff, ← hp.map_rootSpace α, ← hp.map_kAlgebra,
    Submodule.map_le_map_iff_of_injective (J).toLinearEquiv.injective]

omit hp in
private theorem exists_rotation (ht : R.IsCompactCartan 𝔱) {α : 𝔱 →ₗ[ℝ] ℂ}
    (ha : R.IsRoot 𝔱 α) :
    ∃ X Y : R.lieAlgebra, R.lieAlgebraTraceForm X X ≠ 0 ∧
      ∀ Z : 𝔱, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
        ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X := by
  by_cases hk : R.IsCompactRoot 𝔱 α
  · obtain ⟨X, Y, ⟨hx, _, hx0, h, _⟩, _⟩ := R.exists_isCompactCartanRootPlane ht.1
      ⟨ha, (compactCartanRootNegation R 𝔱 ht α ha).1⟩ hk
    refine ⟨X, Y, ?_, h⟩
    apply ne_of_lt
    rw [← neg_pos, R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact R.neg_traceForm_self_pos hx hx0
  · obtain ⟨X, Y, hx, _, hx0, h, _⟩ := R.exists_isNoncompactCartanRootPlane ht ha hk
    refine ⟨X, Y, ?_, h⟩
    have hpos := R.dagger_isPositive (X : A) (fun he => hx0 (Subtype.ext he))
    rw [R.mem_pSpace.mp hx] at hpos
    simpa only [R.lieAlgebraTraceForm_apply, regularTrace_apply] using hpos.ne'

/-- The trace dual vectors in distinct linear realizations agree up to positive scale. -/
theorem corootVector_pos_smul (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {α : 𝔱 →ₗ[ℝ] ℂ} (ha : R.IsRoot 𝔱 α) :
    ∃ c : ℝ, 0 < c ∧ e (S.corootVector 𝔰 (F α)) = c • R.corootVector 𝔱 α := by
  have ha' := (hp.isRoot_iff α).mpr ha
  obtain ⟨X, Y, hx, h⟩ := exists_rotation hs ha'
  let d := hp.1.lieEquiv R S
  have hd (Z : 𝔱) : ⁅(Z : R.lieAlgebra), d X⁆ = -(α Z).im • d Y ∧
      ⁅(Z : R.lieAlgebra), d Y⁆ = (α Z).im • d X := by
    obtain ⟨U, rfl⟩ := e.surjective Z
    have hu : d (U : S.lieAlgebra) = (e U : R.lieAlgebra) := hp.lieEquiv_apply U
    constructor
    · simpa only [LieEquiv.map_lie, map_smul, hu, formEquiv_apply] using congrArg d (h U).1
    · simpa only [LieEquiv.map_lie, map_smul, hu, formEquiv_apply] using congrArg d (h U).2
  let c := (S.lieAlgebraTraceForm X X)⁻¹ * R.lieAlgebraTraceForm (d X) (d X)
  have he : e (S.corootVector 𝔰 (F α)) = c • R.corootVector 𝔱 α := by
    have hb := congrArg d (imaginaryRootPlane_bracket S hs.1 (F α) h)
    rw [LieEquiv.map_lie, map_smul, imaginaryRootPlane_bracket R ht.1 α hd] at hb
    apply Subtype.ext
    change (e (S.corootVector 𝔰 (F α)) : R.lieAlgebra) = c • (R.corootVector 𝔱 α : R.lieAlgebra)
    rw [← hp.lieEquiv_apply]
    dsimp only [c]
    rw [← smul_smul, hb, inv_smul_smul₀ hx]
  refine ⟨c, ?_, he⟩
  have hpos := rootPairing_self_pos S hs ha'
  rw [rootPairing, formEquiv_apply, he, map_smul, Complex.smul_im] at hpos
  exact pos_of_mul_pos_left hpos (rootPairing_self_pos R ht ha).le

theorem rootPairing_pos_factor (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {α : 𝔱 →ₗ[ℝ] ℂ} (ha : R.IsRoot 𝔱 α) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν, S.rootPairing 𝔰 (F ν) (F α) = c * R.rootPairing 𝔱 ν α := by
  obtain ⟨c, hc, he⟩ := hp.corootVector_pos_smul ht hs ha
  refine ⟨c, hc, fun ν => ?_⟩
  rw [rootPairing, formEquiv_apply, he, map_smul, Complex.smul_im]
  rfl

theorem positiveRootsOfForm_eq (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (ν : 𝔱 →ₗ[ℝ] ℂ) :
    S.positiveRootsOfForm 𝔰 (F ν) = F '' R.positiveRootsOfForm 𝔱 ν := by
  ext β
  obtain ⟨α, rfl⟩ := (F).surjective β
  simp [positiveRootsOfForm, Set.mem_image, (F).injective.eq_iff, hp.isRoot_iff]
  intro ha
  obtain ⟨c, hc, he⟩ := hp.rootPairing_pos_factor ht hs ha
  rw [he, mul_pos_iff_of_pos_left hc]

theorem compactPositiveRoots_eq (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) :
    S.compactPositiveRoots (F '' Δ) = F '' R.compactPositiveRoots Δ := by
  ext β
  obtain ⟨α, rfl⟩ := (F).surjective β
  simp [compactPositiveRoots, Set.mem_image, (F).injective.eq_iff,
    hp.isCompactRoot_iff]

theorem isDominant_compactPositiveRoots_iff (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    S.IsDominant 𝔰 (S.compactPositiveRoots (F '' Δ)) (F ν) ↔
    R.IsDominant 𝔱 (R.compactPositiveRoots Δ) ν := by
  rw [hp.compactPositiveRoots_eq, IsDominant, Set.forall_mem_image, IsDominant]
  apply forall_congr'
  intro α
  apply forall_congr'
  intro ha
  obtain ⟨c, hc, he⟩ := hp.rootPairing_pos_factor ht hs ha.2.1
  rw [he, mul_nonneg_iff_of_pos_left hc]

end Langlands.RealReductive.IsCompactCartanCover
