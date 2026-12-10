import Langlands.Representation.RealReductive.CartanIdentityComponentTransport
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries

/-!
# Roots and parameters on the identity component

The identity component has the same Lie algebra and Cartan involution. The
Cartan equivalence transports roots, their trace-dual vectors and the parameter
conditions used for discrete series and their limits.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "S" => R.identityComponent

variable (h : LieSubalgebra ℝ R.lieAlgebra)

local notation "t" => R.identityComponentCartanSubalgebra h
local notation "e" => R.identityComponentCartanEquiv h

/-- Transport of linear forms by precomposition with the inverse Cartan equivalence. -/
def identityComponentCartanFormEquiv : (h →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (t →ₗ[ℝ] ℂ) :=
  LinearEquiv.congrLeft ℂ ℂ (e).toLinearEquiv

local notation "F" => R.identityComponentCartanFormEquiv h

@[simp]
theorem identityComponentCartanFormEquiv_apply (α : h →ₗ[ℝ] ℂ) (X : t) :
    F α X = α ((e).symm X) := rfl

private def identityComponentComplexLieEquiv : R.complexLieAlgebra ≃ₗ[ℂ] (S).complexLieAlgebra :=
  R.lieEquivToIdentityComponent.toLinearEquiv.baseChange ℝ ℂ _ _

local notation "E" => R.identityComponentComplexLieEquiv

private theorem identityComponentComplexLieEquiv_lie (X Y : R.complexLieAlgebra) :
    E ⁅X, Y⁆ = ⁅E X, E Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    induction Y using TensorProduct.inductionOn with
    | tmul w Y =>
      simp only [identityComponentComplexLieEquiv, LieAlgebra.ExtendScalars.bracket_tmul,
        LinearEquiv.baseChange_tmul, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie]
    | add U V hU hV => simp only [LieRing.lie_add, map_add, hU, hV]
  | add U V hU hV => simp only [LieRing.add_lie, map_add, hU, hV]

private theorem identityComponentComplexLieEquiv_tmul (z : ℂ) (X : h) :
    E (z ⊗ₜ[ℝ] (X : R.lieAlgebra)) = z ⊗ₜ[ℝ] (e X : (S).lieAlgebra) := rfl

private theorem identityComponentComplexLieEquiv_map_rootSpace (α : h →ₗ[ℝ] ℂ) :
    (R.rootSpace h α).map (E).toLinearMap = (S).rootSpace t (F α) := by
  ext Z
  obtain ⟨Y, rfl⟩ := (E).surjective Z
  have hmem : Y ∈ R.rootSpace h α ↔ E Y ∈ (S).rootSpace t (F α) := by
    rw [R.mem_rootSpace, (S).mem_rootSpace]
    constructor
    · intro hY Z
      obtain ⟨X, rfl⟩ : ∃ X, e X = Z := (e).surjective Z
      simpa only [R.identityComponentComplexLieEquiv_lie,
        R.identityComponentComplexLieEquiv_tmul, map_smul,
        R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply] using
        congrArg E (hY X)
    · intro hY X
      apply (E).injective
      simpa only [R.identityComponentComplexLieEquiv_lie,
        R.identityComponentComplexLieEquiv_tmul, map_smul,
        R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply] using hY (e X)
  rw [← hmem]
  change (∃ X ∈ R.rootSpace h α, E X = E Y) ↔ _
  simp [(E).injective.eq_iff]

private theorem identityComponentComplexLieEquiv_map_kAlgebra :
    R.kAlgebra.toSubmodule.map (E).toLinearMap = (S).kAlgebra.toSubmodule := by
  rw [R.kAlgebra_toSubmodule_eq_span, (S).kAlgebra_toSubmodule_eq_span,
    Submodule.map_span, Set.image_image]
  congr 1
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨R.lieEquivToIdentityComponent X, (S).mem_realKAlgebra.mpr
      (R.mem_realKAlgebra.mp hX), rfl⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨X', rfl⟩ := R.lieEquivToIdentityComponent.surjective X
    exact ⟨X', R.mem_realKAlgebra.mpr ((S).mem_realKAlgebra.mp hX), rfl⟩

/-- The Cartan equivalence preserves and reflects roots. -/
theorem isRoot_identityComponentCartanFormEquiv_iff (α : h →ₗ[ℝ] ℂ) :
    (S).IsRoot t (F α) ↔ R.IsRoot h α := by
  unfold IsRoot
  rw [← (F).map_zero, ← R.identityComponentComplexLieEquiv_map_rootSpace h,
    ← Submodule.map_bot (E).toLinearMap]
  exact and_congr (not_congr (F).injective.eq_iff)
    (not_congr (Submodule.map_injective_of_injective (E).injective).eq_iff)

/-- A transported root is compact exactly when the original root is compact. -/
theorem isCompactRoot_identityComponentCartanFormEquiv_iff (α : h →ₗ[ℝ] ℂ) :
    (S).IsCompactRoot t (F α) ↔ R.IsCompactRoot h α := by
  unfold IsCompactRoot
  rw [R.isRoot_identityComponentCartanFormEquiv_iff h,
    ← R.identityComponentComplexLieEquiv_map_rootSpace h,
    ← R.identityComponentComplexLieEquiv_map_kAlgebra,
    Submodule.map_le_map_iff_of_injective (E).injective]

/-- The transported form has the transported trace-dual vector. -/
theorem corootVector_identityComponentCartanFormEquiv
    (hh : R.IsCartanSubalgebra h) (α : h →ₗ[ℝ] ℂ) :
    (S).corootVector t (F α) = e (R.corootVector h α) := by
  have hvec : (S).IsCorootVector t (F α) (e (R.corootVector h α)) := by
    intro Z
    obtain ⟨X, rfl⟩ : ∃ X, e X = Z := (e).surjective Z
    change -traceForm (R.lieEquivToIdentityComponent (R.corootVector h α) : A)
      (R.lieEquivToIdentityComponent X : A) = (F α (e X)).im
    rw [R.coe_lieEquivToIdentityComponent, R.coe_lieEquivToIdentityComponent,
      R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply]
    exact R.isCorootVector_corootVector h (R.existsUnique_isCorootVector hh α).exists X
  obtain ⟨_, _, huniq⟩ := (S).existsUnique_isCorootVector
    (R.isCartanSubalgebra_identityComponentCartanSubalgebra hh) (F α)
  exact (huniq _ ((S).isCorootVector_corootVector t ⟨_, hvec⟩)).trans (huniq _ hvec).symm

/-- Changing the Cartan by the equivalence preserves the root pairing. -/
theorem rootPairing_identityComponentCartanFormEquiv
    (hh : R.IsCartanSubalgebra h) (lam α : h →ₗ[ℝ] ℂ) :
    (S).rootPairing t (F lam) (F α) = R.rootPairing h lam α := by
  simp only [rootPairing, R.corootVector_identityComponentCartanFormEquiv h hh,
    R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply]

variable {h}

/-- The image of a positive system is the positive system for the image of its regular element. -/
theorem isPositiveSystem_identityComponentCartanFormEquiv
    {Δ : Set (h →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem h Δ) :
    (S).IsPositiveSystem t (F '' Δ) := by
  obtain ⟨X, hX, rfl⟩ := hΔ
  refine ⟨e X, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α, rfl⟩ := (F).surjective β
    simpa only [R.identityComponentCartanFormEquiv_apply, LieEquiv.symm_apply_apply] using
      hX α ((R.isRoot_identityComponentCartanFormEquiv_iff h α).mp hβ)
  · ext β
    obtain ⟨α, rfl⟩ := (F).surjective β
    simp [Set.mem_image, (F).injective.eq_iff, positiveRootsOf,
      R.isRoot_identityComponentCartanFormEquiv_iff]

/-- The half sum of a transported finite system is the transported half sum. -/
theorem rho_identityComponentCartanFormEquiv
    {Δ : Set (h →ₗ[ℝ] ℂ)} (hΔ : Δ.Finite) :
    rho (F '' Δ) = F (rho Δ) := by
  rw [rho, rho, map_smul, finsum_mem_image (F).injective.injOn]
  exact congrArg ((2⁻¹ : ℂ) • ·) ((F).toAddEquiv.map_finsum_mem (fun α => α) hΔ).symm

/-- Transport preserves dominance for the transported positive system. -/
theorem isDominant_identityComponentCartanFormEquiv
    (hh : R.IsCartanSubalgebra h) {Δ : Set (h →ₗ[ℝ] ℂ)} {lam : h →ₗ[ℝ] ℂ}
    (hdom : R.IsDominant h Δ lam) :
    (S).IsDominant t (F '' Δ) (F lam) := by
  rintro _ ⟨α, hα, rfl⟩
  rw [R.rootPairing_identityComponentCartanFormEquiv h hh]
  exact hdom α hα

/-- Transport preserves and reflects parameter regularity. -/
theorem isRegularParameter_identityComponentCartanFormEquiv_iff
    (hh : R.IsCartanSubalgebra h) (lam : h →ₗ[ℝ] ℂ) :
    (S).IsRegularParameter t (F lam) ↔ R.IsRegularParameter h lam := by
  constructor
  · intro hreg α hα
    rw [← R.rootPairing_identityComponentCartanFormEquiv h hh]
    exact hreg _ ((R.isRoot_identityComponentCartanFormEquiv_iff h α).mpr hα)
  · intro hreg β hβ
    obtain ⟨α, rfl⟩ := (F).surjective β
    rw [R.rootPairing_identityComponentCartanFormEquiv h hh]
    exact hreg α ((R.isRoot_identityComponentCartanFormEquiv_iff h α).mp hβ)

/-- A simple root of the image pulls back to a simple root. -/
theorem isSimpleRoot_of_identityComponentCartanFormEquiv
    {Δ : Set (h →ₗ[ℝ] ℂ)} {α : h →ₗ[ℝ] ℂ} (hα : IsSimpleRoot (F '' Δ) (F α)) :
    IsSimpleRoot Δ α := by
  obtain ⟨⟨β, hβ, he⟩, hsimple⟩ := hα
  refine ⟨(F).injective he ▸ hβ, ?_⟩
  intro γ hγ δ hδ hsum
  exact hsimple _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ (by rw [hsum, map_add])

/-- Nondegeneracy is preserved because compact simple roots and their pairings are preserved. -/
theorem isNondegenerateParameter_identityComponentCartanFormEquiv
    (hh : R.IsCartanSubalgebra h) {Δ : Set (h →ₗ[ℝ] ℂ)} {lam : h →ₗ[ℝ] ℂ}
    (hnd : R.IsNondegenerateParameter h lam Δ) :
    (S).IsNondegenerateParameter t (F lam) (F '' Δ) := by
  intro β hβ hcompact
  obtain ⟨α, rfl⟩ := (F).surjective β
  rw [R.rootPairing_identityComponentCartanFormEquiv h hh]
  exact hnd α (R.isSimpleRoot_of_identityComponentCartanFormEquiv hβ)
    ((R.isCompactRoot_identityComponentCartanFormEquiv_iff h α).mp hcompact)

end Langlands.RealReductive.RealReductiveGroup
