import Langlands.Representation.RealReductive.CompactCartanCoverParabolic
import Langlands.Representation.RealReductive.CompactCartanCoverModule
import Langlands.Representation.RealReductive.ParabolicRootTrace

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "J" => hp.complexLieEquiv
local notation "D" => IsFiniteCentralCover.lieEquiv R S (And.left hp)
attribute [local instance 100] LieRing.ofAssociativeRing
variable (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
  (P : ParabolicPair R) (hm : P.IsMinimal)
local notation "Q" => hp.liftMinimal ht hs P hm
local notation "E" => hp.splitEquiv ht hs P hm
local notation "L" => LinearEquiv.congrLeft ℝ ℝ (LinearEquiv.symm E)
include hp ht hs hm

theorem mem_restrictedRootSpace (α : Module.Dual ℝ P.splitPart) (X : S.lieAlgebra) :
    (X : B) ∈ (Q).rootSpace (L α) ↔ (D X : A) ∈ P.rootSpace α := by
  rw [(Q).mem_rootSpace, P.mem_rootSpace, and_iff_right X.property, and_iff_right (D X).property,
    (E).surjective.forall]
  apply forall_congr'
  intro Y
  let Z : S.lieAlgebra := ⟨Y, (Q).splitPart_le Y.property⟩
  change (⁅Z, X⁆ : S.lieAlgebra).val = (α (E Y) • X : S.lieAlgebra).val ↔
    (⁅D Z, D X⁆ : R.lieAlgebra).val = (α (E Y) • D X : R.lieAlgebra).val
  rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← LieEquiv.map_lie, ← map_smul]
  exact (D).injective.eq_iff.symm

/-- The differential on the restricted root space for the lifted form. -/
def restrictedRootEquiv (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (P : ParabolicPair R) (hm : P.IsMinimal) (α : Module.Dual ℝ P.splitPart) :
    (hp.liftMinimal ht hs P hm).rootSpace (α ∘ₗ (hp.splitEquiv ht hs P hm).toLinearMap) ≃ₗ[ℝ]
      P.rootSpace α :=
  hp.spaceEquiv (fun _ h => h.1) (fun _ h => h.1) (hp.mem_restrictedRootSpace ht hs P hm α)

theorem mem_positiveRoots (α : Module.Dual ℝ P.splitPart) :
    L α ∈ (Q).positiveRoots ↔ α ∈ P.positiveRoots := by
  have he := hp.restrictedRootEquiv ht hs P hm α
  have hreg : L α (Q).regularElement = α P.regularElement := by
    change α (E (Q).regularElement) = _
    rw [hp.splitEquiv_regularElement]
  change (L α ≠ 0 ∧ (Q).rootSpace (L α) ≠ ⊥) ∧ 0 < L α (Q).regularElement ↔
    (α ≠ 0 ∧ P.rootSpace α ≠ ⊥) ∧ 0 < α P.regularElement
  rw [hreg, ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact and_congr (and_congr (map_ne_zero_iff _ (L).injective) he.toEquiv.nontrivial_congr) Iff.rfl

theorem rho_splitEquiv (Y : (Q).splitPart) : (Q).rho Y = P.rho (E Y) := by
  rw [(Q).rho_apply, P.rho_apply]
  congr 1
  symm
  refine Finset.sum_bij (fun α _ => L α) ?_ (fun _ _ _ _ h => (L).injective h) ?_ ?_
  · intro α hα
    simpa only [Set.Finite.mem_toFinset, hp.mem_positiveRoots] using hα
  · intro β hβ
    obtain ⟨α, rfl⟩ := (L).surjective β
    exact ⟨α, by simpa only [Set.Finite.mem_toFinset, hp.mem_positiveRoots] using hβ, rfl⟩
  · intro α _
    have he : Module.finrank ℝ ((Q).rootSpace (L α)) = Module.finrank ℝ (P.rootSpace α) :=
      (hp.restrictedRootEquiv ht hs P hm α).finrank_eq
    rw [he]
    rfl

theorem nilradical_le_liftSpace : (Q).nilradical ≤ hp.liftSpace P.nilradical := by
  refine iSup_le fun β => iSup_le fun hβ => ?_
  obtain ⟨α, rfl⟩ := (L).surjective β
  intro Y hY
  let Z : S.lieAlgebra := ⟨Y, hY.1⟩
  apply (hp.mem_liftSpace _ Z).mpr
  exact P.rootSpace_le_nilradical ((hp.mem_positiveRoots ht hs P hm α).mp hβ)
    ((hp.mem_restrictedRootSpace ht hs P hm α Z).mp hY)

theorem mem_complexNilradical {Y : S.complexLieAlgebra} (hY : Y ∈ (Q).complexNilradical) :
    J Y ∈ P.complexNilradical := by
  obtain ⟨a, rfl⟩ := hY
  induction a using TensorProduct.inductionOn with
  | tmul c Z =>
    rw [LinearMap.baseChange_tmul, hp.complexLieEquiv_tmul]
    refine Submodule.tmul_mem_baseChange_of_mem _ ?_
    exact (hp.mem_liftSpace _ (Z : S.lieAlgebra)).mp
      (hp.nilradical_le_liftSpace ht hs P hm Z.property)
  | add a b ha hb => rw [map_add, map_add]; exact P.complexNilradical.add_mem ha hb

theorem nilradicalPower_le (X : GKModule.{u,v,w} S)
    (hk : hp.compactProjection.ker ≤ X.compactAction.ker) :
    X.nilradicalPower Q 1 ≤ (hp.descendModule X hk).nilradicalPower P 1 := by
  rw [GKModule.nilradicalPower_succ, GKModule.nilradicalPower_succ]
  apply Submodule.span_mono
  rintro _ ⟨Y, hy, z, hz, rfl⟩
  refine ⟨J Y, hp.mem_complexNilradical ht hs P hm hy, z, hz, ?_⟩
  change X.lieAction Y z = hp.descendLie X (J Y) z
  rw [hp.descendLie_apply]

theorem mem_closedPositiveChamber (Y : (Q).splitPart) (hy : E Y ∈ P.closedPositiveChamber) :
    Y ∈ (Q).closedPositiveChamber := by
  intro β hb
  obtain ⟨α, rfl⟩ := (L).surjective β
  exact hy α ((hp.mem_positiveRoots ht hs P hm α).mp hb)

omit hm in
theorem strictCoinvariants_descend (X : GKModule.{u,v,w} S)
    (hk : hp.compactProjection.ker ≤ X.compactAction.ker) (hx : X.HasStrictCoinvariants) :
    (hp.descendModule X hk).HasStrictCoinvariants := by
  intro P hm f hf hn η he Y hy hy0
  let Q' := hp.liftMinimal ht hs P hm
  let E' := hp.splitEquiv ht hs P hm
  obtain ⟨Z, rfl⟩ := E'.surjective Y
  rw [← hp.rho_splitEquiv ht hs P hm]
  have hz : Z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  refine hx Q' (hp.isMinimal_liftMinimal ht hs P hm) f hf
    ((hp.nilradicalPower_le ht hs P hm X hk).trans hn) (η ∘ₗ E'.toLinearMap) ?_ Z
    (hp.mem_closedPositiveChamber ht hs P hm Z hy) hz
  intro U x
  let V : S.lieAlgebra := ⟨U, Q'.splitPart_le U.property⟩
  have h := he (E' U) x
  change f (hp.descendLie X ((1 : ℂ) ⊗ₜ[ℝ] D V) x) = η (E' U) * f x at h
  rw [← hp.complexLieEquiv_tmul, hp.descendLie_apply] at h
  exact h

end Langlands.RealReductive.IsCompactCartanCover
