import Langlands.Representation.RealReductive.CompactCartanVermaForm

/-! # Simplicity and nondegeneracy for lowest Verma modules -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.Archimedean
open scoped TensorProduct ComplexConjugate

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "W" => (𝔱 →ₗ[ℝ] ℂ)

variable {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {η : 𝔱 →ₗ[ℝ] ℂ}
  {S : Submodule ℂ V} (hS : ∀ X v, v ∈ S → d X v ∈ S)

include hS in
private theorem weight_in_stable (hs : R.HasPositiveRootShiftWeights Δ η d) (hne : S ≠ ⊥) :
    ∃ (γ : W) (v : V), v ∈ S ∧ v ≠ 0 ∧ v ∈ R.compactCartanWeightSpace d γ := by
  classical
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan : x ∈ ⨆ γ : W, R.compactCartanWeightSpace d γ := by rw [hs.1]; trivial
  obtain ⟨s, h⟩ := Submodule.mem_iSup_iff_exists_finset.mp hspan
  clear hspan
  induction s using Finset.induction_on generalizing x with
  | empty => simp at h; exact (hx' h).elim
  | @insert γ s _ ih =>
    by_cases hw : x ∈ R.compactCartanWeightSpace d γ
    · exact ⟨γ, x, hx, hx', hw⟩
    rw [R.mem_compactCartanWeightSpace] at hw
    obtain ⟨X, hX⟩ := not_forall.mp hw
    let Z : L := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
    let a := d Z - γ X • (1 : Module.End ℂ V)
    apply ih (x := a x) (S.sub_mem (hS Z x hx) (S.smul_mem _ hx)) (sub_ne_zero.mpr hX)
    clear hx hx' hw hX
    induction h using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem β x hβ =>
      induction hβ using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | mem hb x hx =>
        change d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x - γ X • x ∈ _
        rw [R.mem_compactCartanWeightSpace.mp hx X]
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp
        · exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hb
            (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx)))

include hS in
/-- A nonzero stable subspace with weights bounded below by the positive
root cone contains a vector killed by every negative root space. -/
theorem exists_lowest_of_stable (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hs : R.HasPositiveRootShiftWeights Δ η d) (hne : S ≠ ⊥) :
    ∃ (l : List W) (v : V), (∀ α ∈ l, α ∈ Δ) ∧ v ∈ S ∧ v ≠ 0 ∧
      v ∈ R.compactCartanHighestWeightSpace (Neg.neg '' Δ) d (η + l.sum) := by
  classical
  obtain ⟨γ, v, hv, hv₀, hw⟩ := R.weight_in_stable hS hs hne
  have hfinite : Δ.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun α hα => IsPositiveSystem.isRoot R 𝔱 hΔ hα
  obtain ⟨X, _, he⟩ := hΔ
  let a : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ Δ, ε ≤ a α := by
    by_cases hn : Δ.Nonempty
    · obtain ⟨α, hα, hmin⟩ := hfinite.exists_minimalFor a Δ hn
      refine ⟨a α, ?_, fun β hβ => le_of_not_gt fun h => h.not_ge (hmin hβ h.le)⟩
      rw [he] at hα
      exact hα.2
    · exact ⟨1, one_pos, fun β hβ => (hn ⟨β, hβ⟩).elim⟩
  obtain ⟨ε, hε, hle⟩ := hex
  obtain ⟨n, hn⟩ := exists_nat_gt ((a γ - a η) / ε)
  replace hn := (div_lt_iff₀ hε).mp hn
  induction n generalizing γ v with
  | zero =>
    obtain ⟨l, hl, rfl⟩ := hs.2 γ (fun h => hv₀ (by simpa [h] using hw))
    have hp : 0 ≤ a l.sum := by
      rw [map_list_sum]
      apply List.sum_nonneg
      intro y hy
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hy
      exact hε.le.trans (hle α (hl α hα))
    rw [map_add, Nat.cast_zero, zero_mul] at hn
    linarith
  | succ n ih =>
    by_cases hk : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y v = 0
    · obtain ⟨l, hl, hγ⟩ := hs.2 γ (fun h => hv₀ (by simpa [h] using hw))
      refine ⟨l, v, hl, hv, hv₀, R.mem_compactCartanHighestWeightSpace.mpr ⟨hγ ▸ hw, ?_⟩⟩
      rintro _ ⟨α, hα, rfl⟩
      exact hk α hα
    push Not at hk
    obtain ⟨α, hα, Y, hY, hYv⟩ := hk
    apply ih (γ + -α) (d Y v) (hS Y v hv) hYv (R.mem_compactCartanWeightSpace_root_apply hw hY)
    rw [map_add, map_neg]
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    linarith [hle α hα]

open private antiDual_kill_positiveRootSubmodule from
  Langlands.Representation.RealReductive.CompactCartanVermaForm
open private rho_neg_image from Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-- The central action on any vector satisfying the lowest weight relations. -/
theorem central_apply_of_lowest (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : W} {v : V}
    (hv : v ∈ R.compactCartanHighestWeightSpace (Neg.neg '' Δ) d (lam + rho Δ))
    (z : R.envelopingCenter) :
    UniversalEnvelopingAlgebra.lift ℂ d z.val v =
      R.compactCartanCentralCharacter h𝔱 hΔ lam z • v := by
  have hΔ' := R.isPositiveSystem_neg_image h𝔱 hΔ
  obtain ⟨Y, hY, he⟩ := hΔ'
  obtain ⟨B, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 Y hY
  have hp := R.isPositiveSystem_neg_image h𝔱 hΔ
  rw [R.compactCartanCentralCharacter_eq_of_positiveSystems h𝔱 hΔ hp lam,
    R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hp he B hw hb lam,
    rho_neg_image, sub_neg_eq_add]
  exact B.lift_apply_eq_highestWeightCharacter_smul (R.isLieAbelian_complexCartan h𝔱.1)
    _ d v (antiDual_kill_positiveRootSubmodule R h𝔱 hY he hv)
    (R.mem_compactCartanHighestWeightSpace_complex.mp hv).1 z

/-- The lowest Verma module is nonzero and has no proper nonzero Lie submodule. -/
def IsSimpleLowestVerma (Δ : Set W) (X₀ : 𝔱) (lam : W) : Prop :=
  Nontrivial (R.CompactCartanLowestVerma Δ X₀ lam) ∧
  ∀ S : Submodule ℂ (R.CompactCartanLowestVerma Δ X₀ lam),
    (∀ X v, v ∈ S → R.compactCartanLowestVermaAction Δ X₀ lam X v ∈ S) → S = ⊥ ∨ S = ⊤

variable {X₀ : 𝔱} {lam : 𝔱 →ₗ[ℝ] ℂ}

include hS in
theorem stable_eq_top_of_lowest (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (him : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    {x : V} (hcyc : cyclicLieSubmodule d x = ⊤)
    (hs : R.HasPositiveRootShiftWeights Δ (lam + rho Δ) d)
    (hline : R.compactCartanWeightSpace d (lam + rho Δ) = ℂ ∙ x)
    (hcentral : UniversalEnvelopingAlgebra.lift ℂ d R.traceCasimir.val =
      R.compactCartanCentralCharacter h𝔱 hΔ lam R.traceCasimir • 1) (hn : S ≠ ⊥) : S = ⊤ := by
  obtain ⟨l, v, hl, hv, hv₀, hvw⟩ := R.exists_lowest_of_stable hS h𝔱 hΔ hs hn
  rw [add_right_comm lam] at hvw
  have hc := R.central_apply_of_lowest h𝔱 hΔ hvw R.traceCasimir
  rw [hcentral,
    LinearMap.smul_apply, Module.End.one_apply] at hc
  have hemp := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive h𝔱 hΔ him hdom hl
    (smul_left_injective ℂ hv₀ hc.symm)
  rw [hemp, List.sum_nil, add_zero] at hvw
  have hvx := (R.mem_compactCartanHighestWeightSpace.mp hvw).1
  rw [hline] at hvx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvx
  have hc₀ : c ≠ 0 := fun h => hv₀ (by rw [h, zero_smul])
  apply top_unique
  rw [← hcyc]
  apply cyclicLieSubmodule_le_of_stable d S (fun Y _ hy => hS Y _ hy)
  simpa only [inv_smul_smul₀ hc₀] using S.smul_mem c⁻¹ hv

set_option maxHeartbeats 400000 in
theorem isSimpleLowestVerma (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    (him : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam) :
    R.IsSimpleLowestVerma Δ X₀ lam := by
  let d := R.compactCartanLowestVermaAction Δ X₀ lam
  let x := R.compactCartanLowestVermaUnit Δ X₀ lam
  have hx₀ := R.compactCartanLowestVermaUnit_ne_zero h𝔱 Δ hX₀ lam
  obtain ⟨hk, hw, hcyc⟩ := R.compactCartanLowestVermaAction_unit hΔX₀ lam
  have hx : x ∈ R.compactCartanWeightSpace d (lam + rho Δ) :=
    R.mem_compactCartanWeightSpace_iff_complex.mpr hw
  obtain ⟨hs, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight h𝔱 hΔ hx hk hcyc
  refine ⟨⟨x, 0, hx₀⟩, fun S hS => or_iff_not_imp_left.mpr fun hn => ?_⟩
  exact R.stable_eq_top_of_lowest (d := d) hS h𝔱 hΔ him hdom hcyc hs hline
    (R.compactCartanLowestVermaAction_central h𝔱 hΔ hX₀ hΔX₀ lam R.traceCasimir) hn

/-- The radical of a normalized invariant form vanishes on a simple lowest Verma module. -/
theorem IsSimpleLowestVerma.injective_form {R : RealReductiveGroup A G}
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {X₀ : 𝔱} {lam : 𝔱 →ₗ[ℝ] ℂ}
    (h : R.IsSimpleLowestVerma Δ X₀ lam) {B} (hB : R.IsNormalizedLowestVermaForm Δ X₀ lam B) :
    Function.Injective B := by
  apply LinearMap.ker_eq_bot.mp
  have hs : ∀ X v, v ∈ LinearMap.ker B →
      R.compactCartanLowestVermaAction Δ X₀ lam X v ∈ LinearMap.ker B := by
    intro X v hv
    rw [LinearMap.mem_ker] at hv ⊢
    apply LinearMap.ext
    intro y
    rw [hB.1.2, hv, LinearMap.zero_apply, neg_zero, LinearMap.zero_apply]
  rcases h.2 _ hs with hker | hker
  · exact hker
  · have hx : R.compactCartanLowestVermaUnit Δ X₀ lam ∈ LinearMap.ker B := by rw [hker]; trivial
    have hb := hB.2
    rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply] at hb
    exact (zero_ne_one hb).elim

end Langlands.RealReductive.RealReductiveGroup
