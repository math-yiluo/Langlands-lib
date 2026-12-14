import Langlands.Representation.RealReductive.CartanTraceDifferential
import Langlands.Representation.RealReductive.CommonCompactTrace

/-! # Multiplicities in compact blocks -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Module

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w s t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]

local notation "K" => R.maximalCompact
local notation "L" => R.kAlgebra

/-- The differential on an equivariant direct summand, with both splitting maps. -/
theorem IsKTypeDifferential.summand {ρ : Representation ℂ K V} {d : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hd : R.IsKTypeDifferential ρ d) (σ : Representation ℂ K W)
    (j : W →ₗ[ℂ] V) (p : V →ₗ[ℂ] W) (hpj : ∀ x, p (j x) = x)
    (hj : ∀ k x, j (σ k x) = ρ k (j x)) (hp : ∀ k x, p (ρ k x) = σ k (p x)) :
    ∃ δ : L →ₗ⁅ℂ⁆ Module.End ℂ W, R.IsKTypeDifferential σ δ ∧
      (∀ X x, j (δ X x) = d X (j x)) ∧ ∀ X x, p (d X x) = δ X (p x) := by
  have hr : ∀ k, ∀ x ∈ j.range, ρ k x ∈ j.range := by
    rintro k _ ⟨x, rfl⟩
    exact ⟨_, hj k x⟩
  have hk : ∀ k, ∀ x ∈ p.ker, ρ k x ∈ p.ker := by
    intro k x hx
    rw [LinearMap.mem_ker, hp, LinearMap.mem_ker.mp hx, map_zero]
  have h (X : L) (x : W) : j (p (d X (j x))) = d X (j x) := by
    obtain ⟨y, hy⟩ := hd.apply_mem hr X (LinearMap.mem_range_self j x)
    change j y = d X (j x) at hy
    rw [← hy, hpj]
  let δ : L →ₗ⁅ℂ⁆ Module.End ℂ W :=
    { toFun := fun X => p ∘ₗ d X ∘ₗ j
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
      map_lie' := by
        intros; ext
        simp [LieRing.of_associative_ring_bracket, h] }
  refine ⟨δ, ⟨fun x ℓ => ?_, fun γ X hX x ℓ => ?_⟩, h, fun X x => ?_⟩
  · simpa only [LinearMap.comp_apply, hp, hpj] using hd.1 (j x) (ℓ ∘ₗ p)
  · simpa only [LinearMap.comp_apply, hp, hpj] using! hd.2 γ X hX (j x) (ℓ ∘ₗ p)
  · have hx : x - j (p x) ∈ p.ker := by rw [LinearMap.mem_ker, map_sub, hpj, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using! LinearMap.mem_ker.mp (hd.apply_mem hk X hx))

variable {I : Type t} {E : I → Type s} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, FiniteDimensional ℂ (E i)]

private theorem hasSum_finrank_split (j : ∀ i, E i →ₗ[ℂ] V) (p : ∀ i, V →ₗ[ℂ] E i)
    (hpj : ∀ i x, p i (j i x) = x) (ho : ∀ i k, i ≠ k → ∀ x, p i (j k x) = 0)
    (hsep : ∀ x, (∀ i, p i x = 0) → x = 0)
    (U : Submodule ℂ V) (B : ∀ i, Submodule ℂ (E i)) (hs : {i | B i ≠ ⊥}.Finite)
    (hj : ∀ i, ∀ x ∈ B i, j i x ∈ U) (hp : ∀ i, ∀ x ∈ U, p i x ∈ B i) :
    HasSum (fun i => (finrank ℂ (B i) : ℂ)) (finrank ℂ U : ℂ) ∧
    HasSum (fun i => ‖(finrank ℂ (B i) : ℂ)‖) ‖(finrank ℂ U : ℂ)‖ := by
  classical
  let S := {i | B i ≠ ⊥}
  let : Fintype S := hs.fintype
  let q : U →ₗ[ℂ] (∀ i : S, B i.val) :=
    LinearMap.pi fun i => (p i.val).restrict (hp i.val)
  have hinj : Function.Injective q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    apply hsep
    intro i
    by_cases hi : B i = ⊥
    · exact Submodule.mem_bot ℂ |>.mp (hi ▸ hp i x x.prop)
    · exact congrArg Subtype.val (congrFun hx ⟨i, hi⟩)
  have hsurj : Function.Surjective q := by
    intro x
    refine ⟨⟨∑ i : S, j i.val (x i), U.sum_mem fun i _ => hj i.val _ (x i).prop⟩, ?_⟩
    funext i
    apply Subtype.ext
    change p i.val (∑ k : S, j k.val (x k)) = (x i : E i.val)
    rw [map_sum, Finset.sum_eq_single i, hpj]
    · exact fun k _ hki => ho _ _ (fun h => hki (Subtype.ext h.symm)) _
    · simp
  have he := (LinearEquiv.ofBijective q ⟨hinj, hsurj⟩).finrank_eq
  rw [finrank_pi_fintype] at he
  have hz (i : I) (hi : i ∉ S) : finrank ℂ (B i) = 0 := by
    rw [show B i = ⊥ from not_ne_iff.mp hi]; simp
  rw [he]
  constructor
  · apply (hasSum_subtype_iff_of_support_subset (s := S)
      (Function.support_subset_iff'.mpr fun i hi => by simp [hz i hi])).mp
    rw [Nat.cast_sum]
    exact hasSum_fintype _
  · apply (hasSum_subtype_iff_of_support_subset (s := S)
      (Function.support_subset_iff'.mpr fun i hi => by simp [hz i hi])).mp
    simp only [Complex.norm_natCast]
    rw [Nat.cast_sum]
    exact hasSum_fintype (fun i : S => (finrank ℂ (B i.val) : ℝ))

set_option maxHeartbeats 600000 in
/-- The projections from an admissible module to irreducible compact summands
compute the multiplicities of all compact highest weights. -/
theorem hasSum_compactCartanBlockRanks [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ρ : Representation ℂ K V} (ha : IsAdmissibleGKModule ρ)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : ∀ i, Representation ℂ K (E i))
    (δ : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (E i)) (hd : ∀ i, R.IsKTypeDifferential (σ i) (δ i))
    (hi : ∀ i, IsIrreducibleLieRepresentation (δ i))
    (j : ∀ i, E i →ₗ[ℂ] V) (p : ∀ i, V →ₗ[ℂ] E i)
    (hpj : ∀ i x, p i (j i x) = x) (ho : ∀ i k, i ≠ k → ∀ x, p i (j k x) = 0)
    (hsep : ∀ x, (∀ i, p i x = 0) → x = 0)
    (hj : ∀ i k x, j i (σ i k x) = ρ k (j i x))
    (hjd : ∀ i X x, j i (δ i X x) = d X (j i x))
    (hpd : ∀ i X x, p i (d X x) = δ i X (p i x)) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    let B := fun i => R.compactCartanKHighestWeightSpace ht Δ (δ i) ν
    let U := R.compactCartanKHighestWeightSpace ht Δ d ν
    HasSum (fun i => (finrank ℂ (B i) : ℂ)) (finrank ℂ U : ℂ) ∧
    HasSum (fun i => ‖(finrank ℂ (B i) : ℂ)‖) ‖(finrank ℂ U : ℂ)‖ := by
  classical
  intro B U
  refine hasSum_finrank_split j p hpj ho hsep U B ?_
    (fun i _ hx => R.map_mem_compactCartanKHighestWeightSpace_of_intertwines ht (hjd i) hx)
    (fun i _ hx => R.map_mem_compactCartanKHighestWeightSpace_of_intertwines ht (hpd i) hx)
  let S := {i | B i ≠ ⊥}
  change S.Finite
  rcases S.eq_empty_or_nonempty with h | ⟨i, hiS⟩
  · rw [h]; exact Set.finite_empty
  choose x hx hx0 using fun k : S => (Submodule.ne_bot_iff _).mp k.prop
  obtain ⟨W, hW, -, hT⟩ := OrderZero.common_space (σ i) ρ (hd i).1 ha
  have hw (k : S) : j k.val (x k) ∈ W := by
    obtain ⟨e, he, he'⟩ := R.exists_equiv_of_matching_compactCartanKHighestWeight ht hΔ
      (δ i) (δ k.val) (hi i) (hi k.val) (hx0 ⟨i, hiS⟩) (hx0 k) (hx ⟨i, hiS⟩) (hx k)
    have heq := (hd i).intertwine ht (hd k.val) e.toLinearMap he'
    rw [← he]
    apply hT (j k.val ∘ₗ e.toLinearMap)
    intro a y
    rw [LinearMap.comp_apply, heq, hj, LinearMap.comp_apply]
  let z : S → W := fun k => ⟨_, hw k⟩
  have hz : LinearIndependent ℂ z := by
    rw [linearIndependent_iff']
    intro s f heq k hk
    have h := congrArg (p k.val ∘ₗ W.subtype) heq
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem k hk] at h
    · rw [map_smul] at h
      change f k • p k.val (j k.val (x k)) = 0 at h
      rw [hpj] at h
      exact (smul_eq_zero.mp h).resolve_right (hx0 k)
    · intro l _ hl
      rw [map_smul]
      change f l • p k.val (j l.val (x l)) = 0
      rw [ho _ _ (fun h => hl (Subtype.ext h.symm)), smul_zero]
  exact hz.finite

end Langlands.RealReductive.RealReductiveGroup
