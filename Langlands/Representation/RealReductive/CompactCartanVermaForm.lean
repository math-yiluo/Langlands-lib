import Langlands.Representation.RealReductive.CompactCartanAntiDual
import Langlands.Representation.RealReductive.CompactCartanUpwardVerma
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter

/-! # An invariant Hermitian form on the lowest Verma module -/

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

/-- The antidual contains a functional of the bottom weight, normalized
at the given vector and killed by the negative root spaces. -/
theorem exists_antiDualLowestWeight (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {d : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {η : W} (him : ∀ X, (η X).re = 0) (hs : R.HasPositiveRootShiftWeights Δ η d)
    {x : V} (hx : x ∈ R.compactCartanWeightSpace d η) (hne : x ≠ 0) :
    ∃ f : V →ₗ⋆[ℂ] ℂ, f x = 1 ∧
      f ∈ R.compactCartanHighestWeightSpace (Neg.neg '' Δ) (R.antiDualLieAction d) η := by
  let S : Set W := {γ | γ ≠ η}
  let U := ⨆ γ ∈ S, R.compactCartanWeightSpace d γ
  have hd : Disjoint (R.compactCartanWeightSpace d η) U :=
    (R.iSupIndep_compactCartanWeightSpace h𝔱.1 d).disjoint_biSup (by exact fun h => h rfl)
  have hx' : U.mkQ x ≠ 0 := by
    intro h
    exact hne (Submodule.disjoint_def.mp hd x hx ((Submodule.Quotient.mk_eq_zero U).mp h))
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one ℂ hx'
  let f : V →ₗ⋆[ℂ] ℂ := {
    toFun := fun v => conj (p (U.mkQ v))
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have hf {γ : W} (hγ : γ ≠ η) {v : V} (hv : v ∈ R.compactCartanWeightSpace d γ) : f v = 0 := by
    have hv' : v ∈ U := (le_iSup₂ (f := fun (β : W) (_ : β ∈ S) =>
      R.compactCartanWeightSpace d β) γ hγ) hv
    have hz : U.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hv'
    change conj (p (U.mkQ v)) = 0
    rw [hz, map_zero, map_zero]
  have hspan (v : V) : v ∈ ⨆ γ : W, R.compactCartanWeightSpace d γ := by rw [hs.1]; trivial
  refine ⟨f, show conj (p (U.mkQ x)) = 1 by rw [hp, map_one], ?_⟩
  rw [R.mem_compactCartanHighestWeightSpace, R.mem_compactCartanWeightSpace]
  constructor
  · intro X
    apply LinearMap.ext
    intro v
    rw [antiDualLieAction_apply, complexLieConj_tmul, map_one, LinearMap.smul_apply]
    induction hspan v using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, neg_add, hv, hw, map_add, smul_add]
    | mem γ v hv =>
      rw [R.mem_compactCartanWeightSpace.mp hv X, map_smulₛₗ]
      by_cases he : γ = η
      · have hc : conj (η X) = -η X := by apply Complex.ext <;> simp [him X]
        rw [he, hc, neg_smul, neg_neg]
      · rw [hf he hv, smul_zero, neg_zero, smul_zero]
  · rintro _ ⟨α, hα, rfl⟩ Y hY
    have hr := compactCartanRootNegation R 𝔱 h𝔱 α (IsPositiveSystem.isRoot R 𝔱 hΔ hα)
    have hY' : R.complexLieConj Y ∈ R.cartanRootSpace 𝔱 α := by
      simpa only [neg_neg] using complexLieConj_mem_cartanRootSpace_neg (R := R) (𝔥 := 𝔱)
        (α := -α) (fun X => by simp [hr.1 X]) hY
    apply LinearMap.ext
    intro v
    rw [antiDualLieAction_apply, LinearMap.zero_apply, neg_eq_zero]
    induction hspan v using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, add_zero]
    | mem γ v hv =>
      by_cases hv₀ : v = 0
      · simp [hv₀]
      have hn : R.compactCartanWeightSpace d γ ≠ ⊥ := fun h => hv₀ (by simpa [h] using hv)
      apply hf _ (R.mem_compactCartanWeightSpace_root_apply hv hY')
      obtain ⟨roots, hroots, rfl⟩ := hs.2 γ hn
      obtain ⟨X₀, _, he⟩ := hΔ
      let a : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
      have hpos : 0 < a α := by rw [he] at hα; exact hα.2
      have hsum : 0 ≤ a roots.sum := by
        rw [map_list_sum]
        apply List.sum_nonneg
        intro y hy
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hy
        have h := hroots β hβ
        rw [he] at h
        exact h.2.le
      intro heq
      have := congrArg a heq
      rw [map_add, map_add] at this
      linarith

/-- The Hermitian pairing on a lowest Verma module is normalized on the
canonical generator and invariant under the real Lie algebra. -/
def IsNormalizedLowestVermaForm (Δ : Set W) (X₀ : 𝔱) (lam : W)
    (B : R.CompactCartanLowestVerma Δ X₀ lam →ₗ[ℂ] R.CompactCartanLowestVerma Δ X₀ lam →ₗ⋆[ℂ] ℂ) :
    Prop :=
  R.IsInvariantHermitian (R.compactCartanLowestVermaAction Δ X₀ lam) B ∧
  B (R.compactCartanLowestVermaUnit Δ X₀ lam) (R.compactCartanLowestVermaUnit Δ X₀ lam) = 1

private theorem antiDual_kill_positiveRootSubmodule (h𝔱 : R.IsCompactCartan 𝔱)
    {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {η : W} {f : V}
    (hf : f ∈ R.compactCartanHighestWeightSpace Δ d η) :
    ∀ y ∈ positiveRootSubmodule (R.complexCartanSubalgebra 𝔱) (-Complex.I • R.complexCartanOne X₀),
      d y f = 0 := by
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let X := -Complex.I • R.complexCartanOne X₀
  have hpos i := (R.sortedWeightBasis_realWeight_pos_iff hΔX₀ S hw hb i).mp
  let act := LinearMap.applyₗ (R := ℂ) f ∘ₗ d.toLinearMap
  rw [positiveRootSubmodule_eq_span S.b S.w S.mem]
  have hspan : Submodule.span ℂ (S.b '' {i | 0 < realWeight S.w X i}) ≤ act.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr ((R.mem_compactCartanHighestWeightSpace.mp hf).2
      (α i) (hpos i hi) (S.b i) (hb i))
  exact fun y hy => LinearMap.mem_ker.mp (hspan hy)

set_option maxHeartbeats 600000 in
theorem exists_normalizedLowestVermaForm (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀)
    (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀) {lam : W} (him : ∀ X, ((lam + rho Δ) X).re = 0) :
    ∃ B, R.IsNormalizedLowestVermaForm Δ X₀ lam B := by
  let d := R.compactCartanLowestVermaAction Δ X₀ lam
  let x := R.compactCartanLowestVermaUnit Δ X₀ lam
  obtain ⟨hk, hw, hcyc⟩ := R.compactCartanLowestVermaAction_unit hΔX₀ lam
  have hx : x ∈ R.compactCartanWeightSpace d (lam + rho Δ) :=
    R.mem_compactCartanWeightSpace_iff_complex.mpr hw
  have hs := (R.compactCartanWeightSpaces_of_cyclic_lowestWeight h𝔱 hΔ hx hk hcyc).1
  obtain ⟨f, hf, hf'⟩ := R.exists_antiDualLowestWeight h𝔱 hΔ him hs hx
    (R.compactCartanLowestVermaUnit_ne_zero h𝔱 Δ hX₀ lam)
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα
  have he : Neg.neg '' Δ = R.positiveRootsOf 𝔱 (-X₀) := by
    rw [R.positiveRootsOf_neg_eq_neg_image h𝔱, hΔX₀]
  have hkill := R.antiDual_kill_positiveRootSubmodule h𝔱 hneg he hf'
  have hweight := (R.mem_compactCartanHighestWeightSpace_complex.mp hf').1
  let T := highestWeightVermaLift (R.antiDualLieAction d) f hkill hweight
  have hT : T x = f := highestWeightVermaLift_unit _ _ hkill hweight
  refine ⟨hermitianAverage T, R.isInvariantHermitian_hermitianAverage d T
    (highestWeightVermaLift_lie _ _ hkill hweight), ?_⟩
  change hermitianAverage T x x = 1
  rw [hermitianAverage_apply, hT, hf, map_one]
  norm_num

end Langlands.RealReductive.RealReductiveGroup
