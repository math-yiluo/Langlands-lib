import Langlands.Representation.RealReductive.CompactCartanBoundedRootSums
import Langlands.Representation.RealReductive.CompactCartanTranslationFactor
import Langlands.Representation.RealReductive.CompactCartanLowestWeightInvolution
import Langlands.Representation.Archimedean.RealGKSubmodule

/-! # Forcing the lowest compact type by translation -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Archimedean Langlands.Algebra.HarishChandra

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w z

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "P" => R.compactPositiveRoots Δ
local notation "b" => R.compactCartanLowestKTypeWeight Δ

/-- Within the indicated height interval, occurrence of any compact type forces
occurrence of the predicted bottom for modules with the given support and character. -/
def ForcesBottomWeight (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    (lam : W) (X₀ : 𝔱) (H : ℝ) : Prop :=
  ∀ V : GKModule.{u,v,w} R, V.IsAdmissible →
    HasSpecifiedInfinitesimalCharacter R V.lieAction (R.compactCartanCentralCharacter ht hd lam) →
    (∀ ν, R.compactCartanHighestWeightSpace P V.lieAction ν ≠ ⊥ →
      ∃ l : List (W), (∀ a ∈ l, a ∈ Δ) ∧ ν = b lam + l.sum) →
    (∃ ν, R.compactCartanHighestWeightSpace P V.lieAction ν ≠ ⊥ ∧
      (ν X₀).im ≤ (b lam X₀).im + H) →
    R.compactCartanHighestWeightSpace P V.lieAction (b lam) ≠ ⊥

variable {X₀ : 𝔱} {lam δ : 𝔱 →ₗ[ℝ] ℂ}

set_option maxHeartbeats 600000 in
/-- Take the finite downward factor from the opposite chamber and apply the
minimal tensor Casimir obstruction to the bounded displacement. -/
theorem forcesBottomWeight_of_dominant_shifts [ConnectedSpace G]
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ) (hp : ∀ a ∈ Δ, 0 < (a X₀).im)
    (hdom : R.IsDominant 𝔱 Δ lam) (him : ∀ X, (lam X).re = 0)
    (hint : R.IsAnalyticallyIntegral 𝔱 δ) (hδ : R.IsStrictlyDominant 𝔱 Δ δ) {H : ℝ}
    (hb : ∀ β ∈ R.boundedRootSums Δ X₀ H, R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (b lam + β)) :
    ForcesBottomWeight.{u,v,w} R ht hd (lam + δ) X₀ H := by
  intro V hadm hχ hs hne
  obtain ⟨β, hβ, hmin⟩ := R.exists_minimalCompactWeight_of_bound ht hd hp V.lieAction hs hne
  have hν := hb β hβ
  obtain ⟨l, hl, rfl⟩ := hβ.2
  have hneg : R.IsDominant 𝔱 (Neg.neg '' Δ) (-δ) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← R.rootPairingLeft_apply, map_neg, R.rootPairingLeft_apply,
      R.rootPairing_comm ht.2, ← R.rootPairingLeft_apply, map_neg,
      R.rootPairingLeft_apply, neg_neg, R.rootPairing_comm ht.2]
    exact (hδ a ha).le
  obtain ⟨F, hF, ⟨f, hf, hw, hcyc⟩, hirr⟩ := R.exists_compactCartanTranslationFactor ht
    (R.isPositiveSystem_neg_image ht hd) hneg ((R.analyticallyIntegralForms 𝔱).neg_mem hint)
  let : FiniteDimensional ℂ F.Space := hF.1
  obtain ⟨hη, hn⟩ := R.mem_compactCartanHighestWeightSpace.mp hw
  have hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), F.lieAction Y f = 0 :=
    fun α ha => hn (-α) ⟨α, ha, rfl⟩
  obtain ⟨hwF, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hd hη hkill hcyc
  obtain ⟨J, hJ, hJf⟩ := R.exists_cartanInvolutionOn_of_lowestWeight ht hd
    ⟨nontrivial_of_ne f 0 hf, hirr⟩ hf hη hkill
  have he := R.eq_nil_of_minimalCompactWeight ht hd him hdom
    (R.re_eq_zero_of_isAnalyticallyIntegral ht hint) hδ V.lieAction F.lieAction V.compatible
    F.compatible hadm hχ hp hl hmin hν hwF hf hline hkill hJ one_ne_zero (by rw [hJf, one_smul])
  simpa only [he, List.sum_nil, add_zero] using hmin.1

/-- A single threshold works for every admissible module of the specified
central character and compact support with a type in the height interval. -/
theorem eventually_forcesBottomWeight [ConnectedSpace G]
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ) (hp : ∀ a ∈ Δ, 0 < (a X₀).im)
    (H : ℝ) (hdom : R.IsDominant 𝔱 Δ lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hδi : R.IsAnalyticallyIntegral 𝔱 δ) (hδ : R.IsStrictlyDominant 𝔱 Δ δ) :
    ∀ᶠ n : ℕ in atTop, ForcesBottomWeight.{u,v,w} R ht hd (lam + (n + 1) • δ) X₀ H := by
  filter_upwards [R.eventually_dominant_boundedRootSums ht hd hp H hint hδi hδ] with n hn
  rw [succ_nsmul, ← add_assoc]
  refine R.forcesBottomWeight_of_dominant_shifts ht hd hp ?_ ?_ hδi hδ hn
  · intro a ha
    rw [← R.rootPairingLeft_apply, map_add, map_nsmul, R.rootPairingLeft_apply,
      R.rootPairingLeft_apply]
    exact add_nonneg (hdom a ha) (nsmul_nonneg (hδ a ha).le n)
  · apply R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hd
    rw [add_sub_right_comm]
    exact (R.analyticallyIntegralForms 𝔱).add_mem hint ((R.analyticallyIntegralForms 𝔱).nsmul_mem hδi n)

/-- An embedded module meeting the height bound contains the entire bottom
line of the ambient module when that weight is forced. -/
theorem bottomWeight_le_range_of_forced
    {ht : R.IsCompactCartan 𝔱} {hd : R.IsPositiveSystem 𝔱 Δ} {H : ℝ}
    (h : ForcesBottomWeight.{u,v,w} R ht hd lam X₀ H)
    {V : GKModule.{u,v,w} R} {X : GKModule.{u,v,z} R} (hadm : X.IsAdmissible)
    (hχ : HasSpecifiedInfinitesimalCharacter R X.lieAction (R.compactCartanCentralCharacter ht hd lam))
    (hs : R.HasLowestCompactCartanHighestWeight P Δ (b lam) X.lieAction)
    (j : V.compactAction.IntertwiningMap X.compactAction) (hj : Function.Injective j)
    (hjL : ∀ Y x, j (V.lieAction Y x) = X.lieAction Y (j x))
    (hne : ∃ ν, R.compactCartanHighestWeightSpace P V.lieAction ν ≠ ⊥ ∧
      (ν X₀).im ≤ (b lam X₀).im + H) :
    R.compactCartanHighestWeightSpace P X.lieAction (b lam) ≤ LinearMap.range j.toLinearMap := by
  have hw {ν : W} {x : V.Space} (hx : x ∈ R.compactCartanHighestWeightSpace P V.lieAction ν) :
      j x ∈ R.compactCartanHighestWeightSpace P X.lieAction ν := by
    obtain ⟨hxw, hxk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
    refine R.mem_compactCartanHighestWeightSpace.mpr ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩
    · intro Y
      rw [← hjL, R.mem_compactCartanWeightSpace.mp hxw Y, map_smul]
    · intro a ha Y hY
      rw [← hjL, hxk a ha Y hY, map_zero]
  have hj0 {x : V.Space} (hx : x ≠ 0) : j x ≠ 0 := fun he => hx (hj (he.trans (map_zero j).symm))
  have hχV : HasSpecifiedInfinitesimalCharacter R V.lieAction
      (R.compactCartanCentralCharacter ht hd lam) := by
    intro c
    ext x
    apply hj
    change j.toLinearMap _ = j.toLinearMap _
    rw [lift_apply_map_of_intertwines V.lieAction X.lieAction j.toLinearMap hjL, hχ,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_smul]
  have hsup : ∀ ν, R.compactCartanHighestWeightSpace P V.lieAction ν ≠ ⊥ →
      ∃ l : List (W), (∀ a ∈ l, a ∈ Δ) ∧ ν = b lam + l.sum := by
    intro ν hν
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hν
    exact hs.2 ν ((Submodule.ne_bot_iff _).mpr ⟨_, hw hx, hj0 hx0⟩)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (h V
    (IsAdmissibleGKModule.of_injective hadm j hj) hχV hsup hne)
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hs.1 (hw hx) (hj0 hx0)]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)

end Langlands.RealReductive.RealReductiveGroup
