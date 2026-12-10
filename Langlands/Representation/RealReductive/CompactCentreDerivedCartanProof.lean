import Langlands.Representation.RealReductive.CompactCentreDerivedCartanStatement
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.Pair

/-! # Lifting compact Cartan subalgebras through the derived projection -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem mem_realKAlgebra_of_exp_smul {X : R.lieAlgebra}
    (h : ∀ t : ℝ, R.exp (t • X) ∈ R.maximalCompact) : X ∈ R.realKAlgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let u : ℝ → 𝔸 := fun t => R.toUnits (R.exp (t • X))
  have hu : HasDerivAt u (X : 𝔸) 0 := R.hasDerivAt_toUnits_exp_smul X
  have hu₀ : u 0 = 1 := by simp [u]
  have hd : HasDerivAt (fun t => R.dagger (u t)) (R.dagger (X : 𝔸)) 0 :=
    R.dagger.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
  have hp := hd.fun_mul hu
  have he : (fun t => R.dagger (u t) * u t) = fun _ => (1 : 𝔸) :=
    funext fun t => (R.mem_maximalCompact_iff_dagger_mul_self _).mp (h t)
  have hd₁ : R.dagger.linear 1 = 1 := R.dagger.map_one
  rw [he, hu₀, hd₁, mul_one, one_mul] at hp
  exact R.mem_realKAlgebra.mpr
    (eq_neg_of_add_eq_zero_left (hp.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))))

/-- A derived compact Cartan lifts by adjoining the Lie algebra centre. -/
theorem compactCentreDerivedCartan (P : CompactCentreDerivedProduct R) :
    CompactCentreDerivedCartanStatement P := by
  intro 𝔟 h𝔟
  let 𝔱 := 𝔟.comap P.lieProjection
  let : IsLieAbelian 𝔟 := P.derivedGroup.isLieAbelian_of_isCartanSubalgebra h𝔟.1
  let : IsLieAbelian 𝔱 := by
    constructor
    intro X Y
    have hX : ∀ Z : R.lieAlgebra, ⁅Z, X.val - P.lieInclusion (P.lieProjection X.val)⁆ = 0 :=
      P.central_remainder X.val
    have hY : ∀ Z : R.lieAlgebra, ⁅Z, Y.val - P.lieInclusion (P.lieProjection Y.val)⁆ = 0 :=
      P.central_remainder Y.val
    have hx : ⁅X.val - P.lieInclusion (P.lieProjection X.val), Y.val⁆ = 0 := by
      rw [← lie_skew, hX, neg_zero]
    have hy := hY (P.lieInclusion (P.lieProjection X.val))
    rw [sub_lie, sub_eq_zero] at hx
    rw [lie_sub, sub_eq_zero] at hy
    have hb : ⁅P.lieProjection X.val, P.lieProjection Y.val⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero 𝔟 𝔟 ⟨_, X.property⟩ ⟨_, Y.property⟩)
    apply Subtype.ext
    change ⁅X.val, Y.val⁆ = 0
    rw [hx, hy, ← LieHom.map_lie, hb, map_zero]
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · apply le_antisymm ?_ 𝔱.le_normalizer
    intro X hX
    change P.lieProjection X ∈ 𝔟
    rw [← h𝔟.1.self_normalizing]
    refine (𝔟.mem_normalizer_iff _).mpr fun Y hY => ?_
    have hin : P.lieInclusion Y ∈ 𝔱 := by
      change P.lieProjection (P.lieInclusion Y) ∈ 𝔟
      rwa [P.projection_inclusion]
    have h := (𝔱.mem_normalizer_iff X).mp hX _ hin
    change P.lieProjection ⁅X, P.lieInclusion Y⁆ ∈ 𝔟 at h
    simpa only [LieHom.map_lie, P.projection_inclusion Y] using h
  · intro X hX
    change P.lieProjection X ∈ 𝔟 at hX
    have hin : P.lieInclusion (P.lieProjection X) ∈ R.realKAlgebra := by
      apply mem_realKAlgebra_of_exp_smul
      intro t
      rw [← map_smul, ← P.exp_inclusion]
      change _ ∈ (R.maximalCompact : Set G)
      rw [← P.maximalCompact_image]
      let d := P.derivedGroup.exp (t • P.lieProjection X)
      exact ⟨(d, 1), ⟨P.derivedGroup.exp_mem_maximalCompact
        (P.derivedGroup.realKAlgebra.smul_mem t (h𝔟.2 hX)), Set.mem_univ _⟩, by simp [d]⟩
    let Z := X - P.lieInclusion (P.lieProjection X)
    have hz : Z ∈ R.realKAlgebra := by
      apply mem_realKAlgebra_of_exp_smul
      intro t
      let z : centreIdentityComponent G :=
        ⟨R.exp (t • Z), P.exp_center_mem _ ((LieAlgebra.center ℝ R.lieAlgebra).smul_mem t
          (P.central_remainder X))⟩
      change _ ∈ (R.maximalCompact : Set G)
      rw [← P.maximalCompact_image]
      exact ⟨(1, z), ⟨P.derivedGroup.maximalCompact.one_mem, Set.mem_univ _⟩, by simp [z]⟩
    exact sub_add_cancel X (P.lieInclusion (P.lieProjection X)) ▸ R.realKAlgebra.add_mem hz hin

/-- Compact Cartan subalgebras exist simultaneously on the two Lie algebras
of a compact-centre derived product. -/
theorem CompactCentreDerivedProduct.hasCompactCartan_iff (P : CompactCentreDerivedProduct R)
    (hCartan : ∀ 𝔱, R.IsCompactCartan 𝔱 → Nonempty (P.CartanData 𝔱)) :
    R.HasCompactCartan ↔ P.derivedGroup.HasCompactCartan := by
  constructor
  · rintro ⟨𝔱, h𝔱⟩
    obtain ⟨data⟩ := hCartan 𝔱 h𝔱
    exact ⟨data.cartan, data.cartan_compact⟩
  · rintro ⟨𝔟, h𝔟⟩
    exact ⟨𝔟.comap P.lieProjection, compactCentreDerivedCartan P 𝔟 h𝔟⟩

end Langlands.RealReductive
