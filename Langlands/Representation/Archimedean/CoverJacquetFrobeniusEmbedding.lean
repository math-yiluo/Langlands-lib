import Langlands.Representation.Archimedean.CoverJacquetFrobeniusEquivariance
import Langlands.Representation.Archimedean.CompactFiniteInvariantClosure

/-! # Injectivity of the covered Frobenius map -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R}

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

include hp in
private theorem coverExp_mem_connectedComponent_one (X : R.lieAlgebra) :
    R.coverExp p X ∈ connectedComponent (1 : E) := by
  let γ : ℝ → E := fun t => R.coverExp p (t • X)
  have hγ : Continuous γ := (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  have h₀ : γ 0 = 1 := by simp [γ, R.coverExp_zero p hp]
  have h₁ : γ 1 = R.coverExp p X := by simp [γ]
  rw [← h₁, ← h₀]
  exact (isPreconnected_range hγ).subset_connectedComponent (mem_range_self 0) (mem_range_self 1)

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

set_option maxHeartbeats 1000000 in
include ν μ in
/-- The compact-finite smooth module of an irreducible unitary admissible
representation is irreducible for the lifted compact and real Lie actions. -/
theorem coverCompactFinite_eq_bot_or_eq_top (hP : IsMinimalParabolicPair P) (U : Submodule ℂ V)
    (hK : ∀ (k : K) (v : V), v ∈ U → s k v ∈ U)
    (hD : ∀ (X : R.lieAlgebra) (v : V), v ∈ U → D (1 ⊗ₜ[ℝ] X) v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  have hj : Injective j := Subtype.val_injective.comp Subtype.val_injective
  let W : Subrepresentation π.restrictToCompact :=
    { toSubmodule := U.map j
      apply_mem_toSubmodule := by
        rintro k _ ⟨v, hv, rfl⟩
        exact ⟨s k v, hK k v hv, rfl⟩ }
  have hfin : ∀ w ∈ W.toSubmodule, FiniteVectors.IsFiniteVector π.restrictToCompact w := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hLie : π.IsCompactFiniteLieStable I W := by
    refine ⟨hfin, fun X _ => ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨D (1 ⊗ₜ[ℝ] X) v, hD X v hv, R.coverCompactFiniteLieAction_real p hp π X v⟩
  let C := W.toSubmodule.topologicalClosure
  have hc : IsClosed (C : Set π.Space) := Submodule.isClosed_topologicalClosure _
  have hk (k : K) (w : π.Space) (hw : w ∈ C) : π.action (k : E) w ∈ C := by
    refine closure_minimal ?_ (hc.preimage (π.action (k : E)).continuous) hw
    exact fun z hz => Submodule.le_topologicalClosure _ (W.apply_mem_toSubmodule k hz)
  have hinv (g : E) (w : π.Space) (hw : w ∈ C) : π.action g w ∈ C := by
    obtain ⟨k, H, n, rfl⟩ := P.exists_coverKAN p hp hP g
    obtain ⟨Y, hY⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mp n.property
    have ha : P.coverA p H ∈ connectedComponent (1 : E) := by
      change R.coverExp p (P.splitLieInclusion H) ∈ connectedComponent (1 : E)
      exact coverExp_mem_connectedComponent_one (hp := hp) _
    have hn : (n : E) ∈ connectedComponent (1 : E) :=
      hY ▸ coverExp_mem_connectedComponent_one (hp := hp) (Y : R.lieAlgebra)
    rw [mul_assoc, map_mul, mul_apply_eq_comp]
    exact hk k _ (hLie.apply_mem_closure_connectedComponent I π ν μ
      (mul_mem_connectedComponent_one ha hn) hw)
  rcases π.irreducible.2 C hc hinv with hbot | htop
  · left
    refine le_antisymm (fun v hv => ?_) bot_le
    have hm : j v ∈ C := Submodule.le_topologicalClosure _ ⟨v, hv, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact hj (by simpa only [map_zero] using hm)
  · right
    apply top_unique
    intro v _
    have hv : j v ∈ C := by rw [htop]; trivial
    have hm : j v ∈ W.toSubmodule := mem_compactSubrepresentation_of_mem_closure
      K π.action π.continuous_action ν π.admissible W hfin hv v.property
    obtain ⟨w, hw, he⟩ := hm
    exact hj he ▸ hw

namespace CoverJacquetEigenquotient

variable (d : CoverJacquetEigenquotient R p hp π P) (hP : IsMinimalParabolicPair P)

include ν μ in
/-- The compact-finite Frobenius map for a nonzero minimal Jacquet eigenquotient
is injective. -/
theorem frobeniusCompactFinite_injective : Injective (d.frobeniusCompactFinite ν μ hP) := by
  let F := d.frobeniusCompactFinite ν μ hP
  suffices LinearMap.ker F = ⊥ from LinearMap.ker_eq_bot.mp this
  have hK (k : K) (v : V) (hv : v ∈ LinearMap.ker F) : s k v ∈ LinearMap.ker F := by
    change F v = 0 at hv
    change F (s k v) = 0
    rw [show F (s k v) = inducedFamilyKFiniteAction p P d.inducing.action k (F v) from
      d.frobeniusCompactFinite_compact ν μ hP v k, hv, map_zero]
  have hD (X : R.lieAlgebra) (v : V) (hv : v ∈ LinearMap.ker F) :
      D (1 ⊗ₜ[ℝ] X) v ∈ LinearMap.ker F := by
    change F v = 0 at hv
    have hc (k : K) : d.compactFrobenius v k = 0 := by
      rw [← d.frobeniusCompactFinite_apply ν μ hP, show F v = 0 from hv]
      rfl
    have hz (g : E) : (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val g = 0 := by
      rw [d.frobeniusSectionAt_apply ν μ hP, hc, smul_zero]
    have hd (g : E) :
        (d.frobeniusSectionAt ν μ hP d.normalizedExponent (D (1 ⊗ₜ[ℝ] X) v)).val g = 0 := by
      have he := d.hasDerivAt_frobeniusSection ν μ hP v X g
      simp only [hz] at he
      exact he.unique (hasDerivAt_const _ _)
    change F (D (1 ⊗ₜ[ℝ] X) v) = 0
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (F (D (1 ⊗ₜ[ℝ] X) v)).val k = 0
    rw [d.frobeniusCompactFinite_apply ν μ hP, ← d.frobeniusSectionAt_compact ν μ hP
      d.normalizedExponent]
    exact hd k
  rcases coverCompactFinite_eq_bot_or_eq_top (π := π) ν μ hP (LinearMap.ker F) hK hD with hb | ht
  · exact hb
  · exfalso
    let : Nontrivial d.inducing.Space := d.inducing_irreducible.1
    obtain ⟨z, hz⟩ := exists_ne (0 : d.inducing.Space)
    obtain ⟨v, rfl⟩ := d.projection_surjective z
    have hv : F v = 0 := LinearMap.mem_ker.mp (show v ∈ LinearMap.ker F by rw [ht]; trivial)
    apply hz
    rw [← d.compactFrobenius_one v, ← d.frobeniusCompactFinite_apply ν μ hP, show F v = 0 from hv]
    rfl

/-- Identify the compact-finite smooth module with its Frobenius image. -/
def frobeniusCompactFiniteEquivRange :
    V ≃ₗ[ℂ] LinearMap.range (d.frobeniusCompactFinite ν μ hP) :=
  LinearEquiv.ofInjective _ (d.frobeniusCompactFinite_injective ν μ hP)

end CoverJacquetEigenquotient

end Langlands.RealReductive.RealReductiveGroup
