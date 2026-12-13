import Langlands.Representation.Archimedean.AdmissibleStableFinite
import Langlands.Representation.Archimedean.CoverJacquetActions

/-! # Finite-dimensional spaces stable under compact intertwiners and compact derivatives -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
noncomputable section

namespace Langlands.Archimedean

variable {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V)

/-- The sum of the images of all intertwiners from the coordinate representation of `S`. -/
def compactIntertwinerSpan (S : Subrepresentation ρ) [FiniteDimensional ℂ S.toSubmodule] :
    Submodule ℂ V :=
  LinearMap.range (KFiniteDual.evalSum
    (gkIntertwiners ρ (Module.finrank ℂ S.toSubmodule) (KFiniteDual.subMatrix S)))

/-- Admissibility gives a simultaneous finite-dimensional stable space for the action
and every equivariant endomorphism. -/
theorem exists_compactIntertwinerSpan (ha : IsAdmissibleGKModule ρ)
    (hc : Langlands.Representation.HasContinuousFiniteOrbits ρ) (v : V) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧
      (∀ k w, w ∈ U → ρ k w ∈ U) ∧
      ∀ T : Module.End ℂ V, (∀ k w, T (ρ k w) = ρ k (T w)) → ∀ w ∈ U, T w ∈ U := by
  let S := FiniteVectors.orbitSubrepresentation ρ v
  have : FiniteDimensional ℂ S.toSubmodule := hc.1 v
  let H := gkIntertwiners ρ (Module.finrank ℂ S.toSubmodule) (KFiniteDual.subMatrix S)
  have : FiniteDimensional ℂ H := ha _ _ (KFiniteDual.continuous_subMatrix hc.2 S)
  have hsum (f : Fin (Module.finrank ℂ S.toSubmodule) → H) :
      KFiniteDual.evalSum H f = ∑ i, (f i : (Fin _ → ℂ) →ₗ[ℂ] V)
        (fun j => if i = j then (1 : ℂ) else 0) := by simp [KFiniteDual.evalSum]
  refine ⟨compactIntertwinerSpan ρ S, LinearMap.finiteDimensional_range (KFiniteDual.evalSum H),
    ?_, ?_, ?_⟩
  · have h := KFiniteDual.apply_mem_range_evalSum H (subInclusion S).2
      ((Module.finBasis ℂ S.toSubmodule).equivFun ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩)
    rw [subInclusion_apply] at h
    exact h
  · rintro k _ ⟨f, rfl⟩
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← (f i).2 k]
    exact KFiniteDual.apply_mem_range_evalSum H (f i).2 _
  · rintro T hT _ ⟨f, rfl⟩
    have hTH : ∀ Φ ∈ H, T ∘ₗ Φ ∈ H := by
      intro Φ hΦ k x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ k x, hT]
    rw [hsum, map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      KFiniteDual.apply_mem_range_evalSum H (hTH _ (f i).2) _

end Langlands.Archimedean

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
local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "j" => R.coverCompactFiniteInclusion p hp π

/-- Differentiate the compact orbit in the graph of `T` over a finite-dimensional
stable space. No continuity of `T` on the entire module is needed. -/
theorem coverCompactFiniteLieAction_graph (T : Module.End ℂ V)
    (hT : ∀ k w, T (s k w) = s k (T w)) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (hU : ∀ k w, w ∈ U → s k w ∈ U) {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra)
    {w : V} (hw : w ∈ U) : D (1 ⊗ₜ[ℝ] X) w ∈ U ∧
      T (D (1 ⊗ₜ[ℝ] X) w) = D (1 ⊗ₜ[ℝ] X) (T w) := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let F := (j).prod ((j).comp T)
  let B := U.map F
  let : FiniteDimensional ℂ B := Module.Finite.map U F
  let f (u : V) (t : ℝ) := π.action (R.coverExp p (t • X)) (j u)
  have hd (u : V) : HasDerivAt (f u) (j (D (1 ⊗ₜ[ℝ] X) u)) 0 := by
    rw [R.coverCompactFiniteLieAction_real p hp π]
    simpa only [zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self] using
      R.hasDerivAt_coverExp_orbit p hp π.action (j u) X 0 u.val.property
  have hf (t : ℝ) : (f w t, f (T w) t) ∈ B := by
    let k := R.compactOneParameter p ⟨X, hX⟩ (Multiplicative.ofAdd t)
    refine Submodule.mem_map.mpr ⟨s k w, hU k w hw, ?_⟩
    change (j (s k w), j (T (s k w))) = _
    rw [hT]
    change (π.action (k : E) (j w), π.action (k : E) (j (T w))) = _
    rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp]
  have hm : (j (D (1 ⊗ₜ[ℝ] X) w), j (D (1 ⊗ₜ[ℝ] X) (T w))) ∈ B := by
    apply B.closed_of_finiteDimensional.mem_of_tendsto ((hd w).prodMk (hd (T w))).tendsto_slope_zero
    exact Filter.Eventually.of_forall fun t =>
      B.smul_of_tower_mem _ (B.sub_mem (hf _) (hf _))
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp hm
  have hi : Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hu' : u = D (1 ⊗ₜ[ℝ] X) w := hi (congrArg Prod.fst he)
  subst u
  exact ⟨hu, hi (congrArg Prod.snd he)⟩

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

include ν μ in
theorem exists_coverCompactFinite_block (v : V) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧
      (∀ k w, w ∈ U → s k w ∈ U) ∧
      ∀ T : Module.End ℂ V, (∀ k w, T (s k w) = s k (T w)) → ∀ w ∈ U, T w ∈ U := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  exact exists_compactIntertwinerSpan s (π.isAdmissibleGKModule_compactFiniteSmoothAction 𝓘R)
    (π.hasContinuousFiniteOrbits_compactFiniteSmoothAction 𝓘R ν μ) v

end Langlands.RealReductive.RealReductiveGroup
