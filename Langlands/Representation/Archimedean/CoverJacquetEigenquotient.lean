import Langlands.Representation.Archimedean.CoverJacquetActions

/-! # Irreducible eigenquotients of covered minimal Jacquet modules -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe uA uG uE uV uW

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type uA} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type uE} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation.{uE, uV} E (R.coverMaximalCompact p))
  (P : ParabolicPair R)

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "Q" => R.coverJacquetModule p hp π P
local notation "N" => P.nilradicalActionSpan D

/-- A compact Levi quotient on which the split Lie algebra acts by a character. -/
structure CoverJacquetEigenquotient where
  /-- The finite-dimensional unitary representation of the lifted compact Levi. -/
  inducing : HilbertRepresentation.{uE, uW} (P.coverM p)
  inducing_finiteDimensional : FiniteDimensional ℂ inducing.Space
  inducing_irreducible : inducing.IsIrreducible
  inducing_unitary : inducing.IsUnitary
  /-- The unnormalized exponent of the split Lie algebra action. -/
  splitCharacter : P.splitPart →ₗ[ℝ] ℂ
  /-- The projection from compact-finite smooth vectors. -/
  projection : V →ₗ[ℂ] inducing.Space
  projection_surjective : Surjective projection
  projection_compact (m : P.coverM p) (hm : (m : E) ∈ R.coverMaximalCompact p) (v : V) :
    projection (R.coverCompactFiniteKAction p hp π ⟨m, hm⟩ v) =
      inducing.action m (projection v)
  projection_split (H : P.splitPart) (v : V) :
    projection (D ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) v) = splitCharacter H • projection v
  projection_nilradical (Y : R.complexLieAlgebra) (hY : Y ∈ P.complexNilradical) (v : V) :
    projection (D Y v) = 0

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

set_option maxHeartbeats 1800000 in
include ν μ in
/-- The minimal Jacquet module has an irreducible unitary compact Levi quotient
with a scalar split action. -/
theorem nonempty_coverJacquetEigenquotient (hR : R.IsInnerType) (hP : P.IsMinimal) :
    Nonempty (CoverJacquetEigenquotient.{uA, uG, uE, uV, uW} R p hp π P) := by
  classical
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace (R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  have hP' := (P.isMinimal_iff_isMinimalParabolicPair).mp hP
  let : CompactSpace (P.coverM p) :=
    isCompact_iff_compactSpace.mp (P.isCompact_coverM_of_minimal p hp hP')
  let : FiniteDimensional ℂ Q :=
    R.finiteDimensional_coverCompactFinite_nilradicalCoinvariants p hp π ν μ hR P hP
  let : Nontrivial Q := R.coverJacquetModule_nontrivial p hp π ν μ hR P hP
  let B := R.coverJacquetCompactAction p hp π P hP
  let L := R.coverJacquetSplitAction p hp π P
  let S : Set (Module.End ℂ Q) := Set.range B ∪ Set.range L
  obtain ⟨U, hU, hUinv, hUmax⟩ := exists_maximal_invariant_submodule S
  have hcomm (H : P.splitPart) : ∀ T ∈ S, Commute (L H) T := by
    rintro T (⟨m, rfl⟩ | ⟨H', rfl⟩)
    · exact R.commute_coverJacquetSplitAction_compact p hp π P hP H m
    · exact R.commute_coverJacquetSplitAction p hp π P H H'
  have hscalar (H : P.splitPart) : ∃ c : ℂ, ∀ q, L H q - c • q ∈ U :=
    exists_smul_sub_mem_of_maximal_invariant S U hU hUinv hUmax (L H)
      (hUinv _ (Or.inr ⟨H, rfl⟩)) (hcomm H)
  have hBmax (W : Submodule ℂ Q) (hUW : U ≤ W)
      (hW : ∀ m q, q ∈ W → B m q ∈ W) : W = U ∨ W = ⊤ := by
    apply hUmax W hUW
    rintro T (⟨m, rfl⟩ | ⟨H, rfl⟩) q hq
    · exact hW m q hq
    · obtain ⟨c, hc⟩ := hscalar H
      rw [← sub_add_cancel (L H q) (c • q)]
      exact W.add_mem (hUW (hc q)) (W.smul_mem c hq)
  let : Nontrivial (Q ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hU
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : Q ⧸ U)
  obtain ⟨q₀, rfl⟩ := Submodule.mkQ_surjective U x₀
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx₀
  let χ : P.splitPart →ₗ[ℝ] ℂ :=
    (ℓ.restrictScalars ℝ).comp
      ((U.mkQ.restrictScalars ℝ).comp ((LinearMap.applyₗ' ℝ q₀).comp L))
  have hχ (H : P.splitPart) (q : Q) : U.mkQ (L H q) = χ H • U.mkQ q := by
    obtain ⟨c, hc⟩ := hscalar H
    have heval (q' : Q) : U.mkQ (L H q') = c • U.mkQ q' := by
      have hz : U.mkQ (L H q' - c • q') = 0 := (Submodule.Quotient.mk_eq_zero U).2 (hc q')
      rw [map_sub, map_smul] at hz
      exact sub_eq_zero.mp hz
    have hcχ : χ H = c := by
      change ℓ (U.mkQ (L H q₀)) = c
      rw [heval, map_smul, hℓ, smul_eq_mul, mul_one]
    rw [hcχ, heval]
  let A := quotientEndHom B U (fun m => hUinv _ (Or.inl ⟨m, rfl⟩))
  let j : V →ₗ[ℂ] Q ⧸ U := U.mkQ ∘ₗ (N).mkQ
  have hj : Surjective j := (Submodule.mkQ_surjective U).comp (Submodule.mkQ_surjective (N))
  let iM := Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP')
  have hAc (x : Q ⧸ U) (l : (Q ⧸ U) →ₗ[ℂ] ℂ) : Continuous fun m => l (A m x) := by
    obtain ⟨v, rfl⟩ := hj x
    change Continuous fun m => (l ∘ₗ j) (R.coverCompactFiniteKAction p hp π (iM m) v)
    exact ((π.hasContinuousFiniteOrbits_compactFiniteSmoothAction 𝓘(ℝ, R.lieAlgebra) ν μ).2
      v (l ∘ₗ j)).comp (continuous_induced_rng.2 continuous_subtype_val)
  obtain ⟨τ, e, hfd, hunit, hτ⟩ := exists_unitary_hilbertRepresentation_of_compact.{uE, uV, uW} A hAc
  have hirr : τ.IsIrreducible := by
    refine ⟨e.symm.surjective.nontrivial, fun W _ hW => ?_⟩
    let W' := (W.comap e.toLinearMap).comap U.mkQ
    have hmem (q : Q) : q ∈ W' ↔ e (U.mkQ q) ∈ W := Iff.rfl
    have hUW : U ≤ W' := fun q hq => by
      rw [hmem, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hq, map_zero]
      exact W.zero_mem
    have hW' (m : P.coverM p) (q : Q) (hq : q ∈ W') : B m q ∈ W' := by
      rw [hmem] at hq ⊢
      have h : U.mkQ (B m q) = A m (U.mkQ q) := rfl
      rw [h, ← hτ]
      exact hW m _ hq
    rcases hBmax W' hUW hW' with h | h
    · left
      rw [eq_bot_iff]
      intro s hs
      obtain ⟨x, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective U x
      have hq : q ∈ U := h ▸ (hmem q).mpr hs
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hq, map_zero]
      exact Submodule.zero_mem _
    · right
      rw [eq_top_iff]
      intro s _
      obtain ⟨x, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective U x
      exact (hmem q).mp (h ▸ Submodule.mem_top)
  refine ⟨⟨τ, hfd, hirr, hunit, χ, e.toLinearMap ∘ₗ j, e.surjective.comp hj, ?_, ?_, ?_⟩⟩
  · intro m hm v
    exact (hτ m (j v)).symm
  · intro H v
    have h : U.mkQ ((N).mkQ (D ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) v)) =
        χ H • j v := hχ H ((N).mkQ v)
    change e (U.mkQ ((N).mkQ (D ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) v))) = χ H • e (j v)
    rw [h, map_smul]
  · intro Y hY v
    have hmem : D Y v ∈ N :=
      (le_iSup (fun X : P.complexNilradical => LinearMap.range (D X)) ⟨Y, hY⟩)
        (LinearMap.mem_range_self _ v)
    have hz : (N).mkQ (D Y v) = 0 := (Submodule.Quotient.mk_eq_zero (N)).mpr hmem
    change e (U.mkQ ((N).mkQ (D Y v))) = 0
    rw [hz, map_zero, map_zero]

end Langlands.RealReductive.RealReductiveGroup
