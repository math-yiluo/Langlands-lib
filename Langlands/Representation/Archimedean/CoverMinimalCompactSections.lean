import Langlands.Representation.Archimedean.CompactEquivariantSections
import Langlands.Representation.Archimedean.CoverCompactSectionSmoothness

/-!
# Compact-finite sections for minimal pairs on a cover

The compact Levi in a minimal pair admits Haar averaging on the cover.
The continuous compact picture therefore has a finite-orbit section
whose value at the identity is nonzero. The lifted Iwasawa coordinates extend
these sections to smooth sections of the normalized induction.
-/

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.Archimedean

open Langlands.RealReductive

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R)

section Hilbert

variable
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))

/-- In a minimal pair, an irreducible continuous unitary action of the lifted Levi
has finite-dimensional coefficient space. -/
theorem finiteDimensional_inducingSpace_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (hσ : IsContinuousRepresentation σ)
    (hunitary : ∀ m v, ‖σ m v‖ = ‖v‖) (hirr : IsTopologicallyIrreducible σ) :
    FiniteDimensional ℂ V := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace (P.coverM p) := isCompact_iff_compactSpace.mp (P.isCompact_coverM_of_minimal p hp hP)
  let : MeasurableSpace (P.coverM p) := borel (P.coverM p)
  let : BorelSpace (P.coverM p) := ⟨rfl⟩
  exact finiteDimensional_of_compact_unitary_irreducible σ Measure.haar hσ hunitary hirr

/-- A nonzero continuous inducing space for a lifted minimal Levi gives a continuous
covariant compact section with nonzero value at the identity and finite orbit span. -/
theorem exists_continuousCoverCompactSection_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (hσ : IsContinuousRepresentation σ) [Nontrivial V] :
    let K := R.coverMaximalCompact p
    let i := Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
    ∃ s : K → V, Continuous s ∧ s 1 ≠ 0 ∧
      (∀ k m, s (k * i m) = σ m⁻¹ (s k)) ∧
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k))) := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace (P.coverM p) := isCompact_iff_compactSpace.mp (P.isCompact_coverM_of_minimal p hp hP)
  let : CompactSpace (R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  let : MeasurableSpace (P.coverM p) := borel (P.coverM p)
  let : MeasurableSpace (R.coverMaximalCompact p) := borel (R.coverMaximalCompact p)
  let : BorelSpace (P.coverM p) := ⟨rfl⟩
  let : BorelSpace (R.coverMaximalCompact p) := ⟨rfl⟩
  let i := Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  exact exists_compactFiniteCovariantSection i hi Measure.haar σ hσ w Measure.haar
    (Subgroup.inclusion_injective _) hw

end Hilbert

section Extension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

set_option backward.isDefEq.respectTransparency false in
/-- Extend a finite-orbit covariant section by the normalized split character. -/
noncomputable def extendCoverCompactSection_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (ν : P.ComplexDual) (s : C(R.coverMaximalCompact p, V))
    (hs : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : R.coverMaximalCompact p => fun k => s (g⁻¹ * k))))
    (hcov : ∀ k (m : P.coverM p),
      s (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
        σ m⁻¹ (s k)) : P.inducedSmooth p σ ν :=
  let ℓ : P.ComplexDual := -(ν + ParabolicPair.ComplexDual.ofReal (P := P) P.rho)
  ⟨fun g => Complex.exp (ℓ (P.coverSplitCoordinate p hp hP g)) •
      s (P.coverCompactCoordinate p hp hP g), by
    constructor
    · apply IsSmoothAlong.smul
      · let := moduleNormedRing 𝔸
        let := moduleNormedAlgebra 𝔸
        let := R.expChartedSpace
        obtain ⟨B, hB, he⟩ := P.exists_coverSplitCoordinate_base p hp hP
        rw [he]
        let ℓc : P.splitPart →L[ℝ] ℂ :=
          (show P.splitPart →ₗ[ℝ] ℂ from ℓ).toContinuousLinearMap
        have hℓ : ContMDiff 𝓘(ℝ, P.splitPart) 𝓘(ℝ, ℂ) ∞ ℓc := ℓc.contDiff.contMDiff
        have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp :=
          Complex.contDiff_exp.contMDiff
        exact R.isSmoothAlong_comp_cover p hp (he.comp (hℓ.comp hB))
      · exact isSmoothAlong_comp_coverCompactCoordinate_of_finiteOrbit p P hp hP s hs
    · intro g m X n
      obtain ⟨hcompact, hsplit⟩ := P.coverKANCoordinates_mul p hp hP g m X n
      simp only [hcompact, hsplit, hcov, map_add, Complex.exp_add, map_smul, smul_smul]
      exact congrArg (fun z : ℂ => z • σ m⁻¹ (s (P.coverCompactCoordinate p hp hP g)))
        (mul_comm (Complex.exp (ℓ (P.coverSplitCoordinate p hp hP g))) (Complex.exp (ℓ X)))⟩

@[simp]
theorem inducedCompactRestriction_extendCoverCompactSection_of_minimal
    (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P) (ν : P.ComplexDual)
    (s : C(R.coverMaximalCompact p, V))
    (hs : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : R.coverMaximalCompact p => fun k => s (g⁻¹ * k))))
    (hcov : ∀ k (m : P.coverM p),
      s (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
        σ m⁻¹ (s k)) :
    inducedCompactRestriction p P σ ν
      (extendCoverCompactSection_of_minimal p P σ hp hP ν s hs hcov) = s := by
  funext k
  change Complex.exp ((-(ν + ParabolicPair.ComplexDual.ofReal (P := P) P.rho) : P.ComplexDual)
    (P.coverSplitCoordinate p hp hP k)) • s (P.coverCompactCoordinate p hp hP k) = s k
  simp only [P.coverSplitCoordinate_compact p hp hP k, map_zero, Complex.exp_zero, one_smul,
    P.coverCompactCoordinate_compact p hp hP k]

set_option backward.isDefEq.respectTransparency false in
/-- Finite translation span as a function implies compact finiteness in the smooth carrier. -/
theorem mem_inducedFamilyKFinite_of_finiteOrbit (v : InducedFamilyCompactPicture p P σ)
    (h : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : R.coverMaximalCompact p => fun k => v (g⁻¹ * k)))) :
    v ∈ inducedFamilyKFinite p P σ := by
  let e : InducedFamilyCompactPicture p P σ →ₗ[ℂ] (R.coverMaximalCompact p → V) :=
    (LinearMap.range (inducedCompactRestriction p P σ 0)).subtype
  let O := FiniteVectors.orbitSpan (inducedFamilyCompactAction p P σ) v
  let S := Submodule.span ℂ (Set.range fun g : R.coverMaximalCompact p => fun k => v (g⁻¹ * k))
  have he : Function.Injective e := Subtype.val_injective
  have hO : O ≤ S.comap e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k, rfl⟩
  let f : O →ₗ[ℂ] S := (e.comp O.subtype).codRestrict S fun x => hO x.property
  exact FiniteDimensional.of_injective f (fun x y hxy =>
    Subtype.ext (he (congrArg (fun z : S => (z : R.coverMaximalCompact p → V)) hxy)))

end Extension

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))

/-- A nonzero continuous minimal inducing representation has a compact-finite smooth section
whose value at the identity is nonzero. -/
theorem exists_inducedFamilyKFinite_eval_one_ne_zero_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (hσ : IsContinuousRepresentation σ) [Nontrivial V] :
    ∃ ξ : inducedFamilyKFinite p P σ, ξ.val 1 ≠ 0 := by
  obtain ⟨s, hsc, hs₀, hcov, hs⟩ := exists_continuousCoverCompactSection_of_minimal p P σ hp hP hσ
  let sc : C(R.coverMaximalCompact p, V) := ⟨s, hsc⟩
  let F := extendCoverCompactSection_of_minimal p P σ hp hP 0 sc hs hcov
  let v : InducedFamilyCompactPicture p P σ := ⟨s, ⟨F,
    inducedCompactRestriction_extendCoverCompactSection_of_minimal p P σ hp hP 0 sc hs hcov⟩⟩
  exact ⟨⟨v, mem_inducedFamilyKFinite_of_finiteOrbit p P σ v hs⟩, hs₀⟩

end Langlands.Archimedean
