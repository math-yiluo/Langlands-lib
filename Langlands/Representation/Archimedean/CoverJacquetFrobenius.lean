import Langlands.Representation.Archimedean.CoverJacquetEigenquotient
import Langlands.Representation.Archimedean.CoverMinimalCompactSections

/-! # Compact Frobenius functions on a finite central cover -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)

local notation "Kcov" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "τ" => d.inducing.action

/-- The parameter of normalized induction, obtained by subtracting the half-sum of roots. -/
def normalizedExponent : P.ComplexDual :=
  (show P.ComplexDual from d.splitCharacter) -
    ParabolicPair.ComplexDual.ofReal (P := P) P.rho

theorem normalizedExponent_add_rho (H : P.splitPart) :
    d.normalizedExponent H + (P.rho H : ℂ) = d.splitCharacter H := by
  change d.splitCharacter H - (P.rho H : ℂ) + (P.rho H : ℂ) = d.splitCharacter H
  exact sub_add_cancel _ _

/-- The compact Frobenius function \(k \mapsto J(k^{-1}v)\). -/
def compactFrobenius : V →ₗ[ℂ] (Kcov → d.inducing.Space) where
  toFun v k := d.projection (s k⁻¹ v)
  map_add' v w := funext fun k => by simp
  map_smul' c v := funext fun k => by simp

theorem compactFrobenius_apply (v : V) (k : Kcov) :
    d.compactFrobenius v k = d.projection (s k⁻¹ v) := rfl

theorem compactFrobenius_one (v : V) : d.compactFrobenius v 1 = d.projection v := by
  simp only [compactFrobenius_apply, inv_one, map_one, Module.End.one_apply]

theorem compactFrobenius_translate (a k : Kcov) (v : V) :
    d.compactFrobenius v (a⁻¹ * k) = d.compactFrobenius (s a v) k := by
  simp only [compactFrobenius_apply, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

theorem compactFrobenius_covariant (hP : IsMinimalParabolicPair P) (k : Kcov)
    (m : P.coverM p) (v : V) :
    d.compactFrobenius v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
      τ m⁻¹ (d.compactFrobenius v k) := by
  simp only [compactFrobenius_apply, mul_inv_rev, ← map_inv, map_mul, Module.End.mul_apply]
  exact d.projection_compact m⁻¹
    (P.coverM_le_coverMaximalCompact_of_minimal p hP (m⁻¹).property) (s k⁻¹ v)

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

include ν μ in
private theorem hasContinuousFiniteOrbits_coverCompactFiniteKAction :
    Langlands.Representation.HasContinuousFiniteOrbits s := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace Kcov :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  exact π.hasContinuousFiniteOrbits_compactFiniteSmoothAction 𝓘(ℝ, R.lieAlgebra) ν μ

include ν μ in
/-- On the orbit span of an individual compact-finite vector, the Jacquet
projection extends to a continuous linear map on the ambient Hilbert space. -/
theorem exists_projection_extension_on_compactOrbit (v : V) :
    ∃ B : π.Space →L[ℂ] d.inducing.Space, ∀ k : Kcov,
      B (π.action k (j v)) = d.projection (s k v) := by
  let O := FiniteVectors.orbitSpan s v
  let : FiniteDimensional ℂ O := (hasContinuousFiniteOrbits_coverCompactFiniteKAction ν μ).1 v
  have hj : Injective j := Subtype.val_injective.comp Subtype.val_injective
  let e := Submodule.equivMapOfInjective j hj O
  let : FiniteDimensional ℂ (O.map j) := inferInstance
  let : CompleteSpace (O.map j) := FiniteDimensional.complete ℂ (O.map j)
  let L : (O.map j) →ₗ[ℂ] d.inducing.Space :=
    d.projection.comp (O.subtype.comp e.symm.toLinearMap)
  refine ⟨L.toContinuousLinearMap.comp (O.map j).orthogonalProjectionOnto, fun k => ?_⟩
  let w : O := ⟨s k v, FiniteVectors.action_mem_orbitSpan s k v⟩
  change L ((O.map j).orthogonalProjectionOnto (e w : π.Space)) = d.projection (w : V)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  change d.projection (e.symm (e w) : V) = d.projection (w : V)
  rw [e.symm_apply_apply]

include ν μ in
theorem continuous_compactFrobenius (v : V) : Continuous (d.compactFrobenius v) := by
  obtain ⟨B, hB⟩ := d.exists_projection_extension_on_compactOrbit ν μ v
  have hc : Continuous fun k : Kcov => π.action k⁻¹ (j v) :=
    π.continuous_action.comp ((continuous_subtype_val.comp continuous_inv).prodMk continuous_const)
  exact (B.continuous.comp hc).congr fun k => hB k⁻¹

include ν μ in
theorem finiteDimensional_compactFrobenius_orbitSpan (v : V) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun a : Kcov => fun k => d.compactFrobenius v (a⁻¹ * k))) := by
  let O := FiniteVectors.orbitSpan s v
  let : FiniteDimensional ℂ O := (hasContinuousFiniteOrbits_coverCompactFiniteKAction ν μ).1 v
  have h : Submodule.span ℂ (Set.range fun a : Kcov => fun k => d.compactFrobenius v (a⁻¹ * k)) =
      O.map d.compactFrobenius := by
    change _ = (Submodule.span ℂ (Set.range fun a : Kcov => s a v)).map d.compactFrobenius
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℂ) (congrArg Set.range
      (funext fun a => funext fun k => d.compactFrobenius_translate a k v))
  rw [h]
  infer_instance

variable (hP : IsMinimalParabolicPair P)

include ν μ hP in
/-- The smooth section extending the compact Frobenius function at a normalized parameter. -/
def frobeniusSectionAt (ξ : P.ComplexDual) : V →ₗ[ℂ] P.inducedSmooth p τ ξ where
  toFun v :=
    extendCoverCompactSection_of_minimal p P τ hp hP ξ
      ⟨d.compactFrobenius v, d.continuous_compactFrobenius ν μ v⟩
      (d.finiteDimensional_compactFrobenius_orbitSpan ν μ v) (fun k m => d.compactFrobenius_covariant hP k m v)
  map_add' v w := Subtype.ext (funext fun g => by
    let k := P.coverCompactCoordinate p hp hP g
    let a := P.coverSplitCoordinate p hp hP g
    let z := Complex.exp (-(ξ a + (P.rho a : ℂ)))
    change z • d.compactFrobenius (v + w) k =
      z • d.compactFrobenius v k + z • d.compactFrobenius w k
    rw [map_add, Pi.add_apply, smul_add])
  map_smul' c v := Subtype.ext (funext fun g => by
    let k := P.coverCompactCoordinate p hp hP g
    let a := P.coverSplitCoordinate p hp hP g
    let z := Complex.exp (-(ξ a + (P.rho a : ℂ)))
    change z • d.compactFrobenius (c • v) k = c • (z • d.compactFrobenius v k)
    rw [map_smul, Pi.smul_apply, smul_comm])

theorem frobeniusSectionAt_apply (ξ : P.ComplexDual) (v : V) (g : E) :
    (d.frobeniusSectionAt ν μ hP ξ v).val g =
      Complex.exp (-(ξ (P.coverSplitCoordinate p hp hP g) + (P.rho (P.coverSplitCoordinate p hp hP g) : ℂ))) •
        d.compactFrobenius v (P.coverCompactCoordinate p hp hP g) := rfl

theorem frobeniusSectionAt_compact (ξ : P.ComplexDual) (v : V) (k : Kcov) :
    (d.frobeniusSectionAt ν μ hP ξ v).val k = d.compactFrobenius v k := by
  simp only [frobeniusSectionAt_apply, P.coverSplitCoordinate_compact p hp hP,
    P.coverCompactCoordinate_compact p hp hP, map_zero, Complex.ofReal_zero,
    add_zero, neg_zero, Complex.exp_zero, one_smul]

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
