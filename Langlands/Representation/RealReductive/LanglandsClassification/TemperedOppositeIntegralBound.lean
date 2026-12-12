import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningReductionStatement
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.TemperedLpXiProof
import Langlands.Representation.RealReductive.SphericalXiInversion
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.Bridge.IsometricTransport

/-!
# Tempered bounds for scalar coefficients of normalized induction

For open-chamber Langlands data `(P, σ, ν)` on an inner-type group, the inducing
representation `σ` is unitary, admissible and satisfies the `Ξ`-bound on its
`K ∩ M`-finite coefficients. Consequently, for a smooth vector `F` of the normalized
induction whose values on `K` lie in a finite-dimensional space of `K ∩ M`-finite
vectors, `|⟪z, F(y)⟫|` is bounded by a multiple of
`exp (-(Re ν + ρ)(H_P(y))) Ξ_M(m_P(y))`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The `K ∩ M`-finite vectors of a representation of `M`. -/
abbrev leviFinite (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    Submodule ℂ σ.Space :=
  Langlands.Archimedean.kFiniteVectors
    (Langlands.Archimedean.linearRepresentation σ.action) P.zeroLevi.maximalCompact

theorem mem_leviFinite_iff (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (z : σ.Space) :
    z ∈ leviFinite P σ ↔
      Langlands.Analysis.IsOrbitFinite (σ.action.comp P.zeroLevi.maximalCompact.subtype) z :=
  Iff.rfl

/-- The real part `H ↦ Re ν(H)` of a complex linear form on `𝔞`. -/
def realPart (P : ParabolicPair R) (ν : P.ComplexDual) : Module.Dual ℝ P.splitPart :=
  Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν)

theorem realPart_apply (P : ParabolicPair R) (ν : P.ComplexDual) (H : P.splitPart) :
    realPart P ν H = (ν H).re :=
  rfl

/-- The majorant `y ↦ exp (-(η + ρ)(H_P(y))) Ξ_M(m_P(y))`, read off the chosen factor
`P.inducingPart y` of `y = k s`. -/
def majorant (P : ParabolicPair R) (d : P.zeroLevi.IwasawaCoordinates)
    (η : Module.Dual ℝ P.splitPart) (y : G) : ℝ :=
  Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi (P.inducingPart y))))) *
    RealReductiveGroup.sphericalXi d (P.zeroLeviPart (P.inducingLevi (P.inducingPart y)))

section InducingData

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

theorem zeroLevi_isInnerType' (hR : R.IsInnerType) : P.zeroLevi.IsInnerType :=
  P.zeroLevi_isInnerType_of_leviGroup (P.leviGroup_isInnerType adjointTorusCentralizerStatement hR)

theorem mem_zeroLevi_zeroGroup (m : P.zeroLeviSubgroup) : m ∈ P.zeroLevi.zeroGroup := by
  rw [P.zeroLevi_zeroGroup_eq_top]
  exact Subgroup.mem_top m

variable {P σ}

/-- The inducing representation of irreducible tempered data is unitary. -/
theorem isUnitary_of_tempered (hσ : IsIrreducibleTemperedInducingRepresentation P σ) :
    σ.IsUnitary := by
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  have : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨μ, _, hu, _⟩ := hσ.2
  intro m x y
  exact hu ⟨m, mem_zeroLevi_zeroGroup P m⟩ x y

/-- The inducing representation of irreducible tempered data on an inner-type group is
admissible for `K ∩ M`. -/
theorem isAdmissibleLC_of_tempered (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) :
    IsAdmissibleLC σ.toFrechet.action P.zeroLevi.maximalCompact := by
  have hM := zeroLevi_isInnerType' P hR
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  have : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨μ, _, hu, _⟩ := hσ.2
  have ha (a : P.zeroLevi.splitComponent) : (a : P.zeroLeviSubgroup) = 1 :=
    P.zeroLevi.eq_one_of_mem_zeroGroup_of_mem_splitComponent hM
      (mem_zeroLevi_zeroGroup P _) a.property
  refine isAdmissibleLC_of_isUnitaryOnZeroGroup P.zeroLevi hM σ hσ.1 hu 1 fun a x => ?_
  simp [ha a]

/-- The `Ξ`-bound for the `K ∩ M`-finite coefficients of the inducing representation. -/
theorem isTemperedXi_of_tempered (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) (d : P.zeroLevi.IwasawaCoordinates) :
    IsTemperedXi P.zeroLevi σ d := by
  have hM := zeroLevi_isInnerType' P hR
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  have : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨μ, hμ, ht⟩ := hσ.2
  have hadm : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact :=
    (HilbertRepresentation.isAdmissibleLC_iff σ _).mp (isAdmissibleLC_of_tempered hR hσ)
  exact (temperedLpXi 𝔸 P.zeroLeviSubgroup P.zeroLevi hM μ hμ d σ hσ.1 hadm).mp ht

/-- A finite-dimensional space of `K ∩ M`-finite vectors has a uniform `Ξ`-bound for its
coefficients against a fixed `K ∩ M`-finite vector. -/
theorem exists_xi_bound (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) (d : P.zeroLevi.IwasawaCoordinates)
    {z : σ.Space} (hz : z ∈ leviFinite P σ) (W : Submodule ℂ σ.Space) [FiniteDimensional ℂ W]
    (hW : W ≤ leviFinite P σ) :
    ∃ C : ℝ, ∀ w ∈ W, ∀ m : P.zeroLeviSubgroup,
      ‖⟪z, σ.action m w⟫_ℂ‖ ≤ C * ‖w‖ * RealReductiveGroup.sphericalXi d m := by
  have hT := (isTemperedXi_of_tempered hR hσ d).2
  let b := Module.finBasis ℂ W
  have hC : ∀ i, ∃ C : ℝ, ∀ g : P.zeroLevi.zeroGroup,
      ‖⟪z, σ.action (g : P.zeroLeviSubgroup) (b i : σ.Space)⟫_ℂ‖ ≤
        C * RealReductiveGroup.sphericalXi d (g : P.zeroLeviSubgroup) :=
    fun i => hT z hz (b i) (hW (b i).2)
  choose C hC using hC
  let L : Fin (Module.finrank ℂ W) → (W →L[ℂ] ℂ) := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨∑ i, ‖L i‖ * C i, fun w hw m => ?_⟩
  have hXi : 0 ≤ RealReductiveGroup.sphericalXi d m := (RealReductiveGroup.sphericalXi_pos d m).le
  have hsum : (w : σ.Space) = ∑ i, b.repr ⟨w, hw⟩ i • (b i : σ.Space) := by
    have h := b.sum_repr ⟨w, hw⟩
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h'
    simpa using h'.symm
  conv_lhs => rw [hsum]
  rw [map_sum, inner_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, inner_smul_right, norm_mul]
  have h1 : ‖b.repr ⟨w, hw⟩ i‖ ≤ ‖L i‖ * ‖w‖ := by
    have := (L i).le_opNorm ⟨w, hw⟩
    simpa [L] using this
  have h2 := hC i ⟨m, mem_zeroLevi_zeroGroup P m⟩
  calc ‖b.repr ⟨w, hw⟩ i‖ * ‖⟪z, σ.action m (b i : σ.Space)⟫_ℂ‖
      ≤ (‖L i‖ * ‖w‖) * (C i * RealReductiveGroup.sphericalXi d m) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖L i‖ * C i * ‖w‖ * RealReductiveGroup.sphericalXi d m := by ring

end InducingData

section Majorant

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- **The tempered bound.** If the values on `K` of a smooth vector `F` lie in a
finite-dimensional space of `K ∩ M`-finite vectors, then `|⟪z, F(y)⟫|` is at most a multiple
of `exp (-(Re ν + ρ)(H_P(y))) Ξ_M(m_P(y))`. -/
theorem exists_norm_inner_le_majorant (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) (d : P.zeroLevi.IwasawaCoordinates)
    {z : σ.Space} (hz : z ∈ leviFinite P σ) (W : Submodule ℂ σ.Space) [FiniteDimensional ℂ W]
    (hW : W ≤ leviFinite P σ) {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν)
    (hFW : ∀ k : R.maximalCompact, F k ∈ W) :
    ∃ C : ℝ, ∀ y : G, ‖⟪z, F y⟫_ℂ‖ ≤ C * majorant P d (realPart P ν) y := by
  obtain ⟨C, hC⟩ := exists_xi_bound hR hσ d hz W hW
  have hFc := ParabolicPair.continuous_of_mem_normalizedInductionSmooth hF
  obtain ⟨B, hB⟩ := R.isMaximalCompact.1.exists_bound_of_continuousOn hFc.norm.continuousOn
  have hM := zeroLevi_isInnerType' P hR
  refine ⟨max C 0 * B, fun y => ?_⟩
  set k := P.compactPart y
  set s := P.inducingPart y
  have hy : y = (k : G) * s := (P.compactPart_mul_inducingPart y).symm
  have hFy : F y = P.inducingRep σ ν s⁻¹ (F k) := by
    rw [hy]
    exact P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν hF (k : G) s
  set z₀ := P.inducingLevi s
  have hH : P.splitCoord (P.inducingLevi s⁻¹) = -P.splitCoord z₀ := by
    rw [map_inv, P.splitCoord_inv]
  have hm : P.zeroLeviPart (P.inducingLevi s⁻¹) = (P.zeroLeviPart z₀)⁻¹ := by
    rw [map_inv, map_inv]
  rw [hFy, ParabolicPair.inducingRep_apply, hH, hm, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, norm_mul,
    Complex.norm_exp]
  have hk : ‖F k‖ ≤ B := by
    have := hB (k : G) k.2
    simpa using this
  have hXi := hC (F k) (hFW k) (P.zeroLeviPart z₀)⁻¹
  rw [RealReductiveGroup.sphericalXi_inversion hM d] at hXi
  have hre : (ν (-P.splitCoord z₀) + ((P.rho (-P.splitCoord z₀) : ℝ) : ℂ)).re =
      -((realPart P ν + P.rho) (P.splitCoord z₀)) := by
    simp [realPart_apply, map_neg]
    ring
  rw [hre]
  have hXi0 : 0 ≤ RealReductiveGroup.sphericalXi d (P.zeroLeviPart z₀) :=
    (RealReductiveGroup.sphericalXi_pos d _).le
  have hCB : max C 0 * ‖F k‖ ≤ max C 0 * B := mul_le_mul_of_nonneg_left hk (le_max_right _ _)
  have hXi' : ‖⟪z, σ.action (P.zeroLeviPart z₀)⁻¹ (F k)⟫_ℂ‖ ≤
      max C 0 * ‖F k‖ * RealReductiveGroup.sphericalXi d (P.zeroLeviPart z₀) :=
    hXi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hXi0)
  calc Real.exp (-((realPart P ν + P.rho) (P.splitCoord z₀))) *
        ‖⟪z, σ.action (P.zeroLeviPart z₀)⁻¹ (F k)⟫_ℂ‖
      ≤ Real.exp (-((realPart P ν + P.rho) (P.splitCoord z₀))) *
          (max C 0 * ‖F k‖ * RealReductiveGroup.sphericalXi d (P.zeroLeviPart z₀)) :=
        mul_le_mul_of_nonneg_left hXi' (Real.exp_pos _).le
    _ ≤ Real.exp (-((realPart P ν + P.rho) (P.splitCoord z₀))) *
          (max C 0 * B * RealReductiveGroup.sphericalXi d (P.zeroLeviPart z₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCB hXi0) (Real.exp_pos _).le
    _ = max C 0 * B * majorant P d (realPart P ν) y := by
        simp only [majorant]
        ring

end Majorant

end Langlands.RealReductive.TemperedOpposite
