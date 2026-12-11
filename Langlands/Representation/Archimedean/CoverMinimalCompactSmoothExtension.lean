import Langlands.Representation.Archimedean.CoverCompactProductCoordinates
import Langlands.Representation.Archimedean.CoverCompactSmoothness
import Langlands.Representation.Archimedean.CoverInducedCompactSeminormTopology
import Langlands.Representation.Archimedean.CoverInductionParameter

/-! # Extension of smooth compact sections for a minimal parabolic -/

set_option autoImplicit false

noncomputable section

open Filter Function Multiplicative
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.RealReductive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "K" => R.coverMaximalCompact p
local notation "J" => 𝓘(ℝ, R.compactLieAlgebra)
local notation "γ" => R.compactOneParameter p

private theorem contMDiff_coverCompactOneParameterProduct (hp : IsFiniteCentralCover p)
    {d : ℕ} (X : Fin d → R.realKAlgebra) :
    letI := R.coverCompactChartedSpace p hp
    ContMDiff 𝓘(ℝ, Fin d → ℝ) J ∞ (R.coverCompactOneParameterProduct p X) := by
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  let f (i : Fin d) (t : Fin d → ℝ) := γ (X i) (ofAdd (t i))
  have hf (i : Fin d) : ContMDiff 𝓘(ℝ, Fin d → ℝ) J ∞ (f i) :=
    (R.contMDiff_compactOneParameter p hp (X i)).comp
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.contMDiff
  have hprod (l : List (Fin d)) :
      ContMDiff 𝓘(ℝ, Fin d → ℝ) J ∞ (fun t => (l.map fun i => f i t).prod) := by
    induction l with
    | nil => exact contMDiff_const
    | cons i l ih => exact (hf i).mul ih
  change ContMDiff 𝓘(ℝ, Fin d → ℝ) J ∞ (fun t => (List.ofFn fun i => f i t).prod)
  simpa only [List.finRange, List.map_ofFn, comp_def, id_eq] using hprod (List.finRange d)

variable (P : ParabolicPair R) (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

/-- Pulling a smooth compact function back through the compact coordinate
of a lifted minimal Iwasawa decomposition gives a smooth function. -/
theorem isSmoothAlong_comp_coverCompactCoordinate {u : K → V} (hu : IsSmoothAlong γ u) :
    IsSmoothAlong (R.coverOneParameter p) (u ∘ P.coverCompactCoordinate p hp hP) := by
  let := R.expChartedSpace
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  have hs := R.contMDiff_coverCompact_of_isSmoothAlong p hp hu
  obtain ⟨d, X, hcoord⟩ := P.exists_coverCompactCoordinate_localProduct p hp hP
  apply R.isSmoothAlong_of_locally_comp_cover p hp
  intro g
  obtain ⟨q, hq, _, he⟩ := hcoord g
  let k := P.coverCompactCoordinate p hp hP g
  refine ⟨fun x => u (k * R.coverCompactOneParameterProduct p X (q x)), ?_,
    he.mono (fun x hx => congrArg u hx)⟩
  exact hs.contMDiffAt.comp (p g)
    (contMDiffAt_const.mul ((contMDiff_coverCompactOneParameterProduct p hp X).contMDiffAt.comp
      (p g) hq))

variable (σ : P.coverM p →* (V →L[ℂ] V))

set_option backward.isDefEq.respectTransparency false in
/-- Extend a smooth covariant compact section by the normalized split
character for a minimal parabolic pair. -/
def extendMinimalCompactSmooth (ν : P.ComplexDual) :
    P.compactSmooth p σ →ₗ[ℂ] P.inducedSmooth p σ ν where
  toFun u :=
    let ℓ : P.ComplexDual := -(ν + ParabolicPair.ComplexDual.ofReal (P := P) P.rho)
    ⟨fun g => Complex.exp (ℓ (P.coverSplitCoordinate p hp hP g)) •
        u.val (P.coverCompactCoordinate p hp hP g), by
      refine ⟨(isSmoothAlong_coverSplitExp p P hp hP ℓ).smul
        (isSmoothAlong_comp_coverCompactCoordinate p P hp hP u.property.1), ?_⟩
      intro g m X n
      obtain ⟨hcompact, hsplit⟩ := P.coverKANCoordinates_mul p hp hP g m X n
      have hcov (k : K) :
          u.val (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
            σ m⁻¹ (u.val k) :=
        u.property.2 k (m : E) (P.coverM_le_coverMaximalCompact_of_minimal p hP m.property) m.property
      simp only [hcompact, hsplit, hcov, map_add, Complex.exp_add, map_smul, smul_smul]
      exact congrArg (fun z : ℂ => z • σ m⁻¹ (u.val (P.coverCompactCoordinate p hp hP g)))
        (mul_comm (Complex.exp (ℓ (P.coverSplitCoordinate p hp hP g))) (Complex.exp (ℓ X)))⟩
  map_add' u v := by
    apply Subtype.ext
    funext g
    exact smul_add _ _ _
  map_smul' c u := by
    apply Subtype.ext
    funext g
    exact smul_comm _ _ _

@[simp]
theorem inducedCompactRestriction_extendMinimalCompactSmooth
    (ν : P.ComplexDual) (u : P.compactSmooth p σ) :
    inducedCompactRestriction p P σ ν (extendMinimalCompactSmooth p P hp hP σ ν u) = u.val := by
  funext k
  change Complex.exp ((-(ν + ParabolicPair.ComplexDual.ofReal (P := P) P.rho) : P.ComplexDual)
    (P.coverSplitCoordinate p hp hP k)) • u.val (P.coverCompactCoordinate p hp hP k) = u.val k
  rw [P.coverSplitCoordinate_compact p hp hP, P.coverCompactCoordinate_compact p hp hP,
    map_zero, Complex.exp_zero, one_smul]

include hP in
/-- Every smooth covariant compact section is in the common induced
compact carrier for a minimal pair. -/
theorem surjective_inducedFamilyToCompactSmooth_of_minimal :
    Surjective (inducedFamilyToCompactSmooth p hp P σ) := by
  intro u
  exact ⟨⟨u.val, ⟨extendMinimalCompactSmooth p P hp hP σ 0 u,
    inducedCompactRestriction_extendMinimalCompactSmooth p P hp hP σ 0 u⟩⟩, Subtype.ext rfl⟩

end Langlands.Archimedean
