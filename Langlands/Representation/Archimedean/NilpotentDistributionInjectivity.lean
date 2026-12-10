import Langlands.Algebra.PolynomialNegativeSpectrum
import Langlands.Algebra.SubquotientEndomorphisms
import Langlands.HarmonicAnalysis.Distribution.SkewLinearQuadraticActions
import Langlands.HarmonicAnalysis.Distribution.SmoothDistributionLocality
import Langlands.Representation.Archimedean.NilpotentEulerAnnihilation
import Mathlib.Order.Preorder.Finite

/-!
# Polynomial injectivity on nilpotently supported distributions

On the Lie algebra of a real Lie group with nondegenerate Killing form,
infinitesimally invariant distributions supported in the adjoint
nilpotent cone have no nonzero polynomial torsion for the inverse
Killing-form differential operator.
-/

noncomputable section

open Function Module Polynomial Set TopologicalSpace
open scoped ContDiff Distributions Manifold
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ι : Type*} [Fintype ι]

local notation "𝔤" => GroupLieAlgebra I G
local notation "κ" => killingForm ℝ 𝔤
local notation "Full" => (⊤ : Opens E)
local notation "Distr" => 𝓓'(Full, ℂ)
local notation "RankSet" => adjointNilpotentRankSet (L := 𝔤)

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

attribute [local instance] LieRing.ofAssociativeRing

/-- Infinitesimally invariant distributions supported in the nilpotent
cone of adjoint rank at most `r`. -/
def invariantNilpotentRankDistributions (r : ℕ) : Submodule ℂ Distr :=
  lieAdjointInvariantDistributions (G := G) I ⊓ distributionVanishingSubmodule (RankSet r)ᶜ

omit [I.Boundaryless] [T2Space G] in
theorem mem_invariantNilpotentRankDistributions_iff (r : ℕ) (D : Distr) :
    D ∈ invariantNilpotentRankDistributions (G := G) I r ↔
      IsLieAdjointInvariantDistribution (G := G) I D ∧
      Distribution.IsVanishingOn D (RankSet r)ᶜ :=
  and_congr_left' (mem_lieAdjointInvariantDistributions_iff I D)

omit [CompleteSpace E] [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
private theorem adjointInvariant_of_commutes {T : End ℂ Distr}
    (hT : ∀ z : E, Commute T
      (linearFieldDistributionAction (Ω := Full) (continuousLieAdjoint (G := G) I z)))
    {D : Distr} (hD : IsLieAdjointInvariantDistribution (G := G) I D) :
    IsLieAdjointInvariantDistribution (G := G) I (T D) := by
  intro z
  let A := linearFieldDistributionAction (Ω := Full) (continuousLieAdjoint (G := G) I z)
  have h : T (A D) = A (T D) := LinearMap.congr_fun (hT z).eq D
  change A (T D) = 0
  rw [← h, show A D = 0 from hD z, map_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [Fintype ι] in
private theorem killingDiagonal_ne_zero [LieAlgebra.IsKilling ℝ 𝔤]
    (b : Basis ι ℝ E) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0) (i : ι) :
    κ (b i) (b i) ≠ 0 := by
  intro hzero
  have h : κ (b i) = 0 := by
    apply b.ext
    intro j
    change κ (b i) (b j) = 0
    rcases eq_or_ne i j with rfl | hij
    · exact hzero
    · exact hb i j hij
  exact b.ne_zero i ((LieAlgebra.IsKilling.killingForm_nondegenerate ℝ 𝔤).1 _ fun y =>
    LinearMap.congr_fun h y)

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem killing_continuousLieAdjoint_skew (z x y : E) :
    κ (continuousLieAdjoint (G := G) I z x) y =
      -κ x (continuousLieAdjoint (G := G) I z y) := by
  rw [continuousLieAdjoint_apply, continuousLieAdjoint_apply]
  exact LieModule.traceForm_apply_lie_apply' ℝ 𝔤 𝔤 z x y

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem aeval_map_complex_apply (T : End ℂ Distr) (q : ℝ[X]) (D : Distr) :
    aeval T (q.map Complex.ofRealHom) D = aeval (T.restrictScalars ℝ) q D := by
  let ρ : End ℂ Distr →ₐ[ℝ] End ℝ Distr :=
    { toFun := LinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  rw [show T.restrictScalars ℝ = ρ T from rfl, aeval_algHom_apply ρ T q]
  change aeval T (q.map Complex.ofRealHom) D = (aeval T q) D
  rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ ℂ (End ℂ Distr)).symm]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- A polynomial annihilator for the Killing-form lowering action forces
vanishing near each point at the top rank of the nilpotent support bound. -/
theorem isVanishingOn_near_nilpotent_rank_of_quadraticPolynomial
    [Nontrivial E] [LieAlgebra.IsKilling ℝ 𝔤]
    (b : Basis ι ℝ E) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0)
    {x : 𝔤} (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x)) (D : Distr)
    (hD : D ∈ invariantNilpotentRankDistributions (G := G) I
      (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range))
    {p : ℂ[X]} (hp : p ≠ 0)
    (hPoly : aeval (quadraticLoweringDistributionAction b (fun i => κ (b i) (b i))) p D = 0) :
    ∃ B : Opens E, x ∈ B ∧ Distribution.IsVanishingOn D B := by
  obtain ⟨B, hxB, hLocal⟩ := exists_local_nilpotentEulerAnnihilation I hx
  refine ⟨B, hxB, ?_⟩
  let k := finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range
  let U := invariantNilpotentRankDistributions (G := G) I k
  let N := distributionVanishingSubmodule (Ω := Full) (B : Set E)
  let P := N.comap U.subtype
  let Φ := subquotientEndomorphism U N
  let w (i : ι) : ℝ := κ (b i) (b i)
  let R := quadraticRaisingDistributionAction (Ω := Full) b w
  let F := quadraticLoweringDistributionAction (Ω := Full) b w
  let T := eulerDistributionAction (Ω := Full)
  let a : ℂ := (((finrank ℝ E : ℝ) / 2) : ℝ)
  have hw (i : ι) : w i ≠ 0 := killingDiagonal_ne_zero I b hb i
  have hκ : (κ).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℝ 𝔤 𝔤)
  have hpres (A : End ℂ Distr)
      (hi : ∀ D, IsLieAdjointInvariantDistribution (G := G) I D →
        IsLieAdjointInvariantDistribution (G := G) I (A D))
      (hv : ∀ (D : Distr) (s : Set E),
        Distribution.IsVanishingOn D s → Distribution.IsVanishingOn (A D) s) :
      A ∈ submodulePairStabilizer U N := by
    refine (mem_submodulePairStabilizer_iff U N A).mpr ⟨?_, fun d hd => hv d B hd⟩
    intro d hd
    have hmem := mem_invariantNilpotentRankDistributions_iff (G := G) I k d
    obtain ⟨hdI, hdV⟩ := hmem.mp hd
    exact (mem_invariantNilpotentRankDistributions_iff (G := G) I k (A d)).mpr
      ⟨hi d hdI, hv d _ hdV⟩
  let r : submodulePairStabilizer U N := ⟨R, hpres R
    (fun d hd => adjointInvariant_of_commutes (G := G) I (fun z =>
      commute_quadraticRaising_linearField b κ hκ hb (continuousLieAdjoint (G := G) I z)
        (killing_continuousLieAdjoint_skew (G := G) I z)) hd)
    (fun _ _ => isVanishingOn_quadraticRaisingDistributionAction b w)⟩
  let f : submodulePairStabilizer U N := ⟨F, hpres F
    (fun d hd => adjointInvariant_of_commutes (G := G) I (fun z =>
      commute_quadraticLowering_linearField b κ hκ hb hw (continuousLieAdjoint (G := G) I z)
        (killing_continuousLieAdjoint_skew (G := G) I z)) hd)
    (fun _ _ => isVanishingOn_quadraticLoweringDistributionAction b w)⟩
  let t : submodulePairStabilizer U N := ⟨T, hpres T (fun _ hd => hd.euler)
    (fun d _ => isVanishingOn_linearFieldDistributionAction (ContinuousLinearMap.id ℝ E) d)⟩
  let h := t + a • (1 : submodulePairStabilizer U N)
  have hh : (h : End ℂ Distr) = shiftedEulerDistributionAction := by
    rw [shiftedEulerDistributionAction_eq]
    rfl
  have hrf : r * f - f * r = h := by
    apply Subtype.ext
    change R * F - F * R = (h : End ℂ Distr)
    rw [hh]
    exact quadraticRaising_lie_lowering b w hw
  have hhr : h * r - r * h = 2 • r := by
    apply Subtype.ext
    change (h : End ℂ Distr) * R - R * (h : End ℂ Distr) = 2 • R
    rw [hh]
    exact shiftedEuler_lie_quadraticRaising b w
  have hhf : h * f - f * h = -(2 • f) := by
    apply Subtype.ext
    change (h : End ℂ Distr) * F - F * (h : End ℂ Distr) = -(2 • F)
    rw [hh]
    exact shiftedEuler_lie_quadraticLowering b w
  have hshift : Φ h = Φ t + a • (1 : End ℂ (U ⧸ P)) := by
    change Φ (t + a • 1) = _
    rw [map_add, map_smul, map_one]
  have hspec : HasLocallyFiniteNegativeSpectrum (Φ h) := by
    rw [hshift]
    apply hasLocallyFiniteNegativeSpectrum_add_smul_one_of_monic
    intro v
    obtain ⟨d, rfl⟩ := P.mkQ_surjective v
    obtain ⟨hdI, hdV⟩ :=
      (mem_invariantNilpotentRankDistributions_iff (G := G) I k (d : Distr)).mp d.2
    obtain ⟨q, hq, hroot, hqD⟩ := hLocal d hdI hdV
    refine ⟨q.map Complex.ofRealHom, hq.map _, ?_, ?_⟩
    · apply (subquotientEndomorphism_aeval_mkQ_eq_zero_iff U N t _ d).mpr
      change Distribution.IsVanishingOn (aeval T (q.map Complex.ofRealHom) d) B
      rw [aeval_map_complex_apply]
      exact hqD
    · intro z hz
      rw [eval_map] at hz
      have hzlt := (hroot z hz).2
      simp only [Complex.add_re, a, Complex.ofReal_re]
      linarith
  have hinj : Injective (aeval (Φ f) p) := by
    simpa only [add_zero] using injective_aeval_add_lowering_of_negativeCartan
      (show ⁅Φ r, Φ f⁆ = Φ h by
        simpa only [Ring.lie_def, map_sub, map_mul] using congrArg Φ hrf)
      (show ⁅Φ h, Φ r⁆ = 2 • Φ r by
        simpa only [Ring.lie_def, map_sub, map_mul, map_nsmul] using congrArg Φ hhr)
      (show ⁅Φ h, Φ f⁆ = -(2 • Φ f) by
        simpa only [Ring.lie_def, map_sub, map_mul, map_neg, map_nsmul] using congrArg Φ hhf)
      hspec (Commute.zero_right (Φ h)) hp
  let d : U := ⟨D, hD⟩
  have hzero : aeval (Φ f) p (P.mkQ d) = 0 :=
    (subquotientEndomorphism_aeval_mkQ_eq_zero_iff U N f p d).mpr (by
      change aeval F p D ∈ N
      rw [show aeval F p D = 0 from hPoly]
      exact N.zero_mem)
  have hd : P.mkQ d = 0 := hinj (hzero.trans (map_zero (aeval (Φ f) p)).symm)
  exact (Submodule.Quotient.mk_eq_zero P).mp hd

/-- A polynomial in the Killing-form differential operator is injective
on the infinitesimally invariant distributions with adjoint-nilpotent support. -/
theorem nilpotentDistribution_eq_zero_of_quadraticPolynomial
    [Nontrivial E] [LieAlgebra.IsKilling ℝ 𝔤]
    (b : Basis ι ℝ E) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0)
    (D : Distr) (hD : IsLieAdjointInvariantDistribution (G := G) I D)
    (hN : ∀ x ∈ Distribution.dsupport D, IsNilpotent (LieAlgebra.ad ℝ 𝔤 x))
    {p : ℂ[X]} (hp : p ≠ 0)
    (hPoly : aeval (quadraticLoweringDistributionAction b (fun i => κ (b i) (b i))) p D = 0) :
    D = 0 := by
  apply smoothDistribution_eq_zero_of_dsupport_eq_empty
  by_contra hne
  let rank (x : E) := finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range
  have hfin : (rank '' Distribution.dsupport D).Finite := by
    refine (Set.finite_Iic (finrank ℝ E)).subset ?_
    rintro _ ⟨x, _, rfl⟩
    exact (LieAlgebra.ad ℝ 𝔤 x).finrank_range_le
  obtain ⟨x, hx, hxmax⟩ := Set.Finite.exists_maximalFor' rank (Distribution.dsupport D)
    hfin (Set.nonempty_iff_ne_empty.mpr hne)
  have hxrank : Distribution.dsupport D ⊆ RankSet (rank x) := by
    intro y hy
    exact ⟨hN y hy, (le_total (rank y) (rank x)).elim id (hxmax hy)⟩
  have hV : Distribution.IsVanishingOn D (RankSet (rank x))ᶜ :=
    Distribution.IsVanishingOn.mono (compl_subset_compl.mpr hxrank)
      (smoothDistribution_isVanishingOn_compl_dsupport D)
  have hD' : D ∈ invariantNilpotentRankDistributions (G := G) I (rank x) :=
    (mem_invariantNilpotentRankDistributions_iff (G := G) I _ D).mpr ⟨hD, hV⟩
  obtain ⟨B, hxB, hv⟩ := isVanishingOn_near_nilpotent_rank_of_quadraticPolynomial
    I b hb (hN x hx) D hD' hp hPoly
  exact Set.disjoint_left.mp (hv.disjoint_dsupport B.isOpen) hxB hx

end Langlands.Archimedean
