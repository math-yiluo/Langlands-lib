import Langlands.HarmonicAnalysis.Distribution.QuadraticActionsOnSummand
import Langlands.Representation.Archimedean.OpenNilpotentDistributionInjectivity
import Langlands.Representation.Archimedean.ReductiveNilpotentEulerAnnihilation

/-!
# Nilpotent polynomial injectivity with central parameters

Use the quadratic actions of the derived ideal and the local annihilator for
Euler dilation with the center held fixed.
-/

noncomputable section

open LieAlgebra Module Polynomial Set TopologicalSpace
open scoped ContDiff Distributions Manifold
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing

section Skew

variable {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup S] [Module ℝ S] [Fintype ι] {Ω : Opens E}

local notation "Tests" => 𝓓(Ω, ℝ)
local notation "TestOperators" => (Tests →L[ℝ] Tests)
local notation "Distr" => 𝓓'(Ω, ℂ)
local notation "D[" v "]" => directionalDerivativeOnTests (Ω := Ω) v
local notation "M[" l "]" => linearMultiplierOnTests (Ω := Ω) l

omit [FiniteDimensional ℝ E] in
private theorem lie_sum_weighted_squares_eq_zero (T : TestOperators) (X : ι → TestOperators)
    (w : ι → ℝ) (a : ι → ι → ℝ)
    (hT : ∀ i, ⁅T, X i⁆ = ∑ j, a i j • X j)
    (ha : ∀ i j, w i * a i j = -(w j * a j i)) :
    ⁅T, ∑ i, w i • X i ^ 2⁆ = 0 := by
  have hmul (x y : TestOperators) : ⁅T, x * y⁆ = ⁅T, x⁆ * y + x * ⁅T, y⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  simp_rw [lie_sum, lie_smul, pow_two, hmul, hT, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum, smul_smul]
  let C := ∑ i, ∑ j, (w i * a i j) • (X j * X i + X i * X j)
  change C = 0
  have hC : C = -C := by
    dsimp only [C]
    simp only [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [ha i j, neg_smul, add_comm]
  have hz : (2 : ℝ) • C = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact hC.symm
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

omit [Fintype ι] in
private theorem weighted_coord_skew (b : Basis ι ℝ S) (B : LinearMap.BilinForm ℝ S)
    (hB : B.IsSymm) (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0)
    (L : End ℝ S) (hL : ∀ x y, B (L x) y = -B x (L y)) :
    ∀ i j, B (b i) (b i) * b.coord i (L (b j)) =
      -(B (b j) (b j) * b.coord j (L (b i))) := by
  classical
  have h (i : ι) : B (b i) = B (b i) (b i) • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hb i j hij, Basis.coord_apply, Basis.repr_self, Ne.symm hij]
  intro i j
  have hh := hL (b j) (b i)
  rw [hB.eq (L (b j)) (b i), h i, h j] at hh
  exact hh

private theorem summandCoordinate_comp_eq_sum (p : E →ₗ[ℝ] S) (b : Basis ι ℝ S)
    (A : E →L[ℝ] E) (L : End ℝ S) (h : ∀ x, p (A x) = L (p x)) (i : ι) :
    (summandCoordinate p b i).comp A =
      ∑ j, b.coord i (L (b j)) • summandCoordinate p b j := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul]
  change b.coord i (p (A x)) = ∑ j, b.coord i (L (b j)) * b.coord j (p x)
  rw [h]
  have hs := congrArg (fun y => b.coord i (L y)) (b.sum_repr (p x)).symm
  simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm] using hs

private theorem commute_summandQuadraticRaising_linearField (p : E →ₗ[ℝ] S) (b : Basis ι ℝ S)
    (B : LinearMap.BilinForm ℝ S) (hB : B.IsSymm)
    (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0)
    (A : E →L[ℝ] E) (L : End ℝ S) (h : ∀ x, p (A x) = L (p x))
    (hL : ∀ x y, B (L x) y = -B x (L y)) :
    Commute (summandQuadraticRaising (Ω := Ω) p b (fun i => B (b i) (b i)))
      (linearFieldDistributionAction A) := by
  let T := vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn
  let X (i : ι) := M[summandCoordinate p b i]
  let w (i : ι) := B (b i) (b i)
  let a (i j : ι) := -b.coord i (L (b j))
  have hzero : ⁅T, summandQuadraticMultiplierOnTests (Ω := Ω) p b w⁆ = 0 := by
    change ⁅T, ∑ i, w i • X i ^ 2⁆ = 0
    apply lie_sum_weighted_squares_eq_zero T X w a
    · intro i
      dsimp only [T, X]
      rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_linearMultiplierOnTests,
        sub_sub_cancel_left, summandCoordinate_comp_eq_sum p b A L h,
        map_sum, ← Finset.sum_neg_distrib]
      simp only [map_smul, a, neg_smul]
    · intro i j
      dsimp only [a, w]
      rw [mul_neg, mul_neg, neg_neg, weighted_coord_skew b B hB hb L hL, neg_neg]
  have hscaled : ⁅T, (-1 / 4 : ℝ) • summandQuadraticMultiplierOnTests (Ω := Ω) p b w⁆ = 0 := by
    rw [lie_smul, hzero, smul_zero]
  have ht := congrArg distributionTestAction hscaled
  rw [distributionTestAction_lie, map_zero] at ht
  exact sub_eq_zero.mp ht

private theorem commute_summandQuadraticLowering_linearField (i : S →ₗ[ℝ] E) (b : Basis ι ℝ S)
    (B : LinearMap.BilinForm ℝ S) (hB : B.IsSymm) (hb : ∀ i j, i ≠ j → B (b i) (b j) = 0)
    (hn : ∀ j, B (b j) (b j) ≠ 0)
    (A : E →L[ℝ] E) (L : End ℝ S) (h : ∀ x, A (i x) = i (L x))
    (hL : ∀ x y, B (L x) y = -B x (L y)) :
    Commute (summandQuadraticLowering (Ω := Ω) i b (fun j => B (b j) (b j)))
      (linearFieldDistributionAction A) := by
  let T := vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn
  let X (j : ι) := D[i (b j)]
  let w (j : ι) := B (b j) (b j)
  let a (j k : ι) := b.coord k (L (b j))
  have hzero : ⁅T, summandQuadraticDifferentialOnTests (Ω := Ω) i b w⁆ = 0 := by
    change ⁅T, ∑ j, (w j)⁻¹ • X j ^ 2⁆ = 0
    apply lie_sum_weighted_squares_eq_zero T X (fun j => (w j)⁻¹) a
    · intro j
      dsimp only [T, X]
      rw [Ring.lie_def, vectorFieldDivergenceTest_linear_mul_directionalDerivativeOnTests,
        add_sub_cancel_left, h]
      have hs := congrArg (fun y => directionalDerivativeOnTests (Ω := Ω) (i y))
        (b.sum_repr (L (b j))).symm
      simpa only [map_sum, map_smul, a, Basis.coord_apply] using hs
    · intro j k
      have hs := weighted_coord_skew b B hB hb L hL k j
      change (w j)⁻¹ * b.coord k (L (b j)) = -((w k)⁻¹ * b.coord j (L (b k)))
      field_simp [show w j ≠ 0 from hn j, show w k ≠ 0 from hn k]
      simpa only [mul_comm, neg_mul] using hs
  have ht := congrArg distributionTestAction hzero
  rw [distributionTestAction_lie, map_zero] at ht
  exact sub_eq_zero.mp ht

end Skew

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {A : Opens E} {ι : Type*} [Fintype ι]

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔰" => derivedSeries ℝ 𝔤 1
local notation "DerivedModel" => groupDerivedModel (G := G) I
local notation "Distr" => 𝓓'(A, ℂ)
local notation "κ" => killingForm ℝ 𝔰

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable [LieAlgebra.IsKilling ℝ
  (GroupLieAlgebra I G ⧸ LieAlgebra.center ℝ (GroupLieAlgebra I G))]

local notation "inclD" => LieHom.toLinearMap (LieIdeal.incl 𝔰)
local notation "projD" => LieHom.toLinearMap (derivedPart (K := ℝ) (L := 𝔤))

/-- The transpose of the quadratic derivatives in the included basis directions,
weighted by the reciprocals of the diagonal Killing entries. In an orthogonal
basis with nonzero entries this is the inverse Killing-form differential action. -/
def derivedKillingLoweringDistributionAction (b : Basis ι ℝ 𝔰) : End ℂ Distr :=
  summandQuadraticLowering inclD b (fun j => κ (b j) (b j))

/-- The transpose of multiplication by minus a quarter of the quadratic form
with the supplied basis's diagonal Killing entries. An orthogonal basis gives
the derived Killing quadratic form. -/
def derivedKillingRaisingDistributionAction (b : Basis ι ℝ 𝔰) : End ℂ Distr :=
  summandQuadraticRaising projD b (fun j => κ (b j) (b j))

omit [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E] [Fintype ι]
  [LieAlgebra.IsKilling ℝ
    (GroupLieAlgebra I G ⧸ LieAlgebra.center ℝ (GroupLieAlgebra I G))] in
private theorem derivedKillingWeight_ne_zero [LieAlgebra.IsKilling ℝ ↥𝔰]
    (b : Basis ι ℝ 𝔰) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0) (i : ι) :
    κ (b i) (b i) ≠ 0 := by
  intro hi
  have hz : κ (b i) = 0 := by
    apply b.ext
    intro j
    change κ (b i) (b j) = 0
    rcases eq_or_ne i j with rfl | hij
    · exact hi
    · exact hb i j hij
  exact b.ne_zero i ((LieAlgebra.IsKilling.killingForm_nondegenerate ℝ 𝔰).1 _ fun y =>
    LinearMap.congr_fun hz y)

omit [T2Space G] in
private theorem continuousLieAdjoint_eq_derived (z x : E) :
    continuousLieAdjoint (G := G) I z x =
      inclD (LieAlgebra.ad ℝ 𝔰 (projD z) (projD x)) := by
  rw [continuousLieAdjoint_apply]
  exact LinearMap.congr_fun (ad_eq_comp_derivedPart (K := ℝ) (L := 𝔤) z) x

omit [I.Boundaryless] [T2Space G] in
private theorem derivedProjection_comp_inclusion : LinearMap.comp projD inclD = 1 := by
  apply LinearMap.ext
  intro x
  exact derivedPart_coe (K := ℝ) (L := 𝔤) x

omit [T2Space G] in
private theorem commute_derivedKillingRaising_adjoint (b : Basis ι ℝ 𝔰)
    (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0) (z : E) :
    Commute (derivedKillingRaisingDistributionAction (G := G) (A := A) I b)
      (linearFieldDistributionAction (continuousLieAdjoint (G := G) I z)) := by
  let L := LieAlgebra.ad ℝ 𝔰 (projD z)
  have hB : (κ).IsSymm := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℝ 𝔰 𝔰)
  apply commute_summandQuadraticRaising_linearField (E := E) projD b κ hB hb _ L
  · intro x
    rw [continuousLieAdjoint_eq_derived I z x]
    exact derivedPart_coe (K := ℝ) (L := 𝔤) _
  · exact LieModule.traceForm_apply_lie_apply' ℝ 𝔰 𝔰 (projD z)

omit [T2Space G] in
private theorem commute_derivedKillingLowering_adjoint [LieAlgebra.IsKilling ℝ ↥𝔰]
    (b : Basis ι ℝ 𝔰) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0) (z : E) :
    Commute (derivedKillingLoweringDistributionAction (G := G) (A := A) I b)
      (linearFieldDistributionAction (continuousLieAdjoint (G := G) I z)) := by
  let L := LieAlgebra.ad ℝ 𝔰 (projD z)
  have hB : (κ).IsSymm := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℝ 𝔰 𝔰)
  apply commute_summandQuadraticLowering_linearField (E := E) inclD b κ hB hb
    (derivedKillingWeight_ne_zero I b hb) _ L
  · intro x
    exact (continuousLieAdjoint_eq_derived (G := G) I z (inclD x)).trans
      (congrArg (fun y => inclD (L y)) (derivedPart_coe (K := ℝ) (L := 𝔤) x))
  · exact LieModule.traceForm_apply_lie_apply' ℝ 𝔰 𝔰 (projD z)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem restrictScalars_aeval_map (T : End ℂ Distr) (p : ℝ[X]) (D : Distr) :
    aeval T (p.map Complex.ofRealHom) D = aeval (T.restrictScalars ℝ) p D := by
  let ρ : End ℂ Distr →ₐ[ℝ] End ℝ Distr :=
    { toFun := LinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  rw [show T.restrictScalars ℝ = ρ T from rfl, aeval_algHom_apply ρ T p]
  change aeval T (p.map Complex.ofRealHom) D = (aeval T p) D
  rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ ℂ (End ℂ Distr)).symm]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- On an open domain of a reductive Lie algebra with nonzero derived ideal, an invariant distribution with nilpotent support is annihilated
by a nonzero polynomial in a perturbed lowering action only if it is zero.
The perturbation preserves infinitesimal invariance and vanishing and
commutes with Euler differentiation. -/
theorem nilpotentDistribution_eq_zero_of_derivedKillingPolynomialOn
    [Nontrivial (groupDerivedModel (G := G) I)] [LieAlgebra.IsKilling ℝ ↥𝔰]
    (b : Basis ι ℝ 𝔰) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0)
    (C : End ℂ Distr)
    (hC : Commute (derivedEulerDistributionAction (G := G) (A := A) I) C)
    (hCI : ∀ D ∈ lieAdjointInvariantDistributionsOn (G := G) I A,
      C D ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
    (hCV : ∀ (D : Distr) (s : Set E), Distribution.IsVanishingOn D s →
      Distribution.IsVanishingOn (C D) s)
    (D : Distr) (hD : D ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
    (hN : ∀ x ∈ Distribution.dsupport D ∩ (A : Set E), IsNilpotent (LieAlgebra.ad ℝ 𝔤 x))
    {p : ℂ[X]} (hp : p ≠ 0)
    (hPoly : aeval (derivedKillingLoweringDistributionAction (G := G) (A := A) I b + C)
      p D = 0) :
    D = 0 := by
  apply eq_zero_of_local_nilpotentRank_vanishing (G := G) I D hN
  intro x hxA hx hV
  obtain ⟨B, hxB, _, hann⟩ := exists_local_derivedNilpotentEulerAnnihilationOn (G := G) I hx hxA
  refine ⟨B, hxB, ?_⟩
  let k := finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range
  let U := invariantNilpotentRankDistributionsOn (G := G) I A k
  let N := distributionVanishingSubmodule (Ω := A) (B : Set E)
  let T := derivedEulerDistributionAction (G := G) (A := A) I
  let w (i : ι) := κ (b i) (b i)
  let R := derivedKillingRaisingDistributionAction (G := G) (A := A) I b
  let F := derivedKillingLoweringDistributionAction (G := G) (A := A) I b
  let a : ℂ := (((finrank ℝ 𝔰 : ℝ) / 2) : ℝ)
  have hw (j : ι) : w j ≠ 0 := derivedKillingWeight_ne_zero I b hb j
  let Z (z : E) := continuousLieAdjoint (G := G) I z
  have hInv (Q : End ℂ Distr) (hQ : ∀ z, Commute Q (linearFieldDistributionAction (Z z))) :
      ∀ d ∈ lieAdjointInvariantDistributionsOn (G := G) I A,
        Q d ∈ lieAdjointInvariantDistributionsOn (G := G) I A := by
    intro d hd
    rw [mem_lieAdjointInvariantDistributionsOn_iff] at hd ⊢
    intro z
    have heq : Q (linearFieldDistributionAction (Z z) d) =
        linearFieldDistributionAction (Z z) (Q d) := LinearMap.congr_fun (hQ z).eq d
    rw [← heq, hd z, map_zero]
  have hpres (Q : End ℂ Distr)
      (hQI : ∀ d ∈ lieAdjointInvariantDistributionsOn (G := G) I A,
        Q d ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
      (hQV : ∀ (d : Distr) (s : Set E),
        Distribution.IsVanishingOn d s → Distribution.IsVanishingOn (Q d) s) :
      Q ∈ submodulePairStabilizer U N :=
    (mem_submodulePairStabilizer_iff U N Q).mpr
      ⟨fun d hd => ⟨hQI d hd.1, hQV d _ hd.2⟩, fun d hd => hQV d _ hd⟩
  let r : submodulePairStabilizer U N :=
    ⟨R, hpres R (hInv R fun z => commute_derivedKillingRaising_adjoint I b hb z)
      (fun _ _ => isVanishingOn_summandQuadraticRaising (E := E) projD b w)⟩
  let f : submodulePairStabilizer U N :=
    ⟨F, hpres F
      (hInv F fun z => commute_derivedKillingLowering_adjoint I b hb z)
      (fun _ _ => isVanishingOn_summandQuadraticLowering (E := E) inclD b w)⟩
  let t : submodulePairStabilizer U N :=
    ⟨T, hpres T (fun _ hd => derivedEuler_mem_lieAdjointInvariantDistributionsOn I hd)
      (fun d _ => isVanishingOn_linearFieldDistributionAction (derivedEulerField (G := G) I) d)⟩
  let c : submodulePairStabilizer U N := ⟨C, hpres C hCI hCV⟩
  have hsplit := derivedProjection_comp_inclusion (G := G) I
  have hfield : summandEulerField (E := E) inclD projD = derivedEulerField (G := G) I := by
    apply ContinuousLinearMap.ext
    intro x
    exact (derivedEulerField_apply (G := G) I x).symm
  have hH : T + a • 1 = shiftedSummandEuler (E := E) inclD projD := by
    rw [shiftedSummandEuler_eq, hfield]
    rfl
  have hrf : ⁅r, f⁆ = t + a • 1 := by
    apply Subtype.ext
    change ⁅R, F⁆ = T + a • 1
    rw [hH]
    exact summandQuadraticRaising_lie_lowering (E := E) inclD projD b w hsplit hw
  have hhr : ⁅t + a • 1, r⁆ = 2 • r := by
    apply Subtype.ext
    change ⁅T + a • 1, R⁆ = 2 • R
    rw [hH]
    exact shiftedSummandEuler_lie_raising (E := E) inclD projD b w hsplit
  have hhf : ⁅t + a • 1, f⁆ = -(2 • f) := by
    apply Subtype.ext
    change ⁅T + a • 1, F⁆ = -(2 • F)
    rw [hH]
    exact shiftedSummandEuler_lie_lowering (E := E) inclD projD b w hsplit
  have hc : Commute (t + a • 1) c := by
    apply Subtype.ext
    change Commute (T + a • 1) C
    exact hC.add_left ((Commute.one_left C).smul_left a)
  have hinj := injective_aeval_subquotient_lowering_add t r f c a hrf hhr hhf hc
    (fun d (hd : d ∈ U) => by
      obtain ⟨q, hq, hroot, hqd⟩ := hann d hd.1 hd.2
      refine ⟨q.map Complex.ofRealHom, hq.map _, ?_, ?_⟩
      · change Distribution.IsVanishingOn (aeval T (q.map Complex.ofRealHom) d) B
        rw [restrictScalars_aeval_map]
        exact hqd
      · intro z hz
        rw [eval_map] at hz
        have hlt := (hroot z hz).2
        change z.re < -(finrank ℝ 𝔰 : ℝ) / 2 at hlt
        simp only [Complex.add_re, a, Complex.ofReal_re]
        linarith) hp
  let d : U := ⟨D, ⟨hD, hV⟩⟩
  have hzero : aeval (subquotientEndomorphism U N (f + c)) p ((N.comap U.subtype).mkQ d) = 0 :=
    (subquotientEndomorphism_aeval_mkQ_eq_zero_iff U N (f + c) p d).mpr (by
      change aeval (F + C) p D ∈ N
      rw [show aeval (F + C) p D = 0 from hPoly]
      exact N.zero_mem)
  exact (Submodule.Quotient.mk_eq_zero (N.comap U.subtype)).mp
    (hinj (hzero.trans (map_zero _).symm))

end Langlands.Archimedean
