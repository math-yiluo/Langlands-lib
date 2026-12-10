import Langlands.Algebra.PolynomialNegativeSpectrum
import Langlands.Algebra.SubquotientEndomorphisms
import Langlands.HarmonicAnalysis.Distribution.SkewLinearQuadraticActions
import Langlands.HarmonicAnalysis.Distribution.SmoothDistributionLocality
import Langlands.Representation.Archimedean.OpenNilpotentEulerAnnihilation
import Mathlib.Order.Preorder.Finite

/-!
# Nilpotent polynomial injectivity on open Lie-algebra domains

The lowering argument is local. It applies to distributions on an open
subset of a nonzero Lie algebra with nondegenerate Killing form.
-/

noncomputable section

open Function Module Polynomial Set TopologicalSpace
open scoped ContDiff Distributions Manifold
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing

section Subquotient

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {U N : Submodule ℂ V}

/-- Local monic Cartan annihilators in a subquotient give injectivity of a
polynomial in the induced lowering operator plus a commuting perturbation. -/
theorem injective_aeval_subquotient_lowering_add
    (t e f c : submodulePairStabilizer U N) (a : ℂ)
    (hef : ⁅e, f⁆ = t + a • 1)
    (hhe : ⁅t + a • 1, e⁆ = 2 • e) (hhf : ⁅t + a • 1, f⁆ = -(2 • f))
    (hc : Commute (t + a • 1) c)
    (hann : ∀ v ∈ U, ∃ p : ℂ[X], p.Monic ∧ aeval (t : End ℂ V) p v ∈ N ∧
      ∀ z : ℂ, p.eval z = 0 → (z + a).re < 0)
    {q : ℂ[X]} (hq : q ≠ 0) :
    Injective (aeval (subquotientEndomorphism U N (f + c)) q) := by
  let Φ := subquotientEndomorphism U N
  let h := t + a • (1 : submodulePairStabilizer U N)
  have hshift : Φ h = Φ t + a • 1 := by
    change Φ (t + a • 1) = _
    rw [map_add, map_smul, map_one]
  have hH : HasLocallyFiniteNegativeSpectrum (Φ h) := by
    rw [hshift]
    apply hasLocallyFiniteNegativeSpectrum_add_smul_one_of_monic
    intro v
    obtain ⟨w, rfl⟩ := (N.comap U.subtype).mkQ_surjective v
    obtain ⟨p, hp, hpw, hroot⟩ := hann w w.2
    exact ⟨p, hp, (subquotientEndomorphism_aeval_mkQ_eq_zero_iff U N t p w).mpr hpw, hroot⟩
  change Injective (aeval (Φ (f + c)) q)
  rw [map_add]
  change ⁅e, f⁆ = h at hef
  change ⁅h, e⁆ = 2 • e at hhe
  change ⁅h, f⁆ = -(2 • f) at hhf
  apply injective_aeval_add_lowering_of_negativeCartan (H := Φ h) (e := Φ e)
  · simpa only [Ring.lie_def, map_sub, map_mul] using congrArg Φ hef
  · simpa only [Ring.lie_def, map_sub, map_mul, map_nsmul] using congrArg Φ hhe
  · simpa only [Ring.lie_def, map_sub, map_mul, map_neg, map_nsmul] using congrArg Φ hhf
  · exact hH
  · exact hc.map Φ
  · exact hq

end Subquotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {A : Opens E} {ι : Type*} [Fintype ι]

local notation "𝔤" => GroupLieAlgebra I G
local notation "κ" => killingForm ℝ 𝔤
local notation "Distr" => 𝓓'(A, ℂ)
local notation "RankSet" => adjointNilpotentRankSet (L := 𝔤)

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- Infinitesimally invariant distributions vanishing off the
nilpotent rank bound within the ambient open domain. -/
def invariantNilpotentRankDistributionsOn (A : Opens E) (r : ℕ) : Submodule ℂ 𝓓'(A, ℂ) :=
  lieAdjointInvariantDistributionsOn (G := G) I A ⊓ distributionVanishingSubmodule (RankSet r)ᶜ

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

omit [I.Boundaryless] [T2Space G] in
theorem eq_zero_of_local_nilpotentRank_vanishing (D : Distr)
    (hN : ∀ x ∈ Distribution.dsupport D ∩ (A : Set E), IsNilpotent (LieAlgebra.ad ℝ 𝔤 x))
    (hlocal : ∀ x ∈ A, IsNilpotent (LieAlgebra.ad ℝ 𝔤 x) →
      Distribution.IsVanishingOn D (RankSet (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range))ᶜ →
      ∃ B : Opens E, x ∈ B ∧ Distribution.IsVanishingOn D B) :
    D = 0 := by
  let S := Distribution.dsupport D ∩ (A : Set E)
  have hS : S = ∅ := by
    by_contra hn
    let rank (x : E) := finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range
    have hfin : (rank '' S).Finite := by
      apply (Set.finite_Iic (finrank ℝ E)).subset
      rintro _ ⟨y, _, rfl⟩
      exact (LieAlgebra.ad ℝ 𝔤 y).finrank_range_le
    obtain ⟨x, hx, hmax⟩ := Set.Finite.exists_maximalFor' rank S hfin
      (Set.nonempty_iff_ne_empty.mpr hn)
    have hsub : S ⊆ RankSet (rank x) := fun y hy =>
      ⟨hN y hy, (le_total (rank y) (rank x)).elim id (hmax hy)⟩
    have hV : Distribution.IsVanishingOn D (RankSet (rank x))ᶜ := by
      intro f hf
      apply smoothDistribution_isVanishingOn_compl_dsupport D
      intro y hy hyD
      exact hf hy (hsub ⟨hyD, f.tsupport_subset hy⟩)
    obtain ⟨B, hxB, hv⟩ := hlocal x hx.2 (hN x hx) hV
    exact Set.disjoint_left.mp (hv.disjoint_dsupport B.isOpen) hxB hx.1
  apply DFunLike.ext
  intro f
  change D f = 0
  apply smoothDistribution_isVanishingOn_compl_dsupport D
  intro y hy hyD
  have hyS : y ∈ S := ⟨hyD, f.tsupport_subset hy⟩
  rw [hS] at hyS
  exact hyS

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- On an open domain in a nonzero Lie algebra with nondegenerate Killing
form, an invariant distribution with nilpotent support is annihilated
by a nonzero polynomial in a perturbed lowering action only if it is zero.
The perturbation preserves infinitesimal invariance and vanishing and
commutes with Euler differentiation. -/
theorem nilpotentDistribution_eq_zero_of_quadraticPolynomialOn
    [Nontrivial E] [LieAlgebra.IsKilling ℝ 𝔤]
    (b : Basis ι ℝ E) (hb : ∀ i j, i ≠ j → κ (b i) (b j) = 0)
    (C : End ℂ Distr)
    (hC : Commute (eulerDistributionAction (Ω := A)) C)
    (hCI : ∀ D ∈ lieAdjointInvariantDistributionsOn (G := G) I A,
      C D ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
    (hCV : ∀ (D : Distr) (s : Set E), Distribution.IsVanishingOn D s →
      Distribution.IsVanishingOn (C D) s)
    (D : Distr) (hD : D ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
    (hN : ∀ x ∈ Distribution.dsupport D ∩ (A : Set E), IsNilpotent (LieAlgebra.ad ℝ 𝔤 x))
    {p : ℂ[X]} (hp : p ≠ 0)
    (hPoly : aeval (quadraticLoweringDistributionAction (Ω := A) b (fun i => κ (b i) (b i)) + C)
      p D = 0) :
    D = 0 := by
  apply eq_zero_of_local_nilpotentRank_vanishing (G := G) I D hN
  intro x hxA hx hV
  obtain ⟨B, hxB, _, hann⟩ := exists_local_nilpotentEulerAnnihilationOn (G := G) I hx hxA
  refine ⟨B, hxB, ?_⟩
  let k := finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range
  let U := invariantNilpotentRankDistributionsOn (G := G) I A k
  let N := distributionVanishingSubmodule (Ω := A) (B : Set E)
  let T := eulerDistributionAction (Ω := A)
  let w (i : ι) := κ (b i) (b i)
  let R := quadraticRaisingDistributionAction (Ω := A) b w
  let F := quadraticLoweringDistributionAction (Ω := A) b w
  let a : ℂ := (((finrank ℝ E : ℝ) / 2) : ℝ)
  have hκ : (κ).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℝ 𝔤 𝔤)
  have hw (i : ι) : w i ≠ 0 := by
    intro hn
    have hz : κ (b i) = 0 := by
      apply b.ext
      intro j
      change κ (b i) (b j) = 0
      rcases eq_or_ne i j with rfl | hij
      · exact hn
      · exact hb i j hij
    exact b.ne_zero i ((LieAlgebra.IsKilling.killingForm_nondegenerate ℝ 𝔤).1 _ fun y =>
      LinearMap.congr_fun hz y)
  let Z (z : E) := continuousLieAdjoint (G := G) I z
  have hskew (z u v : E) : κ (Z z u) v = -κ u (Z z v) := by
    dsimp only [Z]
    rw [continuousLieAdjoint_apply, continuousLieAdjoint_apply]
    exact LieModule.traceForm_apply_lie_apply' ℝ 𝔤 𝔤 z u v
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
    ⟨R, hpres R (hInv R fun z => commute_quadraticRaising_linearField b κ hκ hb (Z z) (hskew z))
      (fun _ _ => isVanishingOn_quadraticRaisingDistributionAction b w)⟩
  let f : submodulePairStabilizer U N :=
    ⟨F, hpres F
      (hInv F fun z => commute_quadraticLowering_linearField b κ hκ hb hw (Z z) (hskew z))
      (fun _ _ => isVanishingOn_quadraticLoweringDistributionAction b w)⟩
  let t : submodulePairStabilizer U N :=
    ⟨T, hpres T (fun _ hd => euler_mem_lieAdjointInvariantDistributionsOn I hd)
      (fun d _ => isVanishingOn_linearFieldDistributionAction (ContinuousLinearMap.id ℝ E) d)⟩
  let c : submodulePairStabilizer U N := ⟨C, hpres C hCI hCV⟩
  have hH : T + a • 1 = shiftedEulerDistributionAction := by
    rw [shiftedEulerDistributionAction_eq]
    rfl
  have hrf : ⁅r, f⁆ = t + a • 1 := by
    apply Subtype.ext
    change ⁅R, F⁆ = T + a • 1
    rw [hH]
    exact quadraticRaising_lie_lowering b w hw
  have hhr : ⁅t + a • 1, r⁆ = 2 • r := by
    apply Subtype.ext
    change ⁅T + a • 1, R⁆ = 2 • R
    rw [hH]
    exact shiftedEuler_lie_quadraticRaising b w
  have hhf : ⁅t + a • 1, f⁆ = -(2 • f) := by
    apply Subtype.ext
    change ⁅T + a • 1, F⁆ = -(2 • F)
    rw [hH]
    exact shiftedEuler_lie_quadraticLowering b w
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
