import Langlands.Global.AdelicBruhatSummandConstantTermFibreStatement
import Langlands.Global.AdelicBruhatCellConstantTerm
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicCuspidalTestAlgebra
import Langlands.Global.AdelicParabolicCuspidalVanishingReduction
import Langlands.Global.AdelicParabolicConstantTermAutomorphy
import Langlands.Global.AdelicInducingConstantTermCovariance
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # Constant terms of the Bruhat summands along a smaller parabolic (proof)

`bruhatSummandConstantTermFibre` proves `BruhatSummandConstantTermFibreStatement` (Lapid 2011,
§6, p.322) through the partial Eisenstein series `E_w` of `φ_λ` over the cosets
`P(F) γ ⊆ P(F) w⁻¹ Q(F)` of one double coset `Q(F) w P(F)`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Group.RelativeWeylIndexing StandardParabolicFamily EisensteinConstantTerm
  Langlands.Aubert.General.RationalPointFamily

set_option maxHeartbeats 1400000 in
/-- **Constant terms of the Bruhat summands along a smaller parabolic** (Lapid 2011, §6,
p.322). For `w : bQ.Index` let `E_w` be the partial Eisenstein series of `φ_λ` over the cosets
`P(F) γ` with `γ⁻¹ ∈ Q(F) w P(F)`. Its constant term along `Q` is `bQ.summand w φ λ`, and its
constant term along `R` is the sum of `bR.summand s φ λ` over the `s` with `R(F) s P(F) ⊆
Q(F) w P(F)`, which are the `s` in the Weyl double coset `W_Q w W_P`. Since `E_w` is continuous
and left invariant under `Q(F) ⊇ R(F)`, the constant term along `R` of its constant term along
`Q` is its constant term along `R`, and the constant term along `Q` is continuous and left
invariant under `Q(F)`, hence has integrable constant-term integrands along `R`. -/
theorem bruhatSummandConstantTermFibre : BruhatSummandConstantTermFibreStatement.{u} := by
  intro F _ _ G _ _ _ fam _ _ I Q R hRQ bQ bR K hKmin hKmax N d rho hsmooth hrho φ hφ
  classical
  have := fam.isClosedImmersion_p I
  have hKI : IsIwasawaCompact (fam.p I) K := by
    refine fam.isIwasawaCompact_of_le ?_ hKmin
    rw [← fam.indexOfSimpleRoots_simpleRootsOfIndex I, fam.indexOfSimpleRoots_le]
    exact Finset.empty_subset _
  obtain ⟨R₀, hR₀⟩ := eisensteinAbsoluteConvergence F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (fam.rootPresentation I)
    (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
    fam.connectedReductive (fam.isUnipotentRadical I) K hKI rho hsmooth
    (adelicDifferentialCommutator_of_smooth F G hsmooth) φ hKmax hrho
    (by simpa only [IsAutomorphicOn] using hφ)
  obtain ⟨nP, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive
    (fam.isCompatible I).parabolic
  refine ⟨R₀, fun lam hlam w => ?_⟩
  have hφc : Continuous φ := hφ.2.1.1
  have hφinv : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ := hφ.1
  -- absolute and locally uniform convergence at `λ`
  have hconv : ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      ∃ β : ParabolicRationalCosets F (fam.p I) → ℝ, Summable β ∧
        ∀ c, ∀ g ∈ C, ‖hKI.eisensteinTerm φ lam g c‖ ≤ β c := by
    intro C hC
    obtain ⟨β, hβ, hβd⟩ := hR₀ C hC nP e {e.symm lam} isCompact_singleton (by
      rintro s rfl
      simpa using hlam)
    exact ⟨β, hβ, fun c g hg => by simpa using hβd c g hg (e.symm lam) rfl⟩
  have hΦP := parameterTwist_rationalImage_mul hKI hφinv lam
  have hRQle : rationalImage F (fam.p R) ≤ rationalImage F (fam.p Q) :=
    rationalImage_le_of_range_le (fam.p R) (fam.p Q) ((fam.le_iff_range_le R Q).mp hRQ)
  -- the rational double coset `Q(F) w P(F)` and the partial series over it
  set D : Set (AdelicGroupPoints F G) := {z | ∃ a ∈ rationalImage F (fam.p Q),
    ∃ c ∈ rationalImage F (fam.p I), z = a * innerAdelicPoint F G (bQ.lift w).val * c}
    with hDdef
  set E := cellSeries (fam.p I) D (hKI.parameterTwist φ lam) with hEdef
  have hDQ : ∀ w', ∀ x ∈ rationalImage F (fam.p Q), ∀ y ∈ rationalImage F (fam.p I),
      (x * innerAdelicPoint F G (bQ.lift w').val * y ∈ D ↔ w' ∈ ({w} : Finset bQ.Index)) := by
    intro w' x hx y hy
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, c, hc, h⟩
      have hz : x * innerAdelicPoint F G (bQ.lift w').val * y ∈ rationalSubgroup F G :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (rationalImage_le_rationalSubgroup _ hx)
          ⟨_, (innerAdelicPoint_eq_rational F G _).symm⟩) (rationalImage_le_rationalSubgroup _ hy)
      obtain ⟨i, -, huniq⟩ := bQ.isDoubleCosetRepresentatives _ hz
      exact (huniq w' ⟨x, hx, y, hy, rfl⟩).trans (huniq w ⟨a, ha, c, hc, h⟩).symm
    · rintro rfl
      exact ⟨x, hx, y, hy, rfl⟩
  have hI' : rootSet fam.i fam.ν (fam.simpleRootsOfIndex I) = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hQ' : rootSet fam.i fam.ν (fam.simpleRootsOfIndex Q) = Q.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex Q)
  have hDR : ∀ s, ∀ x ∈ rationalImage F (fam.p R), ∀ y ∈ rationalImage F (fam.p I),
      (x * innerAdelicPoint F G (bR.lift s).val * y ∈ D ↔
        s ∈ Finset.univ.filter (fun s : bR.Index => s.val ∈
          doubleCoset bQ.system (fam.simpleRootsOfIndex Q) (fam.simpleRootsOfIndex I) w.val)) := by
    intro s x hx y hy
    have hgeo := exists_rationalImage_mul_iff_mem_doubleCoset fam bQ.system
      (fam.simpleRootsOfIndex I) (fam.simpleRootsOfIndex Q) I Q bQ.realizes hI' hQ'
      (bR.lift s) (bQ.lift w)
    rw [bQ.lift_spec, bR.lift_spec] at hgeo
    rw [Finset.mem_filter, ← hgeo]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, c, hc, h⟩
      refine ⟨x⁻¹ * a, (rationalImage F (fam.p Q)).mul_mem
        ((rationalImage F (fam.p Q)).inv_mem (hRQle hx)) ha, c * y⁻¹,
        (rationalImage F (fam.p I)).mul_mem hc ((rationalImage F (fam.p I)).inv_mem hy), ?_⟩
      rw [show x⁻¹ * a * innerAdelicPoint F G (bQ.lift w).val * (c * y⁻¹) =
        x⁻¹ * (a * innerAdelicPoint F G (bQ.lift w).val * c) * y⁻¹ by group, ← h]
      group
    · rintro ⟨a, ha, c, hc, h⟩
      exact ⟨x * a, (rationalImage F (fam.p Q)).mul_mem (hRQle hx) ha, c * y,
        (rationalImage F (fam.p I)).mul_mem hc hy, by rw [h]; group⟩
  -- the constant terms of the partial series along `Q` and `R`
  have hQE : fam.constantTerm Q E = bQ.summand hKmin w φ lam := by
    have h := bQ.constantTerm_cellSeries hKI hKmin hφc hφinv lam hconv D {w} hDQ
    rwa [Finset.sum_singleton] at h
  have hRE := bR.constantTerm_cellSeries hKI hKmin hφc hφinv lam hconv D _ hDR
  -- continuity and rational invariance of the partial series
  have hEc : Continuous E :=
    continuous_cellSeries (p := fam.p I) (hKI.continuous_parameterTwist hφc lam) D hconv
  have hEQ : IsLeftInvariantUnder F G (rationalImage F (fam.p Q)) E := fun δ hδ x =>
    cellSeries_mul_left bQ.isDoubleCosetRepresentatives hΦP
      (S := ((({w} : Finset bQ.Index)) : Set bQ.Index))
      (fun i x hx y hy => (hDQ i x hx y hy).trans Finset.mem_coe.symm) hδ x
  have hER : IsLeftInvariantUnder F G (rationalImage F (fam.p R)) E := fun δ hδ x =>
    hEQ δ (hRQle hδ) x
  obtain ⟨hCc, hCinv, -⟩ := inducingConstantTermCovariance (fam.p Q) (fam.iU Q)
    (fam.isUnipotentRadical Q) E hEc hEQ
  refine ⟨?_, ?_⟩
  · rw [← hQE]
    intro g
    exact integrable_subgroupConstantTermIntegrand (fam.iU R ≫ fam.p R)
      (fam.isUnipotentRadical R).1.smooth (fam.isUnipotentRadical R).1.connectedSpace
      (fam.isUnipotentRadical R).1.isUnipotent hCc
      (fun δ hδ x => hCinv δ (hRQle (rationalImage_comp_le (fam.iU R) (fam.p R) hδ)) x) g
  · rw [← hQE, fam.constantTerm_constantTerm_of_le_of_rationalParabolicInvariant hRQ hEc hER,
      hRE]

end Langlands.Global
