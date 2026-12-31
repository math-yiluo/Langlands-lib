import Langlands.Representation.RealReductive.DiagonalUnitaryEstimate
import Langlands.Representation.RealReductive.VoganPrincipalTest
import Langlands.Representation.RealReductive.VoganCompactRegular

/-! # Testing principal series by two coroot directions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Zuckerman LieModule Filter _root_.Topology
open private VoganThetaParabolic.eventually_perturb from
  Langlands.Representation.RealReductive.VoganCompactRegular

section Coroot
variable {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q] [FiniteDimensional ℂ Q]
  {H : LieSubalgebra ℂ Q} (hH : IsSplitCartan H)

/-- A regular coroot direction refining the order given by the weight `δ`.
The perturbation takes place in the dual so that both directions remain
in the real span of the coroots. -/
theorem exists_regular_corootDirection (δ : Module.Dual ℂ H) :
    ∃ η : Module.Dual ℂ H, IsRealRegular H (corootDirection hH η) ∧
      ∀ χ : H → ℂ, LieModule.weightSpace Q χ ≠ ⊥ → (χ (corootDirection hH η)).re < 0 →
        (χ (corootDirection hH δ)).re ≤ 0 := by
  let := ReflectionRoot.finite hH
  let f (i : ReflectionRoot H) := Complex.reLm.comp
    ((Module.Dual.eval ℂ H i.coroot).restrictScalars ℝ)
  have hn (i : ReflectionRoot H) : ∃ ν ∈ (⊤ : Submodule ℝ (Module.Dual ℂ H)), f i ν ≠ 0 := by
    refine ⟨i.root, Submodule.mem_top, ?_⟩
    change (i.root i.coroot).re ≠ 0
    rw [i.two]
    norm_num
  obtain ⟨ν, -, hν⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists ⊤ f hn
  have hp : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), ∀ i : ReflectionRoot H,
      ((δ + (t : ℂ) • ν) i.coroot).re ≠ 0 ∧
      (0 < (δ i.coroot).re → 0 < ((δ + (t : ℂ) • ν) i.coroot).re) := by
    apply eventually_all.mpr
    intro i
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul] using
      VoganThetaParabolic.eventually_perturb (δ i.coroot).re (ν i.coroot).re (hν i)
  obtain ⟨t, ht⟩ := hp.exists
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  refine ⟨δ + (t : ℂ) • ν, ?_, ?_⟩
  · rw [B.isRealRegular_iff]
    intro a ha
    obtain ⟨i, hi⟩ := exists_reflectionRoot B hH a ha
    rw [← hi, root_corootDirection_re]
    exact div_ne_zero (mul_ne_zero (ht i).1 (corootNormSq_root_pos hH i).ne') two_ne_zero
  · intro χ hχ hneg
    obtain ⟨a, rfl⟩ := B.exists_index hχ
    obtain ⟨i, hi⟩ := exists_reflectionRoot B hH a (B.ne_zero_of_re_ne_zero hneg.ne)
    rw [← hi, root_corootDirection_re] at hneg ⊢
    have hpos := corootNormSq_root_pos hH i
    have hle : (δ i.coroot).re ≤ 0 := by
      refine le_of_not_gt fun h => hneg.not_ge ?_
      exact div_nonneg (mul_nonneg ((ht i).2 h).le hpos.le) (by norm_num)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hpos.le)
      (by norm_num)

/-- Equality in the norm comparison forces equality at every coroot direction,
even if the pairing ignores part of the Cartan. -/
theorem corootDirection_eq_of_bound {μ δ : Module.Dual ℂ H}
    (hn : corootNormSq hH μ ≤ corootNormSq hH δ)
    (hz : (δ (corootDirection hH δ)).re ≤ (μ (corootDirection hH δ)).re)
    (η : Module.Dual ℂ H) : (μ (corootDirection hH η)).re = (δ (corootDirection hH η)).re := by
  let := ReflectionRoot.finite hH
  let := Fintype.ofFinite (ReflectionRoot H)
  have he := corootNormSq_add hH δ (μ - δ)
  rw [add_sub_cancel, LinearMap.sub_apply, Complex.sub_re] at he
  have hs : corootNormSq hH (μ - δ) ≤ 0 := by linarith
  rw [corootNormSq_eq] at hs
  have h (i : ReflectionRoot H) : (μ i.coroot).re = (δ i.coroot).re := by
    have hle := (Finset.single_le_sum (f := fun j : ReflectionRoot H =>
      ((μ - δ) j.coroot).re ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
    rw [LinearMap.sub_apply, Complex.sub_re] at hle
    nlinarith
  simp only [corootDirection_apply, h]

end Coroot

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {H : LieSubalgebra ℂ R.kAlgebra} {K : LieSubalgebra ℂ R.complexLieAlgebra}

/-- Test evaluation at weight `δ` by its coroot direction, resolving ties by
a regular perturbation inside the real span of the coroots. -/
def corootTest (hH : IsSplitCartan H) (δ : Module.Dual ℂ H) : PrincipalSeriesHighestTest H where
  split := hH
  δ := δ
  Y := corootDirection hH (exists_regular_corootDirection hH δ).choose
  Z := corootDirection hH δ
  regular := (exists_regular_corootDirection hH δ).choose_spec.1
  refines := (exists_regular_corootDirection hH δ).choose_spec.2

/-- The diagonal Cartan criterion for irreducibility of a principal series.
The evaluation weight on the compact Cartan is the diagonal restriction of
the infinitesimal parameter. No regularity of that parameter is required. -/
theorem DiagonalCartan.isIrreducible [ConnectedSpace G]
    (D : DiagonalCartan R.kAlgebra.incl H K) {π : HilbertRepresentation.{v,w} G}
    (hH : IsSplitCartan H) (hK : IsSplitCartan K) (hb : ∀ t : H, compactConj R t ∈ H)
    {Λ : Module.Dual ℂ K} {ψ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hp : IsHarishChandraParameter K Λ ψ)
    (hχ : HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet ψ)
    (hz : ∀ h : H, compactConj R h.val = -h.val → (Λ (D.T.symm (h,-h))).re = 0)
    (hu : π.IsUnitary) (hn : Nontrivial π.Space)
    {P : ParabolicPair R} {hP : P.IsMinimal} {χ : P.zeroLeviSubgroup →* ℂˣ}
    (e : P.CharacterEvaluation hP χ (hilbertPairModule R π))
    (hf : ∀ (t : H) (x : (hilbertPairModule R π).Space),
      e.ev ((hilbertPairModule R π).lieAction (t.val.val) x) = D.restrictWeight Λ t * e.ev x) :
    π.IsIrreducible := by
  let δ := D.restrictWeight Λ
  let T := corootTest hH δ
  refine T.isIrreducible hu hn e hf ?_
  intro τ f ht hτ
  have hy : compactConj R T.Y.val = -T.Y.val :=
    compactConj_corootDirection R hH hb _
  obtain ⟨μ, x, hx, hμ⟩ := D.exists_highest_of_embedding hH hK hb T.regular hy hp hχ hz hu f ht hτ
  exact ⟨μ, x, hx, fun h => (corootDirection_eq_of_bound hH hμ h
    (exists_regular_corootDirection hH δ).choose).le⟩

end Langlands.RealReductive.VoganLieResolution
