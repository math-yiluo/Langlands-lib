import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.LanglandsClassification.StandardLanglandsRealParameterComparison
import Langlands.Representation.RealReductive.LanglandsClassification.StandardParabolicClosedChamber

/-!
# Parameter and inducing coefficient comparison

For standard Langlands data with a common irreducible quotient, a common
trace-dual ray identifies the parabolic subgroups. On each open ray the two
normalizations of a shared coefficient then identify the complex exponents.
Taking the limit on one ray gives a common nonzero inducing coefficient.
-/

noncomputable section

namespace Langlands.RealReductive

open private positiveRoots_conjugate_iff from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation
open Filter _root_.Topology
open scoped InnerProductSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem exists_add_pos_smul_in_openChamber (P : ParabolicPair R)
    (a H : P.splitPart) (ha : ∀ α ∈ P.positiveRoots, 0 < α a) :
    ∃ t : ℝ, ∀ α ∈ P.positiveRoots, 0 < α (H + t • a) := by
  let roots := P.positiveRoots_finite.toFinset
  let t := 1 + ∑ β ∈ roots, |β H| / β a
  refine ⟨t, fun α hα => ?_⟩
  have hle : |α H| / α a ≤ ∑ β ∈ roots, |β H| / β a :=
    Finset.single_le_sum (f := fun β => |β H| / β a)
      (fun β hβ => div_nonneg (abs_nonneg _) (ha β (P.positiveRoots_finite.mem_toFinset.mp hβ)).le)
      (P.positiveRoots_finite.mem_toFinset.mpr hα)
  have hlt : |α H| < t * α a := (div_lt_iff₀ (ha α hα)).mp (by dsimp only [t]; linarith)
  simp only [map_add, map_smul, smul_eq_mul]
  linarith [neg_abs_le (α H)]

/-- In a common standard position, a common irreducible quotient determines
 the parabolic subgroup, split component, zero Levi subgroup and full complex
 parameter, and gives a common nonzero coefficient on the zero Levi subgroup. -/
def StandardLanglandsParameterAndCoefficientComparisonStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  InducedClosedChamberGrowthStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R),
    IsLanglandsData P σ ν → IsLanglandsData P' σ' ν' →
    IsLanglandsQuotient P σ ν Y → IsLanglandsQuotient P' σ' ν' Y →
    P.IsStandardIn P₀ → P'.IsStandardIn P₀ →
    P.splitPart = P'.splitPart ∧ P.parabolicSubgroup = P'.parabolicSubgroup ∧
      P.zeroLeviSubgroup = P'.zeroLeviSubgroup ∧
      (∀ (H : P.splitPart) (H' : P'.splitPart), (H : 𝔸) = (H' : 𝔸) → ν H = ν' H') ∧
      ∃ (b z : σ.Space) (b' z' : σ'.Space),
        (∃ m : P.zeroLeviSubgroup, ⟪z, σ.action m b⟫_ℂ ≠ 0) ∧
        ∀ (m : P.zeroLeviSubgroup) (m' : P'.zeroLeviSubgroup),
          (m : G) = (m' : G) → ⟪z, σ.action m b⟫_ℂ = ⟪z', σ'.action m' b'⟫_ℂ

theorem standardLanglandsParameterAndCoefficientComparison :
    StandardLanglandsParameterAndCoefficientComparisonStatement.{u, v, w} R := by
  intro hBasic hIntertwining hLimit hGrowth hInner P₀ hMinimal P σ ν P' σ' ν' Y
    hData hData' hQuot hQuot' hStd hStd'
  obtain ⟨a, ha, haPos⟩ := ParabolicPair.positiveLanglandsParameterTraceDual P ν hData.2
  obtain ⟨a', ha', haPos'⟩ := ParabolicPair.positiveLanglandsParameterTraceDual P' ν' hData'.2
  obtain ⟨haClosed, haRho⟩ := standardParabolicClosedChamber P P₀ hStd a haPos
  obtain ⟨haClosed', haRho'⟩ := standardParabolicClosedChamber P' P₀ hStd' a' haPos'
  have haEq := standardLanglandsRealParameterComparison hBasic hIntertwining hLimit hGrowth hInner
    P₀ hMinimal P σ ν P' σ' ν' Y hData hData' hQuot hQuot' hStd hStd' a a' ha ha'
    haPos haPos' haClosed haClosed' haRho haRho'
  obtain ⟨hSplit, hParabolic, hLevi⟩ := parabolicOpenChamberDeterminesSubgroups P P' a a' haPos haPos' haEq
  have hSplitMap : P.splitPart.map (R.ad 1) = P'.splitPart := by
    have hAd : R.ad 1 = LinearMap.id := LinearMap.ext R.ad_one
    rw [hAd, Submodule.map_id, hSplit]
  have hParabolicMap : P'.parabolicSubgroup = P.parabolicSubgroup.map (MulAut.conj (1 : G)).toMonoidHom := by
    have hConj : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G :=
      MonoidHom.ext fun g => by simp
    rw [hConj, Subgroup.map_id, hParabolic]
  let e := ParabolicPair.conjugateSplitEquiv P hSplitMap
  have he (H : P.splitPart) : (e H : 𝔸) = (H : 𝔸) := by
    change (ParabolicPair.conjugateSplitEquiv P hSplitMap H : 𝔸) = _
    rw [ParabolicPair.coe_conjugateSplitEquiv, R.ad_one]
  have hRho (H : P.splitPart) : P'.rho (e H) = P.rho H :=
    (parabolicConjugation P P' 1 hParabolicMap hSplitMap).2 H
  have hPos' (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
      ∀ β ∈ P'.positiveRoots, 0 < β (e H) := by
    intro β hβ
    have heβ : e.symm.dualMap (e.dualMap β) = β := by
      ext H'
      change β (e (e.symm H')) = β H'
      rw [e.apply_symm_apply]
    have hβP : e.dualMap β ∈ P.positiveRoots := by
      apply (positiveRoots_conjugate_iff hParabolicMap hSplitMap (e.dualMap β)).mp
      change e.symm.dualMap (e.dualMap β) ∈ P'.positiveRoots
      rwa [heβ]
    exact hH (e.dualMap β) hβP
  obtain ⟨x', y', b, z, b', z', hNonzero, hLimitP, hLimitP'⟩ :=
    commonLanglandsQuotientLeadingCoefficient hBasic hIntertwining hLimit hInner
      P σ ν P' σ' ν' Y hData hData' hQuot hQuot'
  let π' := P'.normalizedInduction σ' ν'
  let f (g : G) := @inner ℂ π'.Space _ y'.val (π'.action g x'.val)
  have hExp (H : P.splitPart) (t : ℝ) :
      (P.splitPartExp (t • H) : G) = (P'.splitPartExp (t • e H) : G) := by
    rw [P.coe_splitPartExp, P'.coe_splitPartExp]
    congr 1
    apply Subtype.ext
    change t • (H : 𝔸) = t • (e H : 𝔸)
    rw [he H]
  have hRayLimits (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H)
      (m : P.zeroLeviSubgroup) (m' : P'.zeroLeviSubgroup) (hm : (m : G) = (m' : G)) :
      Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * (ν H - (P.rho H : ℂ))) *
        f ((P.splitPartExp (t • H) : G) * (m : G))) atTop (𝓝 ⟪z, σ.action m b⟫_ℂ) ∧
      Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * (ν' (e H) - (P'.rho (e H) : ℂ))) *
        f ((P.splitPartExp (t • H) : G) * (m : G))) atTop (𝓝 ⟪z', σ'.action m' b'⟫_ℂ) := by
    refine ⟨?_, ?_⟩
    · simpa only [normalizedRayExponent_eq, f, π'] using hLimitP m H hH
    · simpa only [normalizedRayExponent_eq, hExp H, hm, f, π'] using
        hLimitP' m' (e H) (hPos' H hH)
  have hνOpen (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H) :
      ν H = ν' (e H) := by
    obtain ⟨m, hm⟩ := hNonzero
    let m' : P'.zeroLeviSubgroup := ⟨(m : G), by rw [← hLevi]; exact m.property⟩
    have hRays := hRayLimits H hH m m' rfl
    have hRe : (ν H - (P.rho H : ℂ)).re = (ν' (e H) - (P'.rho (e H) : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re, hRho H, ← ha H, ← ha' (e H), he H, haEq]
    have hExponent := (rayExponentialNormalization (fun t => f ((P.splitPartExp (t • H) : G) * (m : G)))
      _ _ _ hm hRays.1).2 hRe _ hRays.2
    exact sub_left_inj.mp (by simpa only [hRho H] using hExponent)
  have hν (H : P.splitPart) : ν H = ν' (e H) := by
    obtain ⟨t, ht⟩ := exists_add_pos_smul_in_openChamber P a H haPos
    have hAdd := hνOpen (H + t • a) ht
    simp only [map_add, map_smul] at hAdd
    rw [hνOpen a haPos] at hAdd
    exact add_right_cancel hAdd
  refine ⟨hSplit, hParabolic, hLevi, ?_, b, z, b', z', hNonzero, ?_⟩
  · intro H H' hH
    have heH : e H = H' := Subtype.ext ((he H).trans hH)
    rw [← heH, hν H]
  · intro m m' hm
    obtain ⟨hl, hl'⟩ := hRayLimits a haPos m m' hm
    rw [hRho a, ← hν a] at hl'
    exact tendsto_nhds_unique hl hl'

end Langlands.RealReductive
