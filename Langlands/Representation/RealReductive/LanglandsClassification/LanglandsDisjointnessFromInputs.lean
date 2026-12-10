import Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData
import Langlands.Representation.RealReductive.LanglandsClassification.ConjugateLanglandsQuotients
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicStandardization
import Langlands.Representation.RealReductive.LanglandsClassification.StandardLanglandsDisjointness
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceProof

/-!
# Langlands disjointness from analytic and decomposition statements

Compact standardization reduces disjointness to two standard modules in
a common chamber. The converse follows from conjugation and fixed-datum
quotient uniqueness.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

open private subgroup_conj_inv from
  Langlands.Representation.RealReductive.LanglandsClassification.InductionConjugation

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace IsKConjugateLanglandsData

variable {P P' P'' : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup} {ν' : P'.ComplexDual}
  {σ'' : HilbertRepresentation.{v, w} P''.zeroLeviSubgroup} {ν'' : P''.ComplexDual}

/-- Invert a compact conjugacy of Langlands data. -/
protected theorem symm (h : IsKConjugateLanglandsData P σ ν P' σ' ν') :
    IsKConjugateLanglandsData P' σ' ν' P σ ν := by
  obtain ⟨k, hP, hA, hν, hM, e, he⟩ := h
  refine ⟨k⁻¹, subgroup_conj_inv (k : G) hP, ?_, ?_, subgroup_conj_inv (k : G) hM, e.symm, ?_⟩
  · change P'.splitPart.map (R.ad ((k : G)⁻¹)) = P.splitPart
    rw [← hA, ← Submodule.map_comp]
    have hid : (R.ad ((k : G)⁻¹)).comp (R.ad k) = LinearMap.id := LinearMap.ext
      (fun X => by rw [LinearMap.comp_apply, ← R.ad_mul, inv_mul_cancel, R.ad_one, LinearMap.id_apply])
    rw [hid, Submodule.map_id]
  · intro H' H hH
    symm
    apply hν
    change (H : 𝔸) = R.ad ((k : G)⁻¹) H' at hH
    rw [hH, ← R.ad_mul, mul_inv_cancel, R.ad_one]
  · intro m' m hm x
    change (m : G) = MulAut.conj ((k : G)⁻¹) (m' : G) at hm
    have hm' : (m' : G) = MulAut.conj (k : G) (m : G) := by
      rw [hm, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
      group
    apply e.injective
    rw [e.apply_symm_apply, he m m' hm', e.apply_symm_apply]

/-- Compose two compact conjugacies of Langlands data. -/
protected theorem trans (h : IsKConjugateLanglandsData P σ ν P' σ' ν')
    (h' : IsKConjugateLanglandsData P' σ' ν' P'' σ'' ν'') :
    IsKConjugateLanglandsData P σ ν P'' σ'' ν'' := by
  obtain ⟨k, hP, hA, hν, hM, e, he⟩ := h
  obtain ⟨l, hP', hA', hν', hM', e', he'⟩ := h'
  have hConj : (MulAut.conj ((l : G) * (k : G))).toMonoidHom =
      (MulAut.conj (l : G)).toMonoidHom.comp (MulAut.conj (k : G)).toMonoidHom :=
    MonoidHom.ext fun g => by simp [MulAut.conj_apply, mul_assoc]
  have hAd : R.ad ((l : G) * (k : G)) = (R.ad (l : G)).comp (R.ad (k : G)) :=
    LinearMap.ext (R.ad_mul (l : G) (k : G))
  refine ⟨l * k, ?_, ?_, ?_, ?_, e.trans e', ?_⟩
  · change P''.parabolicSubgroup = P.parabolicSubgroup.map
      (MulAut.conj ((l : G) * (k : G))).toMonoidHom
    rw [hConj, ← Subgroup.map_map, ← hP, hP']
  · change P.splitPart.map (R.ad ((l : G) * (k : G))) = P''.splitPart
    rw [hAd, Submodule.map_comp, hA, hA']
  · intro H H'' hH
    let H' : P'.splitPart := ⟨R.ad (k : G) H, by
      rw [← hA]
      exact Submodule.mem_map_of_mem H.property⟩
    change (H'' : 𝔸) = R.ad ((l : G) * (k : G)) H at hH
    rw [R.ad_mul] at hH
    exact (hν' H' H'' hH).trans (hν H H' rfl)
  · change P''.zeroLeviSubgroup = P.zeroLeviSubgroup.map
      (MulAut.conj ((l : G) * (k : G))).toMonoidHom
    rw [hConj, ← Subgroup.map_map, ← hM, hM']
  · intro m m'' hm x
    let m' : P'.zeroLeviSubgroup := ⟨MulAut.conj (k : G) (m : G), by
      rw [hM]
      exact Subgroup.mem_map_of_mem _ m.property⟩
    change (m'' : G) = (MulAut.conj ((l : G) * (k : G))).toMonoidHom (m : G) at hm
    rw [hConj, MonoidHom.comp_apply] at hm
    change e' (e (σ.action m x)) = σ''.action m'' (e' (e x))
    rw [he m m' rfl, he' m' m'' hm]

end IsKConjugateLanglandsData

private theorem isLanglandsQuotient_of_equivalent {P : ParabolicPair R}
    {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {Y Y' : GKModule.{u, v, max v w} R} (hY : IsLanglandsQuotient P σ ν Y)
    (hEquiv : Y.IsEquivalent Y') (hIrreducible : Y'.IsIrreducible) :
    IsLanglandsQuotient P σ ν Y' := by
  obtain ⟨e, he⟩ := hEquiv
  obtain ⟨_, ρ, dπ, hπ, q, hq, hSurj⟩ := hY
  refine ⟨hIrreducible, ρ, dπ, hπ, e.toLinearMap.comp q, ⟨?_, ?_⟩, e.surjective.comp hSurj⟩
  · intro k x
    exact (congrArg e (hq.1 k x)).trans (he.1 k (q x))
  · intro A x
    exact (congrArg e (hq.2 A x)).trans (he.2 A (q x))

/-- Induction, opposite-chamber analysis, and Langlands decomposition imply
disjointness for arbitrary inner-type Langlands data. -/
def LanglandsDisjointnessFromInputsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  LanglandsDecompositionStatement.{u, v} →
  InductionBasicStatement.{u, v, w} →
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  InducedClosedChamberGrowthStatement.{u, v, w} R →
  LanglandsQuotientInjectiveStatement.{u, v, w} R

theorem langlandsDisjointnessFromInputs : LanglandsDisjointnessFromInputsStatement.{u, v, w} R := by
  intro hDecomposition hBasic hIntegral hLimit hGrowth hInner P σ ν P' σ' ν' Y Y' hData hData' hY hY'
  refine ⟨?_, conjugateLanglandsQuotients hBasic hIntegral hLimit hInner P σ ν P' σ' ν' Y Y'
    hData hY hY'⟩
  intro hEquiv
  obtain ⟨P₀, hMinimal⟩ := minimalParabolicPairExistence 𝔸 G R
  obtain ⟨k, hStd⟩ := parabolicStandardizationFromDecomposition hDecomposition hInner P P₀ hMinimal
  obtain ⟨k', hStd'⟩ := parabolicStandardizationFromDecomposition hDecomposition hInner P' P₀ hMinimal
  obtain ⟨τ, η, hDatum, hConj⟩ := compactConjugateLanglandsData P k σ ν hData
  obtain ⟨τ', η', hDatum', hConj'⟩ := compactConjugateLanglandsData P' k' σ' ν' hData'
  let Q := P.compactConjugate k
  let Q' := P'.compactConjugate k'
  have hCommon := isLanglandsQuotient_of_equivalent hY hEquiv hY'.1
  have hQ := (langlandsQuotientConjugation P σ ν Q τ η Y' hConj).mp hCommon
  have hQ' := (langlandsQuotientConjugation P' σ' ν' Q' τ' η' Y' hConj').mp hY'
  have hCompare := standardLanglandsDisjointness hBasic hIntegral hLimit hGrowth hInner
    P₀ hMinimal Q τ η Q' τ' η' Y' hDatum hDatum' hQ hQ' hStd hStd'
  exact hConj.trans (hCompare.trans hConj'.symm)

end Langlands.RealReductive
