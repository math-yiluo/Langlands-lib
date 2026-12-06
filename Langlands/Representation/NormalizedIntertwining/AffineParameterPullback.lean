import Langlands.LocalFactor.SpectralTwist
import Langlands.Representation.NormalizedIntertwining.Basic

/-!
# Affine pullback of unramified parameter functions

Repeating coordinates and adding fixed exponents preserves the algebra of
regular functions and finite polynomial operator expansions.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel UnramifiedOperatorFamily

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {ι κ : Type} [Fintype κ] (f : κ → ι)

private def parameterCoordinateProduct :
    letI := T.topology
    (κ → F.Carrierˣ) →ₜ* (ι → F.Carrierˣ) := by
  let := T.topology
  let := isTopologicalRing T
  classical
  exact
    { toFun := fun x i => ∏ j ∈ Finset.univ with f j = i, x j
      map_one' := funext fun _ => Finset.prod_const_one
      map_mul' := fun _ _ => funext fun _ => Finset.prod_mul_distrib
      continuous_toFun := continuous_pi fun _ =>
        continuous_finsetProd _ fun j _ => continuous_apply j }

private theorem parameterCoordinateProduct_mem_commonNormKernel
    {x : κ → F.Carrierˣ} (hx : x ∈ commonNormKernel (parameterNorms T κ)) :
    letI := T.topology
    parameterCoordinateProduct T f x ∈ commonNormKernel (parameterNorms T ι) := by
  let := T.topology
  classical
  rw [mem_commonNormKernel] at hx ⊢
  intro i
  change T.normalizedAbsUnits (∏ j ∈ Finset.univ with f j = i, x j) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ => hx j

/-- The parameter character obtained by copying coordinates along `f` and
translating the exponents by `v`. -/
def affineParameterPoint (v : κ → ℂ) (χ : ParameterCharacter T ι) : ParameterCharacter T κ :=
  letI := T.topology
  parameterPoint T v * ⟨χ.val.comp (parameterCoordinateProduct T f), by
    intro x hx
    exact χ.property (parameterCoordinateProduct_mem_commonNormKernel T f hx)⟩

variable [Fintype ι]

/-- The character pullback implements the affine map on exponent parameters. -/
theorem affineParameterPoint_parameterPoint (v : κ → ℂ) (t : ι → ℂ) :
    affineParameterPoint T f v (parameterPoint T t) =
      parameterPoint T (fun j => t (f j) + v j) := by
  let := T.topology
  classical
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  let a (i : ι) := T.unramifiedCharacter (LocalFactor.spectralParameter
    T.residueCardinality T.residueCardinality_real_pos (t i))
  let b (j : κ) := T.unramifiedCharacter (LocalFactor.spectralParameter
    T.residueCardinality T.residueCardinality_real_pos (v j))
  have hprod :
      (∏ i, a i (parameterCoordinateProduct T f x i)) = ∏ j, a (f j) (x j) := by
    change (∏ i, a i (∏ j ∈ Finset.univ with f j = i, x j)) = _
    simp_rw [map_prod]
    calc
      (∏ i, ∏ j ∈ Finset.univ with f j = i, a i (x j)) =
          ∏ i, ∏ j ∈ Finset.univ with f j = i, a (f j) (x j) :=
        Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
          rw [(Finset.mem_filter.mp hj).2]
      _ = _ := Finset.prod_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (f j)) _
  change (∏ j, b j (x j)) * (∏ i, a i (parameterCoordinateProduct T f x i)) =
    ∏ j, T.unramifiedCharacter (LocalFactor.spectralParameter
      T.residueCardinality T.residueCardinality_real_pos (t (f j) + v j)) (x j)
  rw [hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [LocalFactor.spectralParameter_add, T.unramifiedCharacter_mul, MonoidHom.mul_apply]
  exact mul_comm _ _

omit [Fintype ι] in
/-- Precomposition along the affine character map preserves regular functions. -/
def regularFunctionAffinePullback (f : κ → ι) (v : κ → ℂ) (b : RegularFunction T κ) :
    RegularFunction T ι := by
  let := T.topology
  let pull : (ParameterCharacter T κ → ℂ) →ₐ[ℂ] (ParameterCharacter T ι → ℂ) :=
    AlgHom.pi fun χ => Pi.evalAlgHom ℂ (fun _ => ℂ) (affineParameterPoint T f v χ)
  refine ⟨pull b.val, ?_⟩
  change b.val ∈ (unramifiedRegularFunctions (parameterNorms T ι)).comap pull
  refine Algebra.adjoin_le (S := (unramifiedRegularFunctions (parameterNorms T ι)).comap pull)
    ?_ b.property
  rintro _ ⟨x, rfl⟩
  have hgen : pull (unramifiedEvaluation (parameterNorms T κ) x) =
      ((parameterPoint T v).val x : ℂ) •
        unramifiedEvaluation (parameterNorms T ι) (parameterCoordinateProduct T f x) := by
    funext χ
    exact Units.val_mul _ _
  change pull (unramifiedEvaluation (parameterNorms T κ) x) ∈
    unramifiedRegularFunctions (parameterNorms T ι)
  rw [hgen]
  exact (unramifiedRegularFunctions (parameterNorms T ι)).smul_mem
    (unramifiedEvaluationRegular (parameterNorms T ι) (parameterCoordinateProduct T f x)).property _

/-- Evaluation of the pulled back denominator uses the affine exponent
parameter in the original regular function. -/
theorem regularEval_affinePullback (v : κ → ℂ) (b : RegularFunction T κ) (t : ι → ℂ) :
    regularEval T (regularFunctionAffinePullback T f v b) t =
      regularEval T b (fun j => t (f j) + v j) :=
  congrArg b.val (affineParameterPoint_parameterPoint T f v t)

omit [Fintype ι] in
/-- The same pullback preserves polynomial operator families on the full
parameter character space. -/
theorem isPolynomialOperatorOn_affinePullback {V : Type uV} {W : Type uW}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : κ → ℂ) (A : ParameterCharacter T κ → V →ₗ[ℂ] W)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T κ)) (fun χ => A χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T ι))
      (fun χ => A (affineParameterPoint T f v χ.val)) := by
  let := T.topology
  intro x
  obtain ⟨n, b, w, h⟩ := hA x
  refine ⟨n, fun j => regularFunctionAffinePullback T f v (b j), w, ?_⟩
  intro χ
  exact h ⟨affineParameterPoint T f v χ.val, Set.mem_univ _⟩

/-- The map on complex exponents corresponding to `affineParameterPoint`. -/
abbrev affineExponents (f : κ → ι) (v : κ → ℂ) (t : ι → ℂ) : κ → ℂ :=
  fun j => t (f j) + v j

namespace RationalFamily

variable {T} {N : ℕ} {B B' C C' : BlockShape N}
  {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
  {ρ : Blocks.{uF, uV} T C} {ρ' : Blocks.{uF, uV} T C'}
  {θ : (κ → ℂ) → Fin B.length → ℂ} {θ' : (κ → ℂ) → Fin B'.length → ℂ}
  {η : (ι → ℂ) → Fin C.length → ℂ} {η' : (ι → ℂ) → Fin C'.length → ℂ}
  (P : RationalFamily π π' θ θ') (v : κ → ℂ)

variable (pre : ∀ t, InducedMap T C ρ (η t) π (θ (affineExponents f v t)))
  (post : ∀ t, InducedMap T B' π' (θ' (affineExponents f v t)) ρ' (η' t))
  (preChart : CompactChart T C ρ →ₗ[ℂ] CompactChart T B π)
  (postChart : CompactChart T B' π' →ₗ[ℂ] CompactChart T C' ρ')
  (hpre : ∀ t (x : induced T C ρ (η t)),
    compactRestriction (pre t x) = preChart (compactRestriction x))
  (hpost : ∀ t (y : induced T B' π' (θ' (affineExponents f v t))),
    compactRestriction (post t y) = postChart (compactRestriction y))
  (hreg : ∃ t, P.IsRegularAt (affineExponents f v t))

/-- Pull back a rational presentation along the affine parameter map and compose
it with intertwining maps induced by fixed linear maps on the compact charts. -/
def affinePullback : RationalFamily ρ ρ' η η' where
  den := regularFunctionAffinePullback T f v P.den
  den_ne_zero := by
    obtain ⟨t, ht⟩ := hreg
    refine ⟨t, ?_⟩
    rw [regularEval_affinePullback]
    exact ht
  chartNumerator χ := postChart.comp ((P.chartNumerator (affineParameterPoint T f v χ)).comp preChart)
  chartNumerator_polynomial := by
    let := T.topology
    exact ((isPolynomialOperatorOn_affinePullback T f v P.chartNumerator
      P.chartNumerator_polynomial).precomp preChart).postcomp postChart
  num t := (post t).comp ((P.num (affineExponents f v t)).comp (pre t))
  chart t x := by
    change compactRestriction (post t (P.num (affineExponents f v t) (pre t x))) = _
    rw [hpost, P.chart, hpre, affineParameterPoint_parameterPoint]
    rfl

/-- The pulled back denominator is the original denominator at the affine parameter. -/
theorem affinePullback_denAt (t : ι → ℂ) :
    (affinePullback f P v pre post preChart postChart hpre hpost hreg).denAt t =
      P.denAt (affineExponents f v t) :=
  regularEval_affinePullback T f v P.den t

/-- Values of the pulled back presentation are the transported values at the affine parameter. -/
theorem affinePullback_value (t : ι → ℂ) :
    (affinePullback f P v pre post preChart postChart hpre hpost hreg).value t =
      (post t).comp ((P.value (affineExponents f v t)).comp (pre t)) := by
  simp only [value, affinePullback_denAt, Representation.IntertwiningMap.smul_comp,
    Representation.IntertwiningMap.comp_smul]
  rfl

end RationalFamily

end Langlands.NormalizedIntertwining
