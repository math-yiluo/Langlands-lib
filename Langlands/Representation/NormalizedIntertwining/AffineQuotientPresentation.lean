import Langlands.Representation.NormalizedIntertwining.ParameterPolynomialCoordinates
import Langlands.Representation.NormalizedIntertwining.CompactChartTranslation
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-! # Quotients of presentations along affine parameter maps -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
  {κ : Type} [Fintype κ] [DecidableEq κ]

variable (π) in
/-- A left inverse of the compact restriction of the induced space at parameter zero. -/
def parameterChartRetraction : CompactChart T B π →ₗ[ℂ] induced T B π 0 :=
  (compactRestriction (π := π) (s := 0)).leftInverse

theorem parameterChartRetraction_apply (s : Fin B.length → ℂ) (f : induced T B π s) :
    parameterChartRetraction π (compactRestriction f) = extendParameterEquiv π s 0 f := by
  have h := compactRestriction_extendParameterEquiv s 0 f
  rw [← h]
  exact (compactRestriction (π := π) (s := 0)).leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0)) _

/-- Two families of linear maps `I(π, θ t) → I(π', θ' t)` that act on compact restrictions
through polynomial chart families agree at every parameter once they agree after
multiplication by a regular function with a nonzero value. -/
theorem eq_of_regularEval_smul_eq_of_charts {θ : (κ → ℂ) → Fin B.length → ℂ}
    {θ' : (κ → ℂ) → Fin B'.length → ℂ}
    (α β : ∀ t, induced T B π (θ t) →ₗ[ℂ] induced T B' π' (θ' t))
    (Cα Cβ : ParameterCharacter T κ → CompactChart T B π →ₗ[ℂ] CompactChart T B' π')
    (hCα : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
        (fun χ => Cα χ.val))
    (hCβ : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
        (fun χ => Cβ χ.val))
    (hα : ∀ t f, compactRestriction (α t f) = Cα (parameterPoint T t) (compactRestriction f))
    (hβ : ∀ t f, compactRestriction (β t f) = Cβ (parameterPoint T t) (compactRestriction f))
    (d : RegularFunction T κ) (hd : ∃ t, regularEval T d t ≠ 0)
    (he : ∀ t, regularEval T d t • α t = regularEval T d t • β t) (t : κ → ℂ) :
    α t = β t := by
  let := T.topology
  ext f
  apply compactRestriction_injective (θ' t)
  rw [hα, hβ]
  have h := polynomial_eq_of_parameter_smul_eq T d hd (hCα (compactRestriction f))
    (hCβ (compactRestriction f)) (fun t' => by
      obtain ⟨f', hf'⟩ : ∃ f' : induced T B π (θ t'),
          compactRestriction f' = compactRestriction f :=
        ⟨_, compactRestriction_extendParameterEquiv (θ t) (θ t') f⟩
      have h' := congrArg (fun L => compactRestriction (L f')) (he t')
      simp only [LinearMap.smul_apply, map_smul, hα, hβ, hf'] at h'
      exact h')
  exact congrFun h ⟨parameterPoint T t, Set.mem_univ _⟩

omit [DecidableEq κ] in
/-- At a parameter point, right translation on the compact chart along an affine parameter
map is the action on the induced representation at the image parameter. -/
theorem compactChartTranslation_affine_parameterPoint {θ : (κ → ℂ) → Fin B.length → ℂ}
    (c : Fin B.length → ℂ) (n : Fin B.length → κ → ℤ)
    (hθ : ∀ t, θ t = fun i => c i + ∑ k, (n i k : ℂ) * t k) (g : GeneralLinear N F.Carrier)
    (t : κ → ℂ) (f : induced T B π (θ t)) :
    letI := T.topology
    compactChartTranslation π (Equiv.refl _) g (affineCharacterMap T c n (parameterPoint T t))
        (compactRestriction f) =
      compactRestriction ((induced T B π (θ t)).representation g f) := by
  let := T.topology
  rw [affineCharacterMap_parameterPoint]
  revert f
  rw [hθ t]
  intro f
  exact compactChartTranslation_parameterPoint π (Equiv.refl _) g
    (fun i => c i + ∑ k, (n i k : ℂ) * t k) f

namespace RationalFamily

variable {θ : (κ → ℂ) → Fin B.length → ℂ} {θ' : (κ → ℂ) → Fin B'.length → ℂ}

/-- The chart numerator of a presentation carried to the two induced spaces at parameter
zero, which share their compact restrictions with the induced spaces at every parameter. -/
def fixedNumerator (P : RationalFamily π π' θ θ') (χ : ParameterCharacter T κ) :
    induced T B π 0 →ₗ[ℂ] induced T B' π' 0 :=
  (parameterChartRetraction π').comp ((P.chartNumerator χ).comp compactRestriction)

omit [DecidableEq κ] in
theorem fixedNumerator_polynomial (P : RationalFamily π π' θ θ') :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
      (fun χ => P.fixedNumerator χ.val) := by
  let := T.topology
  exact (P.chartNumerator_polynomial.precomp compactRestriction).postcomp
    (parameterChartRetraction π')

omit [DecidableEq κ] in
theorem fixedNumerator_parameterPoint (P : RationalFamily π π' θ θ') (t : κ → ℂ)
    (v : induced T B π 0) :
    P.fixedNumerator (parameterPoint T t) v =
      extendParameterEquiv π' (θ' t) 0 (P.num t (extendParameterEquiv π 0 (θ t) v)) := by
  change parameterChartRetraction π' (P.chartNumerator (parameterPoint T t)
    (compactRestriction v)) = _
  rw [← compactRestriction_extendParameterEquiv 0 (θ t) v, ← P.chart,
    parameterChartRetraction_apply]

end RationalFamily

section FromFixed

variable (A : ParameterCharacter T κ → induced T B π 0 →ₗ[ℂ] induced T B' π' 0)

/-- The chart family of a family of maps between the induced spaces at parameter zero. -/
def chartFromFixed (χ : ParameterCharacter T κ) :
    CompactChart T B π →ₗ[ℂ] CompactChart T B' π' :=
  compactRestriction.comp ((A χ).comp (parameterChartRetraction π))

omit [Fintype κ] [DecidableEq κ] in
theorem chartFromFixed_polynomial
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
        (fun χ => A χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
      (fun χ => chartFromFixed A χ.val) := by
  let := T.topology
  exact (hA.precomp (parameterChartRetraction π)).postcomp compactRestriction

/-- The map `I(π, s) → I(π', t)` obtained from `A(χ_z)` by extension of parameters. -/
def numFromFixed (s : Fin B.length → ℂ) (t : Fin B'.length → ℂ) (z : κ → ℂ) :
    induced T B π s →ₗ[ℂ] induced T B' π' t :=
  (extendParameterEquiv π' 0 t).toLinearMap.comp
    ((A (parameterPoint T z)).comp (extendParameterEquiv π s 0).toLinearMap)

omit [DecidableEq κ] in
theorem numFromFixed_chart (s : Fin B.length → ℂ) (t : Fin B'.length → ℂ) (z : κ → ℂ)
    (f : induced T B π s) :
    compactRestriction (numFromFixed A s t z f) =
      chartFromFixed A (parameterPoint T z) (compactRestriction f) := by
  change compactRestriction (extendParameterEquiv π' 0 t
    (A (parameterPoint T z) (extendParameterEquiv π s 0 f))) =
    compactRestriction (A (parameterPoint T z) (parameterChartRetraction π (compactRestriction f)))
  rw [compactRestriction_extendParameterEquiv, parameterChartRetraction_apply]

variable {θ : (κ → ℂ) → Fin B.length → ℂ} {θ' : (κ → ℂ) → Fin B'.length → ℂ}

omit [DecidableEq κ] in
theorem numFromFixed_cleared (P : RationalFamily π π' θ θ') (d : RegularFunction T κ)
    (hdiv : ∀ χ, P.fixedNumerator χ = d.val χ • A χ) (z : κ → ℂ) (f : induced T B π (θ z)) :
    P.num z f = regularEval T d z • numFromFixed A (θ z) (θ' z) z f := by
  let e := extendParameterEquiv π 0 (θ z)
  let e' := extendParameterEquiv π' (θ' z) 0
  have h := DFunLike.congr_fun (hdiv (parameterPoint T z)) (extendParameterEquiv π (θ z) 0 f)
  rw [P.fixedNumerator_parameterPoint] at h
  have he : e (extendParameterEquiv π (θ z) 0 f) = f := e.apply_symm_apply f
  change e' (P.num z (e (extendParameterEquiv π (θ z) 0 f))) = _ at h
  rw [he] at h
  apply compactRestriction_injective (θ' z)
  rw [← compactRestriction_extendParameterEquiv (θ' z) 0 (P.num z f), h, LinearMap.smul_apply]
  simp only [map_smul, numFromFixed_chart]
  change _ = regularEval T d z •
    compactRestriction (A (parameterPoint T z) (parameterChartRetraction π (compactRestriction f)))
  rw [parameterChartRetraction_apply]
  rfl

/-- If `θ`, `θ'` are affine with integer linear coefficients and complex constant terms, and
the fixed numerator is `d • A` for a polynomial family `A` and a regular function `d` with a
nonzero value, the maps obtained from `A` are intertwining at every parameter, including the
zeros of `d` (density of its nonvanishing locus and polynomiality of the charts). -/
theorem numFromFixed_commutes (P : RationalFamily π π' θ θ')
    (c : Fin B.length → ℂ) (n : Fin B.length → κ → ℤ)
    (hθ : ∀ t, θ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (c' : Fin B'.length → ℂ) (n' : Fin B'.length → κ → ℤ)
    (hθ' : ∀ t, θ' t = fun i => c' i + ∑ k, (n' i k : ℂ) * t k)
    (d : RegularFunction T κ) (hd : ∃ t, regularEval T d t ≠ 0)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
        (fun χ => A χ.val))
    (hdiv : ∀ χ, P.fixedNumerator χ = d.val χ • A χ)
    (z : κ → ℂ) (g : GeneralLinear N F.Carrier) (f : induced T B π (θ z)) :
    letI := T.topology
    numFromFixed A (θ z) (θ' z) z ((induced T B π (θ z)).representation g f) =
      (induced T B' π' (θ' z)).representation g (numFromFixed A (θ z) (θ' z) z f) := by
  let := T.topology
  have hD : IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
      (fun χ => compactChartTranslation π (Equiv.refl _) g (affineCharacterMap T c n χ.val)) :=
    isPolynomialOperatorOn_matrixAffinePullback T c n _
      (compactChartTranslation_polynomial π (Equiv.refl _) g)
  have hE : IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
      (fun χ => compactChartTranslation π' (Equiv.refl _) g (affineCharacterMap T c' n' χ.val)) :=
    isPolynomialOperatorOn_matrixAffinePullback T c' n' _
      (compactChartTranslation_polynomial π' (Equiv.refl _) g)
  have hC := chartFromFixed_polynomial A hA
  have key := eq_of_regularEval_smul_eq_of_charts
    (fun t => (numFromFixed A (θ t) (θ' t) t).comp ((induced T B π (θ t)).representation g))
    (fun t => ((induced T B' π' (θ' t)).representation g).comp (numFromFixed A (θ t) (θ' t) t))
    (fun χ => (chartFromFixed A χ).comp
      (compactChartTranslation π (Equiv.refl _) g (affineCharacterMap T c n χ)))
    (fun χ => (compactChartTranslation π' (Equiv.refl _) g (affineCharacterMap T c' n' χ)).comp
      (chartFromFixed A χ))
    (fun v => hC.apply (hD v)) (fun v => hE.apply (hC v))
    (fun t f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, numFromFixed_chart,
        compactChartTranslation_affine_parameterPoint c n hθ g t f])
    (fun t f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← numFromFixed_chart A (θ t) (θ' t) t f,
        compactChartTranslation_affine_parameterPoint c' n' hθ' g t])
    d hd (fun t => by
      ext f
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        ← numFromFixed_cleared A P d hdiv t, ← map_smul, ← numFromFixed_cleared A P d hdiv t]
      exact Representation.IntertwiningMap.isIntertwining _ _ (P.num t) g f) z
  exact DFunLike.congr_fun key f

end FromFixed

namespace RationalFamily

variable {θ : (κ → ℂ) → Fin B.length → ℂ} {θ' : (κ → ℂ) → Fin B'.length → ℂ}

/-- Division of a presentation along affine parameter maps: if the denominator is `d b₀` and
the fixed numerator is `d A` with `A` polynomial, there is a presentation with denominator
`b₀` whose numerators are those of `P` divided by `d`. -/
theorem exists_quotient (P : RationalFamily π π' θ θ')
    (c : Fin B.length → ℂ) (n : Fin B.length → κ → ℤ)
    (hθ : ∀ t, θ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    (c' : Fin B'.length → ℂ) (n' : Fin B'.length → κ → ℤ)
    (hθ' : ∀ t, θ' t = fun i => c' i + ∑ k, (n' i k : ℂ) * t k)
    (d b₀ : RegularFunction T κ) (hden : P.den = d * b₀)
    (A : ParameterCharacter T κ → induced T B π 0 →ₗ[ℂ] induced T B' π' 0)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T κ)))
        (fun χ => A χ.val))
    (hdiv : ∀ χ, P.fixedNumerator χ = d.val χ • A χ) :
    ∃ Q : RationalFamily π π' θ θ', Q.den = b₀ ∧
      ∀ z, P.num z = regularEval T d z • Q.num z := by
  let := T.topology
  obtain ⟨z₁, hz₁⟩ := P.den_ne_zero
  change P.den.val (parameterPoint T z₁) ≠ 0 at hz₁
  rw [hden] at hz₁
  obtain ⟨hd₁, hb₁⟩ := mul_ne_zero_iff.mp hz₁
  have hd : ∃ t, regularEval T d t ≠ 0 := ⟨z₁, hd₁⟩
  let Q : RationalFamily π π' θ θ' :=
    { den := b₀
      den_ne_zero := ⟨z₁, hb₁⟩
      chartNumerator := chartFromFixed A
      chartNumerator_polynomial := chartFromFixed_polynomial A hA
      num := fun z => (numFromFixed A (θ z) (θ' z) z).intertwiningMap_of_isIntertwiningMap _ _
        (numFromFixed_commutes A P c n hθ c' n' hθ' d hd hA hdiv z)
      chart := fun z f => numFromFixed_chart A (θ z) (θ' z) z f }
  refine ⟨Q, rfl, fun z => ?_⟩
  ext f
  exact numFromFixed_cleared A P d hdiv z f

end RationalFamily

/-- A presentation dividing a restricted presentation by a regular factor, along an affine
restriction map, is again a restriction of the same full presentation. -/
theorem isRestrictionOf_of_smul {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (θ₀ : (κ → ℂ) → ι → ℂ) (c₀ : ι → ℂ) (n₀ : ι → κ → ℤ)
    (hθ₀ : ∀ t, θ₀ t = fun i => c₀ i + ∑ k, (n₀ i k : ℂ) * t k)
    (P₀ : RationalFamily π π' θ θ')
    (Q Q' : RationalFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t)))
    (hQ : IsRestrictionOf θ₀ P₀ Q) (d : RegularFunction T κ) (hden : Q.den = d * Q'.den)
    (hnum : ∀ t, Q.num t = regularEval T d t • Q'.num t) :
    IsRestrictionOf θ₀ P₀ Q' := by
  obtain ⟨hcont, hdense, hclear⟩ := hQ
  refine ⟨hcont, hdense, fun t => ?_⟩
  have hd : ∃ t, regularEval T d t ≠ 0 := by
    obtain ⟨z, hz⟩ := Q.den_ne_zero
    change Q.den.val _ ≠ 0 at hz
    rw [hden] at hz
    exact ⟨z, (mul_ne_zero_iff.mp hz).1⟩
  let := T.topology
  have hJ (t : κ → ℂ) :
      affineCharacterMap T c₀ n₀ (parameterPoint T t) = parameterPoint T (θ₀ t) := by
    rw [affineCharacterMap_parameterPoint, hθ₀]
  have key := eq_of_regularEval_smul_eq_of_charts
    (fun t => P₀.denAt (θ₀ t) • (Q'.num t).toLinearMap)
    (fun t => Q'.denAt t • (P₀.num (θ₀ t)).toLinearMap)
    (fun χ => P₀.den.val (affineCharacterMap T c₀ n₀ χ) • Q'.chartNumerator χ)
    (fun χ => Q'.den.val χ • P₀.chartNumerator (affineCharacterMap T c₀ n₀ χ))
    (Q'.chartNumerator_polynomial.regular_smul (affineRegularPullback T c₀ n₀ P₀.den))
    ((isPolynomialOperatorOn_matrixAffinePullback T c₀ n₀ P₀.chartNumerator
      P₀.chartNumerator_polynomial).regular_smul Q'.den)
    (fun t f => by
      change compactRestriction (P₀.denAt (θ₀ t) • Q'.num t f) =
        P₀.den.val (affineCharacterMap T c₀ n₀ (parameterPoint T t)) •
          Q'.chartNumerator (parameterPoint T t) (compactRestriction f)
      rw [map_smul, Q'.chart, hJ]
      rfl)
    (fun t f => by
      change compactRestriction (Q'.denAt t • P₀.num (θ₀ t) f) =
        Q'.den.val (parameterPoint T t) •
          P₀.chartNumerator (affineCharacterMap T c₀ n₀ (parameterPoint T t))
            (compactRestriction f)
      rw [map_smul, P₀.chart, hJ]
      rfl)
    d hd (fun t => by
      ext f
      have h1 := DFunLike.congr_fun (hclear t) f
      rw [hnum t] at h1
      have h2 : Q.denAt t = regularEval T d t * Q'.denAt t := by
        change regularEval T Q.den t = _
        rw [hden]
        rfl
      rw [h2] at h1
      change P₀.denAt (θ₀ t) • regularEval T d t • Q'.num t f =
        (regularEval T d t * Q'.denAt t) • P₀.num (θ₀ t) f at h1
      change regularEval T d t • P₀.denAt (θ₀ t) • Q'.num t f =
        regularEval T d t • Q'.denAt t • P₀.num (θ₀ t) f
      rw [smul_comm (regularEval T d t), h1, mul_smul]) t
  ext f
  exact DFunLike.congr_fun key f

end Langlands.NormalizedIntertwining
