import Langlands.Global.IntertwiningDifference.SummandAnalysis
import Langlands.Global.IntertwiningDifference.WeylSeparation
import Langlands.Global.AdelicNestedSplitComponents
import Langlands.Global.AdelicWeylPositiveTransport
import Langlands.Global.AdelicEisensteinCentralCovariance

/-! # The roots of the difference operator of one summand as exponentials -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {i : T.toGrp ⟶ G} {K : Subgroup (AdelicGroupPoints F G)}

/-- The summand `∑_{γ ∈ Q_w(F) \ Q(F)} ∫ (C_{U_w} φ)_λ(w⁻¹ v γ g) dv` of the constant-term
formula (6.17) attached to `S`: the sum over the right cosets of `Q'(F) ∩ Q(F)` in `Q(F)` of the
intertwining integral of the constant term of `φ` along the radical of `P'`, at the parameter
restricted to `P'`. -/
def ConstantTermSummand.term (S : ConstantTermSummand p iU q iV l' i K)
    (φ : AdelicGroupPoints F G → ℂ) (lam : ComplexCharacterParameter F P)
    (g : AdelicGroupPoints F G) : ℂ :=
  ∑' c : RelativeRationalCosets F (S.g' ≫ q) q,
    S.iwasawa.intertwiningIntegral S.iU' (S.iV' ≫ S.g' ≫ q) S.w
      (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) (parameterRestrict S.f lam)
      (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)

/-- The point `f(l₁(c(τ'(τt))))` of `P(𝔸)` attached to an adelic point `τt` of `T`; its image in
`G(𝔸)` is `w⁻¹ i(τt) w` (`map_torusPoint`). -/
def ConstantTermSummand.torusPoint (S : ConstantTermSummand p iU q iV l' i K)
    (τt : AdelicGroupPoints F T.toGrp) : AdelicGroupPoints F P :=
  map F S.P' P S.f (map F S.M₁ S.P' S.l₁ (map F S.M₁' S.M₁ S.c (map F T.toGrp S.M₁' S.τ' τt)))

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion (iV ≫ q).hom.hom.left] in
/-- The image in `G(𝔸)` of the torus point of a summand is `w⁻¹ i(τt) w`. -/
theorem ConstantTermSummand.map_torusPoint (S : ConstantTermSummand p iU q iV l' i K)
    (τt : AdelicGroupPoints F T.toGrp) :
    map F P G p (S.torusPoint τt) =
      (innerAdelicPoint F G S.w)⁻¹ * map F T.toGrp G i τt * innerAdelicPoint F G S.w := by
  set m := map F T.toGrp S.M₁' S.τ' τt with hm
  have htm : map F S.Q' G (S.g' ≫ q) (map F S.M₁' S.Q' S.l₁' m) = map F T.toGrp G i τt := by
    have hc := congrArg (fun f : T.toGrp ⟶ G => f.hom.hom) S.τ'_comp
    simp only [Grp.comp_hom_hom] at hc
    simp only [hm, map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom,
      Category.assoc]
    rw [hc]
  rw [ConstantTermSummand.torusPoint, ← map_comp_apply_of_hom (p := p) S.f, ← htm,
    map_comp_apply_of_hom (p := q) S.g']
  exact S.weyl.adelic_comp_eq m

variable [IsAffine Q.X.left] [IsClosedImmersion q.hom.hom.left]

/-- The difference operator of one summand, with roots written as exponentials: multiplied by
`m_Q^{-wλ}`, the summand `S` is annihilated by `∏_{r} (T_t - κ e^{⟨H(x) - H(y₀), λ⟩} r)`, where
`t = i(τt)`, `x` is the torus point of the summand (with image `w⁻¹ t w`) and `y₀ = l(c(τ'(τt)))`.
The hypotheses are those of `ConstantTermSummand.exists_annihilation`, together with: `Q` affine
and `q` a closed immersion, `K` with Iwasawa coverage for `Q`, `l' ≫ π' = 𝟙` and
`τ' ≫ l' ≫ q = i`. The annihilation holds at every parameter at which the integrands of the
summand are integrable and its series is summable at every point. -/
theorem ConstantTermSummand.exists_annihilation_exp
    (hExp : ConstantTermSplitComponentFinitenessStatement.{u})
    (S : ConstantTermSummand p iU q iV l' i K) (hG : IsConnectedReductive G)
    (hP : IsParabolicSubgroup p) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hl : IsRationalLeviSubgroup l) (hi : IsMaximalSplitTorus i)
    (hmulQ : IsIso (subgroupMultiplication l' iV)) (hVQ : (SubgroupFunctor.range iV).IsNormal)
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    {τt : AdelicGroupPoints F T.toGrp} (hτt : τt ∈ PositiveRealTorus.intrinsicSubgroup F T)
    (hcent : ∀ m' : AdelicGroupPoints F M',
      map F T.toGrp G i τt * map F M' G (l' ≫ q) m' =
        map F M' G (l' ≫ q) m' * map F T.toGrp G i τt)
    (hK' : IsIwasawaCompact q K) (c : M' ⟶ M) (π' : Q ⟶ M') (hπ' : l' ≫ π' = 𝟙 M')
    (τ' : T.toGrp ⟶ M') (hτ' : τ' ≫ l' ≫ q = i) :
    ∃ (D : ℂ[X]) (κ : ℂ), D ≠ 0 ∧ D.eval 0 ≠ 0 ∧ κ ≠ 0 ∧
      ∀ lam : ComplexCharacterParameter F P,
        (∀ g, Integrable (S.iwasawa.intertwiningIntegrand S.iU' (S.iV' ≫ S.g' ≫ q) S.w
          (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) (parameterRestrict S.f lam) g)
          (intertwiningMeasure F (S.f ≫ p) S.iU' (S.iV' ≫ S.g' ≫ q)
            (innerAdelicPoint F G S.w))) →
        (∀ g, Summable fun c : RelativeRationalCosets F (S.g' ≫ q) q =>
          S.iwasawa.intertwiningIntegral S.iU' (S.iV' ≫ S.g' ≫ q) S.w
            (subgroupConstantTerm F (S.iU' ≫ S.f ≫ p) φ) (parameterRestrict S.f lam)
            (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)) →
        aeval (leftTranslationEnd (map F T.toGrp G i τt))
            (D.roots.map fun r => X - C (κ * Complex.exp (complexParameterEval
              (characterLog F P (S.torusPoint τt) -
                characterLog F P (map F M P l (map F M' M c (map F T.toGrp M' τ' τt)))) lam) *
                  r)).prod
            (fun g => hK'.heightPower (-weylParameter l c π' lam) g * S.term φ lam g) = 0 := by
  obtain ⟨D, κ, hD0, hDe, hκ, hann⟩ := S.exists_annihilation hExp hG hP hU hl hi hmulQ hVQ hmax
    rho hsmooth hcalc hrho φ hφ hτt hcent
  refine ⟨D, κ, hD0, hDe, hκ, fun lam hint hsum => ?_⟩
  set m := map F T.toGrp M' τ' τt with hm
  set tQ := map F M' Q l' m with htQ
  have ht : map F T.toGrp G i τt = map F Q G q tQ := by
    rw [← hτ', map_comp_apply_of_hom, map_comp_apply_of_hom (p := q)]
  set h := parameterPower F Q (-weylParameter l c π' lam) tQ with hhdef
  have hh : h ≠ 0 := Complex.exp_ne_zero _
  have hχ : ∀ (k : ℕ) (g : AdelicGroupPoints F G),
      hK'.heightPower (-weylParameter l c π' lam) ((map F T.toGrp G i τt) ^ k * g) =
        h ^ k * hK'.heightPower (-weylParameter l c π' lam) g := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ', mul_assoc, ht, hK'.heightPower_map_mul, ← ht, ih, pow_succ']
      ring
  have hA := hann (parameterRestrict S.f lam)
    (fun g => hK'.heightPower (-weylParameter l c π' lam) g) h hh hχ hint hsum
  have hh' : h = parameterPower F P (-lam) (map F M P l (map F M' M c m)) := by
    rw [hhdef, ← map_neg, weylParameter_power]
    congr 1
    rw [htQ, ← map_comp_apply_of_hom, ← Category.assoc, hπ', Category.id_comp,
      map_comp_apply_of_hom]
  have hexp : parameterPower F S.P' (parameterRestrict S.f lam)
      (map F S.M₁ S.P' S.l₁ (map F S.M₁' S.M₁ S.c (map F T.toGrp S.M₁' S.τ' τt))) * h =
        Complex.exp (complexParameterEval (characterLog F P (S.torusPoint τt) -
          characterLog F P (map F M P l (map F M' M c m))) lam) := by
    rw [parameterPower_parameterRestrict, hh', parameterPower, parameterPower, ← Complex.exp_add,
      complexParameterEval_apply, map_sub, map_neg, LinearMap.neg_apply, sub_eq_add_neg]
    rfl
  have hfun : (fun r => X - C (κ * parameterPower F S.P' (parameterRestrict S.f lam)
      (map F S.M₁ S.P' S.l₁ (map F S.M₁' S.M₁ S.c (map F T.toGrp S.M₁' S.τ' τt))) * h * r)) =
      (fun r => X - C (κ * Complex.exp (complexParameterEval (characterLog F P (S.torusPoint τt) -
          characterLog F P (map F M P l (map F M' M c m))) lam) * r)) := by
    funext r
    rw [mul_assoc κ, hexp]
  rw [hfun] at hA
  exact hA

end Langlands.Global
