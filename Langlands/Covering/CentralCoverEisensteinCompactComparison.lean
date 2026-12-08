import Langlands.Covering.CentralCoverEisensteinRegularContinuity
import Langlands.Global.AdelicInducedRightTranslate

/-! # Finite comparison of covering Eisenstein and intertwining operators -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

section Linearity

variable {F : Type u} [Field F] [NumberField F]
  {G P H U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
  {p : P ⟶ G} {K L : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {I : Type w} (S : Finset I) (coef : I → ℂ) (φ : E → ℂ) (ψ : I → E → ℂ)
  (lam : ComplexCharacterParameter F P) (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- A finite expansion of the covering twist gives the same expansion of Eisenstein
series where the comparison terms are summable. -/
theorem coverEisensteinSeries_eq_finset_sum_of_twist
    (h : ∀ e, parameterTwist hK π φ lam e = ∑ i ∈ S, coef i * parameterTwist hL π (ψ i) lam e)
    (e : E) (hs : ∀ i ∈ S, Summable fun a : ParabolicRationalCosets F p =>
      parameterTwist hL π (ψ i) lam (σ a.out * e)) :
    eisensteinSeries hK π σ φ lam e = ∑ i ∈ S, coef i * eisensteinSeries hL π σ (ψ i) lam e := by
  have hterm (a : ParabolicRationalCosets F p) :
      parameterTwist hK π φ lam (σ a.out * e) =
        ∑ i ∈ S, coef i * parameterTwist hL π (ψ i) lam (σ a.out * e) := h _
  unfold eisensteinSeries
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · exact fun i hi => (hs i hi).mul_left (coef i)

/-- A finite expansion of the covering twist gives the same expansion of intertwining
integrals where the comparison integrands are integrable. -/
theorem coverIntertwiningIntegral_eq_finset_sum_of_twist
    (h : ∀ e, parameterTwist hK π φ lam e = ∑ i ∈ S, coef i * parameterTwist hL π (ψ i) lam e)
    (iU : U ⟶ P) (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (jH : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (e : E)
    (hi : ∀ i ∈ S, Integrable (intertwiningIntegrand hL π σ iU j jH n (ψ i) lam e)
      (intertwiningMeasure F p iU j (innerAdelicPoint F G n))) :
    intertwiningIntegral hK π σ iU j jH n φ lam e =
      ∑ i ∈ S, coef i * intertwiningIntegral hL π σ iU j jH n (ψ i) lam e := by
  have hterm (x : LeftCosetSpace (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G n))) :
      intertwiningIntegrand hK π σ iU j jH n φ lam e x =
        ∑ i ∈ S, coef i * intertwiningIntegrand hL π σ iU j jH n (ψ i) lam e x := h _
  unfold intertwiningIntegral
  simp_rw [hterm]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun i hiS => (hi i hiS).const_mul (coef i)

/-- The covering constant term commutes with finite linear combinations
of functions with integrable constant-term integrands. -/
theorem coverSubgroupConstantTerm_finset_sum
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (jH : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E) (e : E)
    (hi : letI : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
        Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
      ∀ i ∈ S, Integrable (fun x : AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j) =>
        ψ i (jH x.out * e))
        (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j))) :
    coverSubgroupConstantTerm j jH (fun x => ∑ i ∈ S, coef i * ψ i x) e =
      ∑ i ∈ S, coef i * coverSubgroupConstantTerm j jH (ψ i) e := by
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  unfold coverSubgroupConstantTerm
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun i hiS => (hi i hiS).const_mul (coef i)

end Linearity

/-- A finite source twist comparison transports the covering operator and the
twisted constant-term difference. Both acquire the same ratio of target heights. -/
def CoverEisensteinCompactComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left]
    (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (K L : Subgroup (AdelicGroupPoints F G))
    (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L)
    (hQK : IsIwasawaCompact q K) (hQL : IsIwasawaCompact q L)
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
    (jV : parabolicUnipotentImage F q iV →* E), IsUnipotentLift π σ _ jV →
    CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q))) →
    ∀ (I : Type w) (S : Finset I) (coef : I → ℂ) (φ : E → ℂ) (ψ : I → E → ℂ)
      (lam : ComplexCharacterParameter F P),
    (∀ e, parameterTwist hK π φ lam e = ∑ i ∈ S, coef i * parameterTwist hL π (ψ i) lam e) →
    let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
    (∀ i ∈ S, ∀ e, Summable fun d : ParabolicRationalCosets F p =>
      parameterTwist hL π (ψ i) lam (σ d.out * e)) →
    (∀ i ∈ S, ∀ e, Integrable (intertwiningIntegrand hL π σ iU (iV ≫ q) lift n (ψ i) lam e)
      (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G n))) →
    (∀ i ∈ S, Continuous (eisensteinSeries hL π σ (ψ i) lam)) →
    (∀ i ∈ S, IsLeftInvariantUnder σ.range (eisensteinSeries hL π σ (ψ i) lam)) →
    let mu := weylParameter l c π' lam
    let ratio := fun e => hQK.heightPower (-mu) (π e) * hQL.heightPower mu (π e)
    let opK := intertwiningOperator hK hQK π σ iU l iV jV c π' n φ lam
    let opL := fun i => intertwiningOperator hL hQL π σ iU l iV jV c π' n (ψ i) lam
    let ctK := coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hK π σ φ lam)
    let ctL := fun i => coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hL π σ (ψ i) lam)
    ∀ e : E, opK e = ratio e * ∑ i ∈ S, coef i * opL i e ∧
      hQK.heightPower (-mu) (π e) * ctK e - opK e =
        ratio e * ∑ i ∈ S, coef i * (hQL.heightPower (-mu) (π e) * ctL i e - opL i e)

theorem coverEisensteinCompactComparison : CoverEisensteinCompactComparisonStatement.{u, v, w} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ p _ iU l q _ iV _ π' n c K L hK hL hQK hQL E _ _ _
    π σ jV hjV hcompact I S coef φ ψ lam hTwist lift hsum hint hcont hinv mu ratio opK opL ctK ctL e
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iV ≫ q))) := hcompact
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  have hLift : IsUnipotentLift π σ _ lift :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
  have hheight : hQK.heightPower (-mu) (π e) = ratio e * hQL.heightPower (-mu) (π e) := by
    change _ = hQK.heightPower (-mu) (π e) * hQL.heightPower mu (π e) * hQL.heightPower (-mu) (π e)
    rw [mul_assoc, mul_comm (hQL.heightPower mu (π e)), hQL.heightPower_neg_mul mu, mul_one]
  have hI := coverIntertwiningIntegral_eq_finset_sum_of_twist (σ := σ) S coef φ ψ lam hK hL
    hTwist iU (iV ≫ q) lift n e (fun i hi => hint i hi e)
  have hop : opK e = ratio e * ∑ i ∈ S, coef i * opL i e := by
    dsimp only [opK, opL, intertwiningOperator]
    change hQK.heightPower (-mu) (π e) * intertwiningIntegral hK π σ iU (iV ≫ q) lift n φ lam e =
      ratio e * ∑ i ∈ S, coef i * (hQL.heightPower (-mu) (π e) *
        intertwiningIntegral hL π σ iU (iV ≫ q) lift n (ψ i) lam e)
    rw [hI, hheight]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hE : eisensteinSeries hK π σ φ lam = fun x => ∑ i ∈ S, coef i * eisensteinSeries hL π σ (ψ i) lam x :=
    funext fun x => coverEisensteinSeries_eq_finset_sum_of_twist S coef φ ψ lam hK hL hTwist x
      (fun i hi => hsum i hi x)
  have hCT : ctK e = ∑ i ∈ S, coef i * ctL i e := by
    dsimp only [ctK, ctL]
    rw [hE]
    exact coverSubgroupConstantTerm_finset_sum S coef (fun i => eisensteinSeries hL π σ (ψ i) lam)
      (iV ≫ q) lift e (fun i hi => integrable_coverSubgroupConstantTermIntegrand (iV ≫ q)
        hLift (hinv i hi) (hcont i hi) e)
  refine ⟨hop, ?_⟩
  rw [hCT, hop, hheight, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Langlands.Covering.CentralCover
