import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Covering.CentralCoverRationalUnipotentExtension
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.EisensteinConstantTerm.Core
import Langlands.Global.RepresentedAdelicSubgroupQuotient

/-! # Bruhat unfolding of covering constant terms

The constant term of a covering Eisenstein sum unfolds to integrals over the
rational stabilizer quotients. The measurable extension on the projection
group permits use of its rational-coset and quotient-measure calculation. -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

section Integrands

variable {F : Type u} [Field F] [NumberField F]
  {G P H : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E]

/-- Restriction of the rational splitting to the rational image of a subgroup. -/
def rationalImageLift (j : H ⟶ G) (σ : rationalSubgroup F G →* E) :
    rationalImage F j →* E :=
  σ.comp (Subgroup.inclusion (rationalImage_le_rationalSubgroup j))

/-- Evaluation at a representative of `(V(F) ∩ wP(F)w⁻¹) \ V(𝔸)` through the
unipotent and rational lifts. -/
def coverStabilizerIntegrand (p : P ⟶ G) (j : H ⟶ G)
    (σ : rationalSubgroup F G →* E)
    (jH : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (Φ : E → ℂ) (e : E)
    (x : LeftCosetSpace (stabilizerRationalSubgroup F p j (innerAdelicPoint F G w))) : ℂ :=
  Φ ((σ (rationalInnerPoint F G w))⁻¹ * jH (Quotient.out x) * e)

end Integrands

/-- The first unfolding of a covering constant term. Under a uniform bound on the
sum of absolute values over the radical orbit, each stabilizer integral has finite
integral of its norm. Their sums over the outer rational cosets converge and give
the constant term. -/
def CoverConstantTermBruhatStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P Q V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left]
    (p : P ⟶ G) (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left],
    LeviSubgroup.IsGeometricUnipotentRadical iV →
    ∀ (I : Type w) [Fintype I] (w : I → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)),
      IsDoubleCosetRepresentatives F q p w →
    ∀ (Q' : I → Subgroup (AdelicGroupPoints F G)),
      (∀ i, Q' i = (rationalImage F q ⊓ (rationalImage F p).map
        (MulAut.conj (innerAdelicPoint F G (w i))).toMonoidHom) ⊔ rationalImage F (iV ≫ q)) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let A := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jV : A →* E), IsUnipotentLift π σ A jV →
    ∀ (Φ : E → ℂ), Continuous Φ →
      (∀ z : rationalSubgroup F G, z.val ∈ rationalImage F p → ∀ e : E, Φ (σ z * e) = Φ e) →
    ∀ (e : E) (B : ℝ≥0∞), B ≠ ∞ →
      (∀ n : A, ∑' c : ParabolicRationalCosets F p,
        ‖Φ (σ (Quotient.out c) * (jV n * e))‖ₑ ≤ B) →
    let integrand := fun i y =>
      coverStabilizerIntegrand p (iV ≫ q) σ jV (w i) Φ (rationalImageLift q σ y * e)
    let measure := fun i => stabilizerMeasure F p (iV ≫ q) (innerAdelicPoint F G (w i))
    (∀ i (c : OuterCosets (rationalImage F q) (Q' i)),
      ∫⁻ x, ‖integrand i (Quotient.out c) x‖ₑ ∂measure i < ∞) ∧
    (∀ i, Summable fun c : OuterCosets (rationalImage F q) (Q' i) =>
      ∫ x, integrand i (Quotient.out c) x ∂measure i) ∧
    coverSubgroupConstantTerm (iV ≫ q) jV
      (fun y => ∑' c : ParabolicRationalCosets F p, Φ (σ (Quotient.out c) * y)) e =
      ∑ i, ∑' c : OuterCosets (rationalImage F q) (Q' i),
        ∫ x, integrand i (Quotient.out c) x ∂measure i

theorem coverConstantTermBruhat : CoverConstantTermBruhatStatement.{u, v, w} := by
  intro F _ _ G P Q V _ _ _ p q iV _ hV I _ w hw Q' hQ' E _ _ _ π σ hπ hσ A jV hjV
    Φ hΦ hΦP e B hB hsum integrand measure
  classical
  have : Countable (rationalSubgroup F G) := countable_rationalSubgroup_ambient
  have hClosed : IsClosed (A : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iV ≫ q)
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
      (SubgroupFunctor.range (iV ≫ q))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  obtain ⟨ψ, hψ, hvalue, hinv⟩ :=
    rationalUnipotentExtension (AdelicGroupPoints F G) E (rationalSubgroup F G) A
      hClosed σ jV hjV.continuous hjV.rational Φ hΦ e
  have hψP (z : AdelicGroupPoints F G) (hz : z ∈ rationalImage F p) (x : AdelicGroupPoints F G) :
      ψ (z * x) = ψ x :=
    hinv ⟨z, rationalImage_le_rationalSubgroup p hz⟩ (hΦP _ hz) x
  have hψsum (n : A) : ∑' c : ParabolicRationalCosets F p,
      ‖ψ ((c.out : rationalSubgroup F G).val * (n.val * 1))‖ₑ ≤ B := by
    simpa only [mul_one, hvalue, mul_assoc] using hsum n
  let integrandBase (i : I) (y : AdelicGroupPoints F G)
      (x : LeftCosetSpace (stabilizerRationalSubgroup F p (iV ≫ q) (innerAdelicPoint F G (w i)))) :=
    ψ ((innerAdelicPoint F G (w i))⁻¹ * (Quotient.out x : A).val * y)
  let R (i : I) (y : AdelicGroupPoints F G) := ∫ x, integrandBase i y x ∂measure i
  let Int (i : I) (y : AdelicGroupPoints F G) := ∫⁻ x, ‖integrandBase i y x‖ₑ ∂measure i < ∞
  obtain ⟨hInt, hR, hEq⟩ :=
    constantTerm_series_eq_of_measurable (q := q) (p := p) (iV := iV) hw Q' hQ'
      hV.1.isNormal hψ hψP 1 B hB hψsum R Int (fun _ _ h => ⟨h, rfl⟩)
  have hagree (i : I) (y : rationalImage F q) : integrandBase i y.val = integrand i y := by
    funext x
    let n : A := Quotient.out x
    let yF : rationalSubgroup F G := ⟨y.val, rationalImage_le_rationalSubgroup q y.property⟩
    let wi := rationalInnerPoint F G (w i)
    obtain ⟨y₀, hy₀⟩ := y.property
    change map F Q G q (rational F Q y₀) = y.val at hy₀
    let beta := conjAdelic q iV hV.1.isNormal (rational F Q y₀)
    have hbeta (a : A) : (beta a).val = (π (σ yF)) * a.val * (π (σ yF))⁻¹ := by
      rw [conjAdelic_coe, hσ yF]
      change map F Q G q (rational F Q y₀) * a.val * (map F Q G q (rational F Q y₀))⁻¹ =
        y.val * a.val * y.val⁻¹
      rw [hy₀]
    have hc (a : (AdelicGroupPoints.map F V G (iV ≫ q)).toMonoidHom.range) :
        (MulAut.conj (π (σ yF))).toMonoidHom a.val ∈ A := by
      change π (σ yF) * a.val * (π (σ yF))⁻¹ ∈ A
      rw [← hbeta a]
      exact (beta a).property
    have hft : LocallyOfFiniteType V.X.hom := by let := hV.1.smooth; infer_instance
    have hconj (a : A) : σ yF * jV a * (σ yF)⁻¹ = jV (beta a) := by
      refine (coverUnipotentConjugation F G V (iV ≫ q) hV.1.isUnipotent hft
        E π hπ A jV jV hjV.lift hjV.lift (σ yF) hc a).trans ?_
      exact congrArg jV (Subtype.ext (hbeta a).symm)
    have hprod : (wi⁻¹ * yF).val * (beta.symm n).val =
        (innerAdelicPoint F G (w i))⁻¹ * n.val * y.val := by
      have hn := hbeta (beta.symm n)
      rw [beta.apply_symm_apply, hσ yF] at hn
      change (innerAdelicPoint F G (w i))⁻¹ * y.val * (beta.symm n).val =
        (innerAdelicPoint F G (w i))⁻¹ * n.val * y.val
      rw [hn]
      change _ = (innerAdelicPoint F G (w i))⁻¹ * (y.val * (beta.symm n).val * y.val⁻¹) * y.val
      group
    change ψ ((innerAdelicPoint F G (w i))⁻¹ * n.val * y.val) =
      Φ ((σ wi)⁻¹ * jV n * (σ yF * e))
    rw [← hprod, hvalue, map_mul, map_inv]
    have hmove : σ yF * jV (beta.symm n) = jV n * σ yF := by
      have ha := hconj (beta.symm n)
      rw [beta.apply_symm_apply] at ha
      exact eq_mul_of_mul_inv_eq ha
    rw [mul_assoc (σ wi)⁻¹, hmove]
    simp only [mul_assoc]
  have hCT : subgroupConstantTerm F (iV ≫ q)
      (fun y => ∑' c : ParabolicRationalCosets F p, ψ ((c.out : rationalSubgroup F G).val * y)) 1 =
      coverSubgroupConstantTerm (iV ≫ q) jV
        (fun y => ∑' c : ParabolicRationalCosets F p, Φ (σ (Quotient.out c) * y)) e := by
    unfold subgroupConstantTerm coverSubgroupConstantTerm
    congr 1
    funext x
    simp only [mul_one]
    exact tsum_congr fun c => by simpa only [mul_assoc] using hvalue c.out (Quotient.out x)
  refine ⟨fun i c => ?_, fun i => ?_, ?_⟩
  · simpa only [mul_one, Int, hagree] using hInt i c
  · simpa only [mul_one, R, hagree] using hR i
  · simpa only [mul_one, R, hagree, hCT] using hEq

end Langlands.Covering.CentralCover
