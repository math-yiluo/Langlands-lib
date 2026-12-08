import Langlands.Covering.CentralCoverGeometricUnfolding
import Langlands.Global.AdelicIntertwiningAutomorphyReduction

/-! # Target radical invariance of covering intertwining integrals -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

section Representatives

variable {F : Type u} [Field F] [NumberField F]
  {G P U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K) (iU : U ⟶ P) (j : V ⟶ G)
  [IsClosedImmersion j.hom.hom.left]
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}

/-- Evaluating the covering intertwining integrand on a coset can use any representative
of that coset. The difference between two representatives is lifted to a conjugate of
the source radical. -/
theorem coverIntertwiningIntegrand_mk
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) {φ : E → ℂ}
    (hφ : ∀ n e, φ (jU n * e) = φ e) (lam : ComplexCharacterParameter F P) (e : E)
    (y : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :
    intertwiningIntegrand hK π σ iU j jV w φ lam e
        (LeftCosetSpace.mk (intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)) y) =
      parameterTwist hK π φ lam ((σ (rationalInnerPoint F G w))⁻¹ * jV y * e) := by
  let wA := innerAdelicPoint F G w
  let Γ := intertwiningRationalSubgroup F p iU j wA
  let x := (LeftCosetSpace.mk Γ y).out
  let d := x * y⁻¹
  have hd : d ∈ Γ :=
    (LeftCosetSpace.mk_eq_mk_iff Γ y x).mp (LeftCosetSpace.mk_out Γ _).symm
  let a : parabolicUnipotentImage F p iU :=
    ⟨wA⁻¹ * d.val * wA, ((mem_intertwiningRationalSubgroup_iff F p iU j wA d).mp hd).2⟩
  have ha : wA * a.val * wA⁻¹ = d.val := by dsimp only [a]; group
  let wi := σ (rationalInnerPoint F G w)
  let : IsClosedImmersion (iU ≫ p).hom.hom.left :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  let : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
  let : Smooth U.X.hom := hU.1.smooth
  have hLift : wi * jU a * wi⁻¹ = jV d :=
    unipotentLift_conj_eq_on_intersection hπ (iU ≫ p) hU.1.isUnipotent j w
      (inferInstance : IsClosedImmersion j.hom.hom.left) (hσ (rationalInnerPoint F G w))
      hjU.lift hjV.lift a d ha
  have harg : wi⁻¹ * jV x * e = jU a * (wi⁻¹ * jV y * e) := by
    have hx : x = d * y := by dsimp only [d]; group
    rw [hx, map_mul, ← hLift]
    group
  change parameterTwist hK π φ lam (wi⁻¹ * jV x * e) = _
  rw [harg]
  simp only [parameterTwist, map_mul, hjU.lift a, hφ a]
  obtain ⟨z, hz⟩ := a.property
  change map F U G (iU ≫ p) z = a.val at hz
  rw [← hz, hK.heightPower_unipotent_mul hU.1.isUnipotent]

end Representatives

/-- A lifted target radical point acts on the covering intertwining integrand by
right translation on the quotient. The integral and integrability are preserved. -/
def CoverIntertwiningRadicalInvarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P U V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
    (j : V ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X),
    LeviSubgroup.IsGeometricUnipotentRadical iU →
    Smooth V.X.hom → ConnectedSpace V.X.left → IsUnipotent V →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
    ∀ (jU : Ua →* E) (jV : Va →* E), IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (φ : E → ℂ),
      (∀ n : Ua, ∀ e : E, φ (jU n * e) = φ e) →
    ∀ (lam : ComplexCharacterParameter F P) (y : Va) (e : E),
    let measure := intertwiningMeasure F p iU j (innerAdelicPoint F G w)
    intertwiningIntegral hK π σ iU j jV w φ lam (jV y * e) =
        intertwiningIntegral hK π σ iU j jV w φ lam e ∧
      (Integrable (intertwiningIntegrand hK π σ iU j jV w φ lam (jV y * e)) measure ↔
        Integrable (intertwiningIntegrand hK π σ iU j jV w φ lam e) measure)

theorem coverIntertwiningRadicalInvariance : CoverIntertwiningRadicalInvarianceStatement.{u, v} := by
  intro F _ _ G P U V _ _ _ _ p _ iU j _ w hU hVs hVc hVu E _ _ π σ hπ hσ
    Ua Va jU jV hjU hjV K hK φ hφ lam y e measure
  let wA := innerAdelicPoint F G w
  let Γ := intertwiningRationalSubgroup F p iU j wA
  have hΓ := isDiscrete_intertwiningRationalSubgroup F p iU j wA
  have hClosed : IsClosed (Va : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace Va := hClosed.locallyCompactSpace
  let : PolishSpace Va := hClosed.polishSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j hVs hVc hVu
  let ν := AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j)
  let : (Measure.haar : Measure Va).IsMulRightInvariant :=
    AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient F G
      (SubgroupFunctor.range j)
  let : ν.IsMulLeftInvariant := by
    dsimp only [ν, AdelicSubgroupPoints.normalizedHaarMeasure]; infer_instance
  let : ν.IsMulRightInvariant := by
    dsimp only [ν, AdelicSubgroupPoints.normalizedHaarMeasure]; infer_instance
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ hΓ
  have hmp : MeasurePreserving (LeftCosetSpace.rightTranslate Γ y) measure measure :=
    LeftCosetSpace.measurePreserving_rightTranslate_discrete Γ hΓ ν y
  have hemb : MeasurableEmbedding (LeftCosetSpace.rightTranslate Γ y) :=
    (LeftCosetSpace.rightTranslateHomeomorph Γ y).measurableEmbedding
  have hcomp (x : LeftCosetSpace Γ) :
      intertwiningIntegrand hK π σ iU j jV w φ lam e (LeftCosetSpace.rightTranslate Γ y x) =
        intertwiningIntegrand hK π σ iU j jV w φ lam (jV y * e) x := by
    refine Quotient.inductionOn x (fun v => ?_)
    change intertwiningIntegrand hK π σ iU j jV w φ lam e
        (LeftCosetSpace.rightTranslate Γ y (LeftCosetSpace.mk Γ v)) =
      intertwiningIntegrand hK π σ iU j jV w φ lam (jV y * e) (LeftCosetSpace.mk Γ v)
    rw [LeftCosetSpace.rightTranslate_mk,
      coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hjV hU hφ,
      coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hjV hU hφ]
    simp only [map_mul, mul_assoc]
    rfl
  have heq : intertwiningIntegrand hK π σ iU j jV w φ lam (jV y * e) =
      intertwiningIntegrand hK π σ iU j jV w φ lam e ∘ LeftCosetSpace.rightTranslate Γ y :=
    funext fun x => (hcomp x).symm
  constructor
  · unfold intertwiningIntegral
    rw [heq]
    exact hmp.integral_comp hemb _
  · rw [heq]
    exact hmp.integrable_comp_emb hemb

end Langlands.Covering.CentralCover
