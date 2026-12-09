import Langlands.Covering.CentralCoverIntertwiningRationalLevi
import Langlands.Global.IntertwiningDifference.RationalLevi

/-! # The distinguished term of the covering constant-term formula -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

section ConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
  {E : Type v} [Group E]

/-- Averaging an invariant function over a compact rational quotient with normalized
measure gives the function itself. -/
theorem coverSubgroupConstantTerm_eq_self
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j))]
    (jH : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    {φ : E → ℂ} (hφ : ∀ n e, φ (jH n * e) = φ e) :
    coverSubgroupConstantTerm j jH φ = φ := by
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsProbabilityMeasure
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  funext e
  unfold coverSubgroupConstantTerm
  simp_rw [hφ]
  simp

end ConstantTerm

section RationalInvariance

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- The covering intertwining integral is invariant under the lift of any rational point
of the target parabolic. -/
theorem coverIntertwiningIntegral_rational_mul
    (hw : IsWeylConjugation p l q l' w c)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (lam : ComplexCharacterParameter F P) (y : rationalImage F q) (e : E) :
    intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam (rationalImageLift q σ y * e) =
      intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam e := by
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨v, rfl⟩, hy⟩ :=
    exists_rationalImage_levi_mul_radical l' iV hmulQ y.property
  let mA := map F M' G (l' ≫ q) (rational F M' m)
  let vA := map F V G (iV ≫ q) (rational F V v)
  let mF : rationalSubgroup F G := ⟨mA, rationalImage_le_rationalSubgroup (l' ≫ q) ⟨m, rfl⟩⟩
  let vF : rationalSubgroup F G := ⟨vA, rationalImage_le_rationalSubgroup (iV ≫ q) ⟨v, rfl⟩⟩
  let vV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) :=
    ⟨vA, ⟨rational F V v, rfl⟩⟩
  have hLift : rationalImageLift q σ y = σ mF * jV vV := by
    change σ (⟨y.val, rationalImage_le_rationalSubgroup q y.property⟩ : rationalSubgroup F G) = _
    rw [show (⟨y.val, rationalImage_le_rationalSubgroup q y.property⟩ : rationalSubgroup F G) =
      mF * vF from Subtype.ext hy, map_mul, hjV.rational vV vF.property]
  have hφU (n : parabolicUnipotentImage F p iU) (x : E) : φ (jU n * x) = φ x :=
    hφ _ (Subgroup.mem_sup_left ⟨n, rfl⟩) x
  rw [hLift, mul_assoc]
  have hLevi := (coverIntertwiningRationalLeviInvariance F G P M U Q M' V p iU l q iV l' w c
    hw hU hl hV E π σ hπ hσ jU jV hjU hjV K hK φ hφ lam m (jV vV * e)).1
  exact hLevi.trans (coverIntertwiningRadicalInvariance F G P U V p iU (iV ≫ q) w hU
    hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent E π σ hπ hσ
    jU jV hjU hjV K hK φ hφU lam vV e).1

end RationalInvariance

/-- In the distinguished Weyl term the inner parabolic and outer parabolic equal the
original source and target. The term in the covering constant-term formula is the
covering intertwining integral. -/
def CoverConstantTermIdentitySummandStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    [IsAffine U.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsWeylConjugation p l q l' w c →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jU : Ua →* E) (jV : Va →* E), IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
    ∀ (p₁ : P ⟶ G) [IsClosedImmersion p₁.hom.hom.left] [IsClosedImmersion (iU ≫ p₁).hom.hom.left]
      (q₁ : Q ⟶ G) [IsClosedImmersion (iV ≫ q₁).hom.hom.left], p₁ = p → q₁ = q →
    let Ua₁ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p₁))
    let Va₁ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q₁))
    ∀ (jU₁ : Ua₁ →* E) (jV₁ : Va₁ →* E), IsUnipotentLift π σ Ua₁ jU₁ → IsUnipotentLift π σ Va₁ jV₁ →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK₁ : IsIwasawaCompact p₁ K) (φ : E → ℂ),
      IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    ∀ (lam lam₁ : ComplexCharacterParameter F P), lam₁ = lam → ∀ e : E,
      (∑' d : RelativeRationalCosets F q₁ q,
          intertwiningIntegral hK₁ π σ iU (iV ≫ q₁) jV₁ w
            (coverSubgroupConstantTerm (iU ≫ p₁) jU₁ φ) lam₁ (rationalImageLift q σ d.out * e)) =
        intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam e

theorem coverConstantTermIdentitySummand : CoverConstantTermIdentitySummandStatement.{u, v} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ p _ iU l q iV _ l' w c hw hU hl hV hmulQ
    E _ _ π σ hπ hσ Ua Va jU jV hjU hjV p₁ _ _ q₁ _ hp₁ hq₁
    Ua₁ Va₁ jU₁ jV₁ hjU₁ hjV₁ K hK hK₁ φ hφ lam lam₁ hlam e
  subst p₁ q₁ lam₁
  let : Smooth U.X.hom := hU.1.smooth
  let : Smooth V.X.hom := hV.1.smooth
  have hUeq : jU₁ = jU := by
    have h := unipotentLift_eq_of_le hπ (iU ≫ p) hU.1.isUnipotent
      (show Ua₁ ≤ Ua from le_rfl) hjU₁.lift hjU.lift
    exact h.trans (by ext n; rfl)
  have hVeq : jV₁ = jV := by
    have h := unipotentLift_eq_of_le hπ (iV ≫ q) hV.1.isUnipotent
      (show Va₁ ≤ Va from le_rfl) hjV₁.lift hjV.lift
    exact h.trans (by ext n; rfl)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iU ≫ p))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU ≫ p) hU.1.smooth
      hU.1.connectedSpace hU.1.isUnipotent
  have hCT : coverSubgroupConstantTerm (iU ≫ p) jU₁ φ = φ :=
    coverSubgroupConstantTerm_eq_self (iU ≫ p) jU₁
      (fun n x => by rw [hUeq]; exact hφ _ (Subgroup.mem_sup_left ⟨n, rfl⟩) x)
  have hsub : Subsingleton (RelativeRationalCosets F q q) := by
    constructor
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    rw [Subgroup.mem_subgroupOf]
    exact (b * a⁻¹).property
  let d₀ : RelativeRationalCosets F q q := Quotient.mk _ 1
  simp_rw [hCT, hVeq]
  rw [tsum_eq_single d₀ (fun d hd => absurd (Subsingleton.elim d d₀) hd)]
  exact coverIntertwiningIntegral_rational_mul hK hw hU hl hV hmulQ hπ hσ hjU hjV hφ lam d₀.out e

end Langlands.Covering.CentralCover
