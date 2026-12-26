import Langlands.Endoscopy.GenericIntertwining.ResidualExpansion
import Langlands.Endoscopy.GenericIntertwining.FramedValue

/-! # Completing the selected same-Levi entry on a positive line -/

noncomputable section
open Filter Topology MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

section General

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V] {M : Subgroup H}
    {K : Subgroup H} {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}

/-- Values on the excluded divisor are immaterial to a meromorphic entry. -/
theorem LeviParabolic.MeromorphicEntry.congr_away
    {J J' : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    (h : P.MeromorphicEntry Q K π J) (e : ℂ → ℂ) (he : AnalyticOnNhd ℂ e Set.univ)
    (hne : ∃ z, e z ≠ 0) (hJ : ∀ z, e z ≠ 0 → J' z = J z) :
    P.MeromorphicEntry Q K π J' := by
  obtain ⟨D, hd, ⟨t, ht⟩, h⟩ := h
  obtain ⟨s, hs⟩ := hne
  have h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D z ≠ 0 := by
    by_contra h₀
    have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), D z = 0 := h₀
    exact ht (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) t)
  have h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), e z ≠ 0 := by
    by_contra h₀
    have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), e z = 0 := h₀
    exact hs (congrFun (he.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) s)
  obtain ⟨z, hz, hz'⟩ := (h₂.and h₁).exists
  refine ⟨fun z => e z * D z, he.mul hd, ⟨z, mul_ne_zero hz hz'⟩, ?_⟩
  intro f hf
  obtain ⟨n, a, g, ha, hg, hfg⟩ := h f hf
  refine ⟨n, fun i z => e z * a i z, g, fun i => he.mul (ha i), hg, ?_⟩
  intro u hu
  obtain ⟨hu₁, hu₂⟩ := mul_ne_zero_iff.mp hu
  rw [hJ u hu₁, mul_smul, hfg u hu₂, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm

/-- Meromorphy at the other ordered pairs, without a condition on the
pair whose continuation will be constructed from the Weyl family. -/
def SameLeviFamily.OtherEntries (K : Subgroup H) (S : Set (LeviParabolic M))
    (π : ℂ → Representation ℂ M V) (L : ∀ z, SameLeviFamily M (π z))
    (P Q : LeviParabolic M) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ¬ (A = P ∧ B = Q) → A.MeromorphicEntry B K π (fun z => L z A B)

theorem SameLeviFamily.OtherEntries.complete {S : Set (LeviParabolic M)}
    {L : ∀ z, SameLeviFamily M (π z)} (h : OtherEntries K S π L P Q)
    (hp : P.MeromorphicEntry Q K π (fun z => L z P Q)) : MeromorphicOn K S π L := by
  intro A hA B hB
  by_cases h₀ : A = P ∧ B = Q
  · obtain ⟨rfl, rfl⟩ := h₀
    exact hp
  exact h A hA B hB h₀

end General

open Aubert.General

theorem framed_membership {H : Type*} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    {D D' : Parabolic H} (w : Lift D D') {I : Type*} {std : I → Parabolic H}
    (h : D ∈ Set.range std) (h' : D' ∈ Set.range std) :
    D.toLevi ∈ parabolicsWithLevi std D.M ∧ w.pullback ∈ parabolicsWithLevi std D.M := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := h'
  exact ArthurNormalization.arrow_parabolics std i j w

end Langlands.Endoscopy.GenericIntertwining

open scoped ValuativeRel
set_option maxHeartbeats 650000

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

section GeneralField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ α : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel

variable {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)} [MeasurableSpace F] [BorelSpace F]
    {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure F}

namespace IntegralFamily

variable {V : Type uW} [AddCommGroup V] [Module ℂ V]
    {π : ℂ → Representation ℂ (datum χ).M V}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]

/-- If the prescribed family uses the recovered entry on the regular domain,
there is no additional condition on it at the excluded parameters. -/
theorem presentation_of_regular (X : IntegralFamily T μ₀ w π) (hw : w.rep ∈ C.K)
    {S₀ : Set (LeviParabolic (datum χ).M)} (hs : (datum χ).toLevi ∈ S₀) (ht : w.pullback ∈ S₀)
    (ho : IsOpen X.start) (hne : X.start.Nonempty)
    (D : ℂ → ℂ) (hd : AnalyticOnNhd ℂ D Set.univ) (hd' : ∀ z, D z ≠ 0 ↔ X.domain z)
    (hB : ∃ B : ∀ z, ((datum χ).ind (π z)).IntertwiningMap (w.pullback.toParabolic.ind (π z)),
      (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup π B ∧
      ∀ z (hz : X.domain z), B z = w.toLeviIntegral (X.J z hz))
    {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    (hL : SameLeviFamily.OtherEntries C.K.toSubgroup S₀ π L (datum χ).toLevi w.pullback)
    (he : ∀ z (hz : X.domain z), L z (datum χ).toLevi w.pullback = w.toLeviIntegral (X.J z hz)) :
    ∃ ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1), X.LeviPresentation S₀ L ν := by
  obtain ⟨B, h, hb⟩ := hB
  refine X.presentation_of_entry hw hs ht (hL.complete ?_) (fun z hz => he z (X.regular z hz)) ho hne
  obtain ⟨z, hz⟩ := hne
  exact h.congr_away D hd ⟨z, (hd' z).mpr (X.regular z hz)⟩ fun u hu =>
    (he u ((hd' u).mp hu)).trans (hb u ((hd' u).mp hu)).symm

end IntegralFamily

namespace PositiveStep

variable {p : LiftProduct a b w}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uV} ℂ (levi χ)} {m : ℕ}
    {v σ : SignedPermutation m} {r : Root m} (X : PositiveStep C p Y A v σ r)

omit [MeasurableSpace F] [BorelSpace F] in
theorem denominator_analytic : AnalyticOnNhd ℂ (X.presentation.commonDenominator X.line) Set.univ :=
  ((X.line.regular_analytic X.presentation.left.presentation.denominator).mul
    (X.line.regular_analytic X.presentation.right.presentation.denominator)).mul
    (X.line.regular_analytic X.presentation.outer.presentation.denominator)

section Ordinary

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]

theorem levi_presentation {I : Type*} {std : I → Parabolic (RationalPoint F G.X)}
    (hs : datum χ ∈ Set.range std) (ht : datum ξ ∈ Set.range std)
    {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    (hL : SameLeviFamily.OtherEntries C.K.toSubgroup (parabolicsWithLevi std (datum χ).M)
      (lineSource Y A) L (datum χ).toLevi w.pullback)
    (he : ∀ z, (X.family T μ₀).domain z → L z (datum χ).toLevi w.pullback = X.leviEntry T μ₀ z) :
    ∃ ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1),
      (X.family T μ₀).LeviPresentation (parabolicsWithLevi std (datum χ).M) L ν := by
  obtain ⟨h₁, h₂⟩ := framed_membership w hs ht
  have h (z : ℂ) (hz : (X.family T μ₀).domain z) :
      X.leviEntry T μ₀ z = w.toLeviIntegral ((X.family T μ₀).J z hz) :=
    congrArg (w.toLeviIntegral (π := lineSource Y A z)) (X.unnormalized_eq T μ₀ z hz)
  exact (X.family T μ₀).presentation_of_regular X.hw h₁ h₂
    (X.presentation.isOpen.preimage X.line.continuous) X.converges.exists _ X.denominator_analytic
    (X.presentation.denominator_ne X.line) ⟨_, X.meromorphic_leviEntry T μ₀, h⟩ hL
    (fun z hz => (he z hz).trans (h z hz))

end Ordinary

variable {u₀ : Lift (datum ξ) (datum ξ)}
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]

/-- The self-lift entry is supplied by the positive residual chain. The
remaining ordered pairs belong to the original same-Levi family. -/
theorem residual_presentation (ε : Conjugator (datum ξ) (datum χ))
    (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} (X : PositiveStep C p₁ Y A v σ r)
    {I : Type*} {std : I → Parabolic (RationalPoint F G.X)} (hs : datum ξ ∈ Set.range std)
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    (hL : SameLeviFamily.OtherEntries C.K.toSubgroup (parabolicsWithLevi std (datum ξ).M)
      π L (datum ξ).toLevi u₀.pullback)
    (he : let Z := IntegralFamily.fromResidual ε u₀ (X.family T μ₀) hε hK hπ
          ∀ z (hz : Z.domain z),
            L z (datum ξ).toLevi u₀.pullback = u₀.toLeviIntegral (Z.J z hz)) :
    ∃ ν : Measure (WeylQuotient (datum ξ).N u₀.pullback.N 1),
      (IntegralFamily.fromResidual ε u₀ (X.family T μ₀) hε hK hπ).LeviPresentation
        (parabolicsWithLevi std (datum ξ).M) L ν := by
  obtain ⟨h₁, h₂⟩ := framed_membership u₀ hs hs
  have hw : u₀.rep ∈ C.K := by
    have h := C.K.mul_mem X.hw hK
    change u₀.rep * ε.rep⁻¹ * ε.rep ∈ C.K at h
    rwa [inv_mul_cancel_right] at h
  refine IntegralFamily.presentation_of_regular _ hw h₁ h₂ ?_ ?_ _ X.denominator_analytic ?_
    (IntegralFamily.fromResidual_entry ε u₀ (X.family T μ₀) hε hK hπ
      (X.unnormalized T μ₀) (X.unnormalized_eq T μ₀) (X.meromorphic_leviEntry T μ₀)) hL he
  · rw [IntegralFamily.fromResidual_start]
    exact X.presentation.isOpen.preimage X.line.continuous
  · rw [IntegralFamily.fromResidual_start]
    exact X.converges.exists
  · rw [IntegralFamily.fromResidual_domain]
    exact X.presentation.denominator_ne X.line

end PositiveStep
end CompactModel
end GeneralField

universe l₀ t₀ w₀

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting
set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {m : ℕ}
    {w : Lift (datum χ) (datum ξ)}
    {v σ : SignedPermutation m} {r : Root m}

open PairAssembly

namespace CompactModel.PositiveStep

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {g : Root m → List ShahidiGrade} {q : ℂ}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}
    {K₀ : Type l₀} [Field K₀] {BIdx : Type t₀} [Fintype BIdx] {SIdx : Type w₀}

section Ordinary

variable {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]

/-- The ordinary framed equation from the regular entry of the family. -/
theorem framed_value_of_entry (W : x.WeylWeights w d l K₀ BIdx SIdx)
    (hL : SameLeviFamily.OtherEntries C.K.toSubgroup (parabolicsWithLevi W.std (datum χ).M)
      (lineSource Y A) L (datum χ).toLevi w.pullback)
    (heq : ∀ z, (X.family T x.μ.val).domain z →
      L z (datum χ).toLevi w.pullback = X.leviEntry T x.μ.val z)
    (y : w.JacquetLine C.K.toSubgroup (lineSource Y A)) (hY : Y.point 0 = 1)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ y.S)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw q TorusLine.naturals)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup
      (parabolicsWithLevi W.std (datum χ).M) (lineSource Y A) L W.normalizer 0 R) :
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum χ).M)
      (lineSource Y A) L W.normalizer 0
    let Z := value y R W.base hY
    w.WhittakerEquation A.representation
      (w.normalizedOperator A.representation (R.reindex (lineSource_zero hY)) W.base)
      Z.source Z.target := by
  obtain ⟨ν, H⟩ := X.levi_presentation W.source W.target hL heq
  exact framed_value W H y hY h hl he hq hg chain hex

end Ordinary

variable {u₀ : Lift (datum ξ) (datum ξ)}
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]

/-- The original self-lift with the entry determined by the translated positive step. -/
theorem framed_exceptional_of_entry (W : x.WeylWeights u₀ d l K₀ BIdx SIdx)
    (ε : Conjugator (datum ξ) (datum χ)) (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    (hL : SameLeviFamily.OtherEntries C.K.toSubgroup (parabolicsWithLevi W.std (datum ξ).M)
      π L (datum ξ).toLevi u₀.pullback)
    (heq : let Z := IntegralFamily.fromResidual ε u₀ (X.family T x.μ.val) hε hK hπ
           ∀ z (hz : Z.domain z),
             L z (datum ξ).toLevi u₀.pullback = u₀.toLeviIntegral (Z.J z hz))
    (y : (ε.residual u₀).JacquetLine C.K.toSubgroup (lineSource Y A)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ y.S)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw q TorusLine.naturals)
    (hex : ∃ R, SameLeviFamily.IsNormalizedValue C.K.toSubgroup
      (parabolicsWithLevi W.std (datum ξ).M) π L W.normalizer 0 R) :
    let Z := FiberValue.reindex (w := ε.residual u₀) (ρ := y.ρ) (π := lineSource Y A 0)
      ⟨X.unnormalized T x.μ.val 0, y.Ω 0, y.Ωw 0⟩ (hπ 0)
    let R := SameLeviFamily.normalizedValue C.K.toSubgroup (parabolicsWithLevi W.std (datum ξ).M)
      π L W.normalizer 0
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) R W.base) Z.source
      (ε.target u₀ (π 0) Z.target) := by
  obtain ⟨ν, H⟩ := residual_presentation ε hε hK π hπ X W.source hL heq
  exact framed_exceptional W ε hε hK π hπ H y h hl he hq hg chain hex

end CompactModel.PositiveStep
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
