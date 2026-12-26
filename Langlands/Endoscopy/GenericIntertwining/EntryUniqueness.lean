import Langlands.Endoscopy.GenericIntertwining.FramedGerm

/-! # A same-Levi entry is determined by an accumulating overlap -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining

open RationalWeyl

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup H}

namespace LeviParabolic.MeromorphicEntry

variable {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {J J' : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}

/-- A single exceptional set valid for all flat inputs and all compact
restriction tests, discrete near every parameter. -/
def UniformTests (P Q : LeviParabolic M) (K : Subgroup H) (π : ℂ → Representation ℂ M V)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))) : Prop :=
    ∃ d : ℂ → ℂ, (∀ q, ∀ᶠ z in 𝓝[≠] q, d z ≠ 0) ∧
      ∀ f : ∀ z, P.toParabolic.sections (π z), P.Flat K π f →
        AnalyticQuotient (D := fun z => d z ≠ 0)
          (fun z _ => Q.toParabolic.restrictTo K (π z) (J z (f z)))

/-- The exceptional set for compact restrictions can be taken independent
of the flat source section and the scalar test. -/
theorem quotients (h : P.MeromorphicEntry Q K π J) : UniformTests P Q K π J := by
  obtain ⟨d, hd, ⟨t, ht⟩, h⟩ := h
  refine ⟨d, ?_, ?_⟩
  · intro q
    by_contra hn
    have hf : ∃ᶠ z in 𝓝[≠] q, d z = 0 := hn
    exact ht (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) t)
  intro f hf l
  obtain ⟨n, a, g, ha, hg, he⟩ := h f hf
  let v (i : Fin n) := Q.toParabolic.restrictTo K (π 0) (g i 0)
  refine ⟨fun z => ∑ i, a i z * l (v i), d, ?_, hd, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ => (ha i z hz).mul analyticAt_const
  intro z hz
  have eq (i : Fin n) : Q.toParabolic.restrictTo K (π z) (g i z) = v i :=
    funext fun k => hg i z 0 _ k.property
  have hm : d z • Q.toParabolic.restrictTo K (π z) (J z (f z)) = ∑ i, a i z • v i := by
    rw [← map_smul, he z hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, eq i]
  exact ⟨hz, by simpa only [map_smul, map_sum, smul_eq_mul] using congrArg l hm⟩

/-- Two continued entries with the same values on an accumulating set
agree on a punctured neighborhood of each parameter, as operators. -/
theorem eq_of_overlap (h : P.MeromorphicEntry Q K π J) (h' : P.MeromorphicEntry Q K π J')
    (hf : P.HasFlatExtensions K π)
    (hi : ∀ g : H, ∃ (p : Q.toParabolic.P) (k : K), g = p.val * k.val)
    {s : ℂ} (he : ∃ᶠ z in 𝓝[≠] s, J z = J' z) (q : ℂ) :
    ∀ᶠ z in 𝓝[≠] q, J z = J' z := by
  obtain ⟨d, hd, u⟩ := h.quotients
  obtain ⟨e, he', v⟩ := h'.quotients
  filter_upwards [hd q, he' q] with z hz hz'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  obtain ⟨g, hg, rfl⟩ := hf z f
  apply Q.toParabolic.restrictTo_injective K hi
  refine (u g hg).eq_of_overlap (v g hg) (s := s) ?_ z hz hz'
  refine (he.and_eventually ((hd s).and (he' s))).mono ?_
  rintro t ⟨ht, ht₁, ht₂⟩
  exact ⟨ht₁, ht₂, by rw [ht]⟩

end LeviParabolic.MeromorphicEntry

variable {D E : Parabolic H}

omit [LocallyCompactSpace H] [NonarchimedeanGroup H] in
/-- Pull the target Iwasawa decomposition back by a compact representative. -/
theorem Conjugator.iwasawa_source (ε : Conjugator D E) (hk : ε.rep ∈ K)
    (hi : ∀ g : H, ∃ (p : E.P) (k : K), g = p.val * k.val)
    (g : H) : ∃ (p : D.P) (k : K), g = p.val * k.val := by
  obtain ⟨p, k, h⟩ := hi (ε.rep * g)
  have hp : ε.rep⁻¹ * p.val * ε.rep ∈ D.P := by
    rw [ε.parabolic, mul_assoc ε.rep, mul_inv_cancel_right, mul_inv_cancel_left]
    exact p.property
  refine ⟨⟨_, hp⟩, ⟨ε.rep⁻¹ * k.val, K.mul_mem (K.inv_mem hk) k.property⟩, ?_⟩
  change g = ε.rep⁻¹ * p.val * ε.rep * (ε.rep⁻¹ * k.val)
  rw [mul_assoc _ ε.rep, mul_inv_cancel_left, mul_assoc, ← h, inv_mul_cancel_left]

theorem Lift.germ_of_overlap (w : Lift D E) (hw : w.rep ∈ K)
    {π : ℂ → Representation ℂ D.M V}
    {B B' : ∀ z, (D.ind (π z)).IntertwiningMap (w.pullback.toParabolic.ind (π z))}
    (hi : ∀ g : H, ∃ (p : E.P) (k : K), g = p.val * k.val)
    (hl : ∀ z (f : D.sections (π z)), ∃ g : ∀ t, D.sections (π t), Flat D K π g ∧ g z = f)
    (hB : D.toLevi.MeromorphicEntry w.pullback K π B)
    (hB' : D.toLevi.MeromorphicEntry w.pullback K π B')
    {s : ℂ} (he : ∃ᶠ z in 𝓝[≠] s, B z = B' z) (q : ℂ) :
    ∀ᶠ z in 𝓝[≠] q, B z = B' z := by
  refine hB.eq_of_overlap hB' ?_ (w.transports_pullback.conjugator.iwasawa_source hw hi) he q
  intro z f
  obtain ⟨g, hg, hgf⟩ := hl z f
  exact ⟨g, fun z t k hk => (hg z k hk).trans (hg t k hk).symm, hgf⟩

theorem Conjugator.meromorphic_aligned (ε : Conjugator D E) (w : Lift D D) (hK : ε.rep ∈ K)
    {π : ℂ → Representation ℂ D.M V} {τ : ℂ → Representation ℂ E.M V}
    (hπ : ∀ z, τ z = ε.toLift.act (π z))
    (J : ∀ z, (E.ind (τ z)).IntertwiningMap (D.ind ((ε.residual w).act (τ z))))
    (h : E.toLevi.MeromorphicEntry (ε.residual w).pullback K τ
      (fun z => (ε.residual w).toLeviIntegral (J z))) :
    D.toLevi.MeromorphicEntry w.pullback K π (fun z => ε.alignedEntry w (π z) (hπ z) (J z)) := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  exact ε.meromorphic_translate w (π := π) hK J h

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.GenericIntertwining
universe u v
open QuotientIntegration WeylProductCoordinates

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open MeasureTheory

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]

variable {w : Lift (datum χ) (datum ψ)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    {μ₀ : AdditiveHaarMeasure k}

namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {π : ℂ → Representation ℂ (datum χ).M V}
    (X : IntegralFamily T μ₀ w π)
    {B B' : ∀ z, ((datum χ).ind (π z)).IntertwiningMap (w.pullback.toParabolic.ind (π z))}

/-- Equality of meromorphic entries can be tested against the Weyl integral
on an accumulating subset of the convergence region. -/
theorem germ_of_level (hw : w.rep ∈ C.K)
    (hν : ∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν)
    (hm : ν (w.leviPatch C.K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w)
    (hB : (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup π B)
    (hB' : (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup π B')
    (hJ : ∀ z (hz : X.domain z), B' z = w.toLeviIntegral (X.J z hz))
    {s : ℂ} (he : ∃ᶠ z in 𝓝[≠] s, z ∈ X.start ∧
      (datum χ).toLevi.Realizes w.pullback (π z) ν (B z)) (q : ℂ) :
    ∀ᶠ z in 𝓝[≠] q, B z = B' z := by
  refine w.germ_of_overlap (K := C.K.toSubgroup) (π := π) hw (C.iwasawa ψ) X.lifts
    hB hB' (s := s) ?_ q
  refine he.mono ?_
  rintro z ⟨hz, h⟩
  rw [hJ z (X.regular z hz)]
  have h₀ := (T.integrates_iff_realizes w X.source X.target μ₀ (π z) _ _
    (QuotientMass.of_levi hw hν hm)).mp (X.integral z hz)
  exact (w.realizes_iff_toLeviIntegral _ ⟨w.transports_pullback.quotient.measurable, rfl⟩ h₀
    (levi_isClosed χ) (X.smooth z) (B z)).mp h

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining

open scoped ValuativeRel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW l₀ t₀ w₀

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

open InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {m : ℕ} {w : Lift (datum χ) (datum ξ)}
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

open QuotientIntegration WeylProductCoordinates

/-- Ordinary specialization from the selected integral on an accumulating set. -/
theorem framed_value_of_integral (W : x.WeylWeights w d l K₀ BIdx SIdx)
    {L : ∀ z, SameLeviFamily (datum χ).M (lineSource Y A z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    (hν : ∀ a : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel a) ν ν)
    (hm : ν (w.leviPatch C.K.toSubgroup) = x.μ.val.measure (𝒪[E.field] : Set E.field) ^ inversionDimension w)
    (hL : (datum χ).toLevi.MeromorphicEntry w.pullback C.K.toSubgroup (lineSource Y A)
      (fun z => L z (datum χ).toLevi w.pullback))
    {s : ℂ} (hi : ∃ᶠ z in 𝓝[≠] s, z ∈ (X.family T x.μ.val).start ∧
      (datum χ).toLevi.Realizes w.pullback (lineSource Y A z) ν (L z (datum χ).toLevi w.pullback))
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
  refine framed_value_of_germ W ?_ y hY h hl he hq hg chain hex
  refine (X.family T x.μ.val).germ_of_level X.hw hν hm hL (X.meromorphic_leviEntry T x.μ.val)
    ?_ hi 0
  intro z hz
  exact congrArg (w.toLeviIntegral (π := lineSource Y A z)) (X.unnormalized_eq T x.μ.val z hz)

/-- The aligned entry agrees with the translated family on its regular domain. -/
theorem aligned_eq (ε : Conjugator (datum ξ) (datum χ)) (u₀ : Lift (datum ξ) (datum ξ))
    (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    {π : ℂ → Representation ℂ (datum ξ).M A} {τ : ℂ → Representation ℂ (datum χ).M A}
    (hπ : ∀ z, τ z = ε.toLift.act (π z))
    (I : IntegralFamily T x.μ.val (ε.residual u₀) τ)
    (J : ∀ z, ((datum χ).ind (τ z)).IntertwiningMap ((datum ξ).ind ((ε.residual u₀).act (τ z))))
    (hJ : ∀ z (hz : I.domain z), J z = I.J z hz) :
    let Z := IntegralFamily.fromResidual ε u₀ I hε hK hπ
    ∀ z (hz : Z.domain z), ε.alignedEntry u₀ (π z) (hπ z) (J z) = u₀.toLeviIntegral (Z.J z hz) := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  intro Z z hz
  exact congrArg (fun m => u₀.toLeviIntegral (ε.translate u₀ (π z) m)) (hJ z hz)

/-- The exceptional equation from the invariant measure and the integral of the
original self-lift. The residual entry is constructed from the positive step. -/
theorem framed_exceptional_of_integral {u₀ : Lift (datum ξ) (datum ξ)}
    (W : x.WeylWeights u₀ d l K₀ BIdx SIdx)
    (ε : Conjugator (datum ξ) (datum χ)) (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {L : ∀ z, SameLeviFamily (datum ξ).M (π z)}
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    [BorelSpace (WeylQuotient (datum ξ).N u₀.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum ξ).N u₀.pullback.N 1)}
    (hν : ∀ a : u₀.pullback.N, MeasurePreserving (rightTranslate u₀.leviKernel a) ν ν)
    (hm : ν (u₀.leviPatch C.K.toSubgroup) = x.μ.val.measure (𝒪[E.field] : Set E.field) ^ inversionDimension u₀)
    (hL : (datum ξ).toLevi.MeromorphicEntry u₀.pullback C.K.toSubgroup π
      (fun z => L z (datum ξ).toLevi u₀.pullback))
    {s : ℂ} (hi : ∃ᶠ z in 𝓝[≠] s, z ∈ (X.family T x.μ.val).start ∧
      (datum ξ).toLevi.Realizes u₀.pullback (π z) ν (L z (datum ξ).toLevi u₀.pullback))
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
  refine framed_exceptional_of_germ W ε hK π hπ ?_ y h hl he hq hg chain hex
  have hw : u₀.rep ∈ C.K := by
    have hk := C.K.mul_mem X.hw hK
    change u₀.rep * ε.rep⁻¹ * ε.rep ∈ C.K at hk
    rwa [inv_mul_cancel_right] at hk
  refine (IntegralFamily.fromResidual ε u₀ (X.family T x.μ.val) hε hK hπ).germ_of_level
    hw hν hm hL (ε.meromorphic_aligned u₀ hK hπ (X.unnormalized T x.μ.val)
      (X.meromorphic_leviEntry T x.μ.val)) (aligned_eq (x := x) ε u₀ hε hK hπ (X.family T x.μ.val)
      (X.unnormalized T x.μ.val) (X.unnormalized_eq T x.μ.val)) (s := s) ?_ 0
  rw [IntegralFamily.fromResidual_start]
  exact hi

end CompactModel.PositiveStep
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
