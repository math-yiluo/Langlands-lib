import Langlands.Endoscopy.GenericIntertwining.ResidualMass
import Langlands.Endoscopy.GenericIntertwining.NormalizedTranslation
import Langlands.Endoscopy.GenericIntertwining.NormalizedStepProof

/-! # Identifying the original normalized lift by continuation at zero -/

open Filter Topology
noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

section General

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {P Q D : Parabolic H}

/-- Regularity and scaling on the common model, independent of any choice of
Whittaker functionals. Only the same-Levi operator for the given pair occurs. -/
structure Lift.RegularScaling (w : Lift P Q) (K : Subgroup H) (π : ℂ → Representation ℂ P.M V)
    (domain : ℂ → Prop) (J : ∀ z, domain z → (P.ind (π z)).IntertwiningMap (Q.ind (w.act (π z))))
    (ratio : ℂ → ℂ) (R : ∀ z, SameLeviFamily P.M (π z)) (κ : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ κ 0
  regular : ∀ f : ∀ z, P.sections (π z),
    Flat P K π f →
      ∀ (x : H) (l : Module.Dual ℂ V), AnalyticAt ℂ (fun z =>
        l (w.pullback.toParabolic.eval (π z)
          (R z P.toLevi w.pullback (f z)) x)) 0
  scaling : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ hz : domain z,
    ∀ f : P.sections (π z),
      w.normalizedOperator (π z) (R z) (κ z) f = ratio z • J z hz f

variable {w : Lift P Q} {K : Subgroup H} {π : ℂ → Representation ℂ P.M V}
    {S S' : ℂ → Prop} {J : ∀ z, S z → (P.ind (π z)).IntertwiningMap (Q.ind (w.act (π z)))}
    {r r' : ℂ → ℂ} {R : ∀ z, SameLeviFamily P.M (π z)} {κ κ' : ℂ → ℂ}

theorem RationalWeyl.CompactModel.PositiveStep.NormalizingData.regularScaling [MeasurableSpace H]
    (N : RationalWeyl.CompactModel.PositiveStep.NormalizingData w K π S J r) :
    w.RegularScaling K π S J r N.R N.κ := ⟨N.analytic, N.regular, N.scaling⟩

theorem Lift.RegularScaling.test (h : w.RegularScaling K π S J r R κ)
    (f : ∀ z, P.sections (π z)) (hf : Flat P K π f) (g : H) (l : Module.Dual ℂ V) :
    AnalyticAt ℂ (fun z => l (Q.eval (w.act (π z))
      (w.normalizedOperator (π z) (R z) (κ z) (f z)) g)) 0 :=
  normalizedRegularity K w π R κ 0 h.analytic (fun t ht => h.regular t (fun z => ht z 0))
    f (fun z z' x hx => (hf z x hx).trans (hf z' x hx).symm) g l

/-- Equal ratios and the integral translation rule at accumulating regular
parameters suffice. Neither unnormalized operator needs a value at zero. -/
theorem Conjugator.normalized_at_zero (ε : Conjugator P D) (hK : ε.rep ∈ K)
    {L : ∀ z, S' z → (D.ind (ε.toLift.act (π z))).IntertwiningMap
      (Q.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    {R' : ∀ z, SameLeviFamily D.M (ε.toLift.act (π z))}
    (hR : w.RegularScaling K π S J r R κ)
    (hR' : (ε.residual w).RegularScaling K (fun z => ε.toLift.act (π z)) S' L r' R' κ')
    (hf₀ : ∀ v : P.sections (π 0), ∃ f : ∀ t, P.sections (π t), Flat P K π f ∧ f 0 = v)
    (ho : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∃ (hz : S z) (hy : S' z),
      r z = r' z ∧ J z hz = ε.translate w (π z) (L z hy)) :
    w.normalizedOperator (π 0) (R 0) (κ 0) = ε.translate w (π 0)
      ((ε.residual w).normalizedOperator (ε.toLift.act (π 0)) (R' 0) (κ' 0)) := by
  apply DFunLike.ext
  intro v
  obtain ⟨f, hf, rfl⟩ := hf₀ v
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change Q.eval (w.act (π 0)) (w.normalizedOperator (π 0) (R 0) (κ 0) (f 0)) g =
    Q.eval (w.act (π 0)) (ε.translate w (π 0) _ (f 0)) g
  rw [ε.translate_eval]
  apply eq_of_forall_dual_eq
  intro l
  have ht := hR.test f hf g l
  have hu := hR'.test (fun z => ε.left (π z) (f z)) (ε.flat hK hf) g l
  refine tendsto_nhds_unique_of_frequently_eq (ht.continuousAt.continuousWithinAt
    (s := {0}ᶜ)) hu.continuousAt.continuousWithinAt ?_
  refine (ho.and_eventually (hR.scaling.and hR'.scaling)).mono ?_
  rintro z ⟨⟨hz, hy, hratio, hJ⟩, hs, hs'⟩
  rw [hs hz, hs' hy, hratio, hJ]
  exact congrArg (fun x => l (r' z • x)) (ε.translate_eval w (π z) (L z hy) (f z) g)

theorem SameLeviFamily.reindex_trans {M : Subgroup H} {σ τ υ : Representation ℂ M V}
    (B : SameLeviFamily M σ) (h : σ = τ) (e : τ = υ) :
    (B.reindex h).reindex e = B.reindex (h.trans e) := by
  subst τ υ
  rfl

namespace RationalWeyl.FiberValue

theorem exceptional_of_translate {U : Subgroup H} {ρ : U →* ℂˣ}
    (ε : Conjugator P Q) (u₀ : Lift P P) (π : Representation ℂ P.M V)
    {τ τ' : Representation ℂ Q.M V} (Z : FiberValue (ε.residual u₀) ρ τ)
    (e : τ = τ') (h : τ = ε.toLift.act π)
    (L : (P.ind π).IntertwiningMap (P.ind (u₀.act π)))
    (B : SameLeviFamily Q.M τ) (c : ℂ)
    (hz : Z.R = (ε.residual u₀).normalizedOperator τ B c)
    (he : (Z.reindex e).Equation)
    (ht : L = ε.translate u₀ π ((ε.residual u₀).normalizedOperator
      (ε.toLift.act π) (B.reindex h) c)) :
    let Y := (Z.reindex e).reindex (e.symm.trans h)
    u₀.ExceptionalEquation ε π L Y.source (ε.target u₀ π Y.target) := by
  subst τ'
  have hZ : Z.Equation := he
  rw [ht, ← Z.reindex_normalized h B c hz]
  exact exceptional ε u₀ π (Z.reindex h) (Z.reindex_equation h hZ)

end RationalWeyl.FiberValue

end General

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


variable (ε : Conjugator (datum χ) (datum ψ)) (w : Lift (datum χ) (datum ξ))


namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {π : ℂ → Representation ℂ (datum χ).M V} {τ : ℂ → Representation ℂ (datum ψ).M V}
    {r r' κ κ' : ℂ → ℂ} {R : ∀ z, SameLeviFamily (datum χ).M (π z)}
    {R' : ∀ z, SameLeviFamily (datum ψ).M (τ z)}

/-- Compare normalized values for two independently specified integral
families. The identification of the source actions may be propositional. -/
theorem normalized_eq_translate (X : IntegralFamily T μ₀ w π)
    (Y : IntegralFamily T μ₀ (ε.residual w) τ)
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K) (hπ : ∀ z, τ z = ε.toLift.act (π z))
    {s : ℂ} (ho : ∃ᶠ z in 𝓝[≠] s, z ∈ X.start ∧ z ∈ Y.start)
    (hr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), X.domain z ∧ Y.domain z ∧ r z = r' z)
    (hR : w.RegularScaling C.K.toSubgroup π X.domain X.J r R κ)
    (hR' : (ε.residual w).RegularScaling C.K.toSubgroup τ Y.domain Y.J r' R' κ') :
    w.normalizedOperator (π 0) (R 0) (κ 0) = ε.translate w (π 0)
      ((ε.residual w).normalizedOperator (ε.toLift.act (π 0)) ((R' 0).reindex (hπ 0)) (κ' 0)) := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  refine ε.normalized_at_zero hK hR hR' (X.lifts 0) ?_
  exact hr.mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2,
    eq_translate_of_overlap ε w X Y hε hK ho z hz.1 hz.2.1⟩

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 500000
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

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open ClassicalTable SignedPermutation HarmonicAnalysis CommonLeviSplitting
set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)}
    {v σ : SignedPermutation m} {r : Root m}

open PairAssembly

namespace CompactModel.PositiveStep.Specialization

variable {x : PairAssembly.{u,uV} F E m} {d : Direction m} {l : List (Root m)}
    {B : ArthurLine (InversionField F E)} {g : Root m → List ShahidiGrade} {q : ℂ}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {p₀ : LiftProduct a b w} {T : C.IntegralLift}
    {Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ)}
    {A : SmoothRep.{0,u,uW} ℂ (levi χ)} {X : PositiveStep C p₀ Y A v σ r}

/-- The original normalized self-lift, compared via the two counted integrals.
The residual chain supplies the equation and the second initial region. -/
theorem exceptional_of_integrals (ε : Conjugator (datum ξ) (datum χ)) (u₀ : Lift (datum ξ) (datum ξ))
    (π : ℂ → Representation ℂ (datum ξ).M A)
    (hπ : ∀ z, lineSource Y A z = ε.toLift.act (π z))
    (hε : moved ξ ε.rep = χ) (hK : ε.rep ∈ C.K)
    {p₁ : LiftProduct a b (ε.residual u₀)} {X : PositiveStep C p₁ Y A v σ r}
    {B' : ArthurLine (InversionField F E)}
    (N : X.Specialization T x.μ.val (fun z => (B'.scalar x.lam z)⁻¹)) (hY : Y.point 0 = 1)
    (hB : B.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hq : q ∈ N.D)
    (hg : x.MatchesGrades d l g q)
    (chain : (X.family T x.μ.val).ChainAlong
      (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ N.Ω N.Ωw q TorusLine.naturals)
    (hb : B'.roots.Perm B.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.L z 0 = B.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.L z 1 = B.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B'.epsilon z 0 = B.epsilon z 0)
    (W : IntegralFamily T x.μ.val u₀ π)
    (ho : IsOpen W.start) (hc : ∀ᶠ z in TorusLine.naturals, z ∈ W.start)
    (hr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), W.domain z)
    (R : ∀ z, SameLeviFamily (datum ξ).M (π z)) (κ : ℂ → ℂ)
    (hR : u₀.RegularScaling C.K.toSubgroup π W.domain W.J (fun z => (B.scalar x.lam z)⁻¹) R κ) :
    let Z := (N.original hY).reindex ((lineSource_zero (A := A) hY).symm.trans (hπ 0))
    u₀.ExceptionalEquation ε (π 0) (u₀.normalizedOperator (π 0) (R 0) (κ 0)) Z.source
      (ε.target u₀ (π 0) Z.target) := by
  obtain ⟨s, hs⟩ := (hc.and chain.converges).exists
  have hov : ∃ᶠ z in 𝓝[≠] s, z ∈ W.start ∧ z ∈ (X.family T x.μ.val).start :=
    ((ho.inter chain.isOpen).eventually_mem (show s ∈ W.start ∩ (X.family T x.μ.val).start from
      hs)).filter_mono nhdsWithin_le_nhds |>.frequently
  have hh := ArthurLine.scalar_congr x.lam hb h₀ h₁ h₂
  refine FiberValue.exceptional_of_translate ε u₀ (π 0) N.atZero (lineSource_zero (A := A) hY)
    (hπ 0) (u₀.normalizedOperator (π 0) (R 0) (κ 0)) (N.R 0) (N.κ 0) rfl
    (N.original_equation hY hB h hl he hq hg chain hb h₀ h₁ h₂) ?_
  refine IntegralFamily.normalized_eq_translate ε u₀ W (X.family T x.μ.val) hε hK hπ hov
    ?_ hR N.regularScaling
  exact (hr.and_eventually ((X.regular 0).and hh)).mono fun z hz =>
    ⟨hz.1, hz.2.1, congrArg Inv.inv hz.2.2.symm⟩

end CompactModel.PositiveStep.Specialization
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
