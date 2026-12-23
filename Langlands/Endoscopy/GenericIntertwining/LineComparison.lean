import Langlands.Endoscopy.GenericIntertwining.WeylLine
import Langlands.Endoscopy.GenericIntertwining.CompactTesting
import Langlands.Endoscopy.GenericIntertwining.BlockReduction

/-! # Comparing regular operator values on different unramified lines -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.UnramifiedOperatorFamily

universe u v w

/-- Each scalar test of a partially defined family on the complex line
is a quotient of entire functions with denominator nonzero on its domain. -/
def AnalyticQuotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : ℂ → Prop} (g : ∀ z, D z → V) : Prop :=
  ∀ l : Module.Dual ℂ V, ∃ n d : ℂ → ℂ, AnalyticOnNhd ℂ n Set.univ ∧
    AnalyticOnNhd ℂ d Set.univ ∧ ∀ z (hz : D z), d z ≠ 0 ∧ d z * l (g z hz) = n z

/-- An accumulating overlap identifies all common regular values, even
if the two parameterizations and the denominators are different. -/
theorem AnalyticQuotient.eq_of_overlap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D E : ℂ → Prop} {g : ∀ z, D z → V} {h : ∀ z, E z → V}
    (hg : AnalyticQuotient g) (hh : AnalyticQuotient h) {s : ℂ}
    (he : ∃ᶠ z in 𝓝[≠] s, ∃ (u : D z) (v : E z), g z u = h z v)
    (z : ℂ) (u : D z) (v : E z) : g z u = h z v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  obtain ⟨n, d, hn, hd, h₁⟩ := hg l
  obtain ⟨m, e, hm, he', h₂⟩ := hh l
  have hc : (fun x => e x * n x) = (fun x => d x * m x) := by
    refine (he'.mul hn).eq_of_frequently_eq (z₀ := s) (hd.mul hm) ?_
    apply he.mono
    rintro x ⟨i, j, hx⟩
    rw [← (h₁ x i).2, ← (h₂ x j).2, hx, mul_left_comm]
  have h' : e z * n z = d z * m z := congrFun hc z
  rw [← (h₁ z u).2, ← (h₂ z v).2, mul_left_comm] at h'
  exact mul_left_cancel₀ (h₂ z v).1 (mul_left_cancel₀ (h₁ z u).1 h')

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [TopologicalSpace (rationalPoints H)]
    {hp : Continuous (rationalValuationImageProjection H)}

namespace TorusLine

variable (Y : TorusLine hp)

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {D : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul))}
    {A : D → V →ₗ[ℂ] W}
    (p : RationalOperatorContinuationData (ν := fun ψ => (rationalNormCharacters H ψ).toMul) D A)

/-- Test the compact operator after a fixed linear map into a common
space, on any domain lying inside its regular set. -/
theorem analyticQuotient {B : Type*} [AddCommGroup B] [Module ℂ B]
    {E : ℂ → Prop} (hr : ∀ z, E z → Y.point z ∈ p.regularRegion)
    (v : V) (T : W →ₗ[ℂ] B) (g : ∀ z, E z → B)
    (hg : ∀ z h, g z h = T (p.continuedOperator ⟨Y.point z, hr z h⟩ v)) :
    AnalyticQuotient g := by
  intro l
  obtain ⟨n, b, w, hw⟩ := p.polynomial v
  refine ⟨fun z => ∑ j, (b j).val (Y.point z) * l (T (w j)),
    fun z => p.denominator.val (Y.point z), ?_, Y.regular_analytic _, ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (Y.regular_analytic (b j) z hz).mul analyticAt_const
  intro z hz
  have hd : p.denominator.val (Y.point z) ≠ 0 := hr z hz
  have he : p.numerator (Y.point z) v = ∑ j, (b j).val (Y.point z) • w j :=
    hw ⟨Y.point z, Set.mem_univ _⟩
  refine ⟨hd, ?_⟩
  rw [hg]
  simp only [RationalOperatorContinuationData.continuedOperator, LinearMap.smul_apply,
    map_smul, smul_eq_mul, mul_inv_cancel_left₀ hd, he, map_sum]

end TorusLine
end General

section Operators

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} (K : Subgroup G) {w : Lift D E}
    {π : ℂ → Representation ℂ D.M V} {S S' : ℂ → Prop}

/-- After restriction to the compact subgroup, operators on flat
inputs have analytic quotients as their scalar tests. -/
def CompactQuotients
    (J : ∀ z, S z → (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))) : Prop :=
  ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    AnalyticQuotient (D := S) (fun z hz => E.restrictTo K (w.act (π z)) (J z hz (f z)))

variable {K}

/-- Equality on an accumulating overlap extends operator equality when
flat inputs exhaust every source fiber and the target admits Iwasawa decomposition. -/
theorem CompactQuotients.eq_of_overlap
    {J : ∀ z, S z → (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    {J' : ∀ z, S' z → (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    (hJ : CompactQuotients K J) (hJ' : CompactQuotients K J')
    (hiw : ∀ g : G, ∃ (p : E.P) (k : K), g = p.val * k.val)
    (hlift : ∀ z (v : D.sections (π z)), ∃ f : ∀ t, D.sections (π t), Flat D K π f ∧ f z = v)
    {s : ℂ} (he : ∃ᶠ z in 𝓝[≠] s, ∃ (hz : S z) (hz' : S' z), J z hz = J' z hz')
    (z : ℂ) (hz : S z) (hz' : S' z) : J z hz = J' z hz' := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨f, hf, rfl⟩ := hlift z v
  apply E.restrictTo_injective K hiw
  refine (hJ f hf).eq_of_overlap (hJ' f hf) (s := s) ?_ z hz hz'
  apply he.mono
  rintro t ⟨ht, ht', h⟩
  refine ⟨ht, ht', ?_⟩
  rw [h]

end Operators
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl

namespace Langlands.Endoscopy.GenericIntertwining.Lift

open MeasureTheory QuotientIntegration WeylProductCoordinates
open Aubert.General Plancherel Plancherel.StandardIntertwining
open HarmonicAnalysis.SmoothWeakIntegral
open scoped NNReal ENNReal

universe u v v'

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E : Parabolic G} (a : Lift D E) {P U : Subgroup G}
    (h : IsSemidirectDecomposition P E.M U) (hU : IsClosed (U : Set G))
    (hP : ∀ x : G, x ∈ D.P ↔ a.rep * x * a.rep⁻¹ ∈ P)
    (hN : ∀ x : G, x ∈ D.N ↔ a.rep * x * a.rep⁻¹ ∈ U)
    (δ : IsUnimodularModulus U hU) (δ' : IsUnimodularModulus E.N E.closed)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ D.M V} {A : SmoothRep.{0,u,v'} ℂ E.M}
    (e : (a.act π).Equiv A.representation)

/-- The source change of model is onto the translated induction. -/
theorem standardSource_surjective : Function.Surjective (a.standardSource h hU hP hN δ e) := by
  let D' : Parabolic G := ⟨P, E.M, U, h, hU⟩
  let u := (a.moveSource h hU hP hN).left π
  let v := normalizedInductionLeviEquiv h hU δ A
  intro f
  refine ⟨u.symm (D'.map e.symm (v.symm f)), ?_⟩
  change v (D'.map e (u (u.symm (D'.map e.symm (v.symm f))))) = f
  exact (congrArg v ((congrArg (D'.map e) (u.apply_symm_apply (D'.map e.symm (v.symm f)))).trans
    (D'.map_map_symm e (v.symm f)))).trans (v.apply_symm_apply f)

/-- Agreement after source translation on the compact subgroup reflects
agreement before translation when the inducing-space map stays fixed. -/
theorem standardSource_reflects {π' : Representation ℂ D.M V}
    {α β : E.M →* ℂˣ} {hα : IsOpen (α.ker : Set E.M)} {hβ : IsOpen (β.ker : Set E.M)}
    (ε : (a.act π).Equiv (A.twist α hα).representation)
    (ε' : (a.act π').Equiv (A.twist β hβ).representation)
    (he : ε.toLinearEquiv = ε'.toLinearEquiv) {K : Subgroup G} (ha : a.rep ∈ K)
    (f : D.sections π) (g : D.sections π')
    (hf : ∀ k ∈ K, Induction.eval _ _ (a.standardSource (π := π) (A := A.twist α hα) h hU hP hN δ ε f) k =
      Induction.eval _ _ (a.standardSource (π := π') (A := A.twist β hβ) h hU hP hN δ ε' g) k)
    (k : G) (hk : k ∈ K) : D.eval π f k = D.eval π' g k := by
  have ht := hf (a.rep * k) (K.mul_mem ha hk)
  change ε.toLinearEquiv (D.eval π f (a.rep⁻¹ * (a.rep * k))) =
    ε'.toLinearEquiv (D.eval π' g (a.rep⁻¹ * (a.rep * k))) at ht
  rw [he, inv_mul_cancel_left] at ht
  exact ε'.toLinearEquiv.injective ht

end Langlands.Endoscopy.GenericIntertwining.Lift

open MeasureTheory MeasureTheory.Measure Topology
open scoped TensorProduct
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe u uV uW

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
    {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    {P : Positions i s t e χ ψ ξ a.rep b.rep} {A : SmoothRep.{0,u,uV} ℂ (levi ψ)}
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ))

namespace ContinuedStep

variable (Z : C.ContinuedStep a b P A)
    {V : Type uW} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ (datum χ).M V}
    (ε : ∀ z, (a.act (π z)).Equiv (lineTwist Y A z).representation)
    (he : ∀ z, (ε z).toLinearEquiv = (ε 0).toLinearEquiv)

private theorem sourceMap_surjective (C : CompactModel i)
    (P : Positions i s t e χ ψ ξ a.rep b.rep) (z : ℂ) :
    Function.Surjective (sourceMap Y ε C P z) := by
  unfold sourceMap
  apply Lift.standardSource_surjective

include he in
/-- A section at any parameter extends to a flat family in the original
source model, using the compact picture of the translated parabolic. -/
theorem flat_lift (C : CompactModel i) (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (ha : a.rep ∈ C.K) (z₀ : ℂ) (v : (datum χ).sections (π z₀)) :
    ∃ f : ∀ z, (datum χ).sections (π z), Flat (datum χ) C.K.toSubgroup π f ∧ f z₀ = v := by
  let h₀ := centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩
  let R z := C.lineRestriction Y h₀ A z
  have hv (z : ℂ) : ∃ u : (datum χ).sections (π z),
      R z (sourceMap Y ε C P z u) = R z₀ (sourceMap Y ε C P z₀ v) :=
    (R z).surjective.comp (sourceMap_surjective Y ε C P z) _
  choose f hf using hv
  have hh (z : ℂ) (k : RationalPoint F G.X) (hk : k ∈ C.K) :
      (datum χ).eval (π z) (f z) k = (datum χ).eval (π z₀) v k := by
    refine a.standardSource_reflects (A := A) (π := π z) (π' := π z₀)
      (commonDecomposition ψ (moved χ a.rep) h₀) (radical_isClosed _)
      (fun x => by simpa only [constantPoint_self] using! Dynamic.mem_parabolic_conj χ a.rep (x := x))
      (fun x => by simpa only [constantPoint_self] using! Dynamic.mem_unipotent_conj χ a.rep (x := x))
      (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive)
      (ε z) (ε z₀) ((he z).trans (he z₀).symm) (K := C.K.toSubgroup) ha (f z) v ?_ k hk
    intro x hx
    exact (lineRestriction_eq_iff (C := C) (h₀ := h₀) (A := A) Y z z₀ _ _).mp (hf z) ⟨x, hx⟩
  exact ⟨f, fun z k hk => (hh z k hk).trans (hh 0 k hk).symm, C.sections_ext χ (hh z₀)⟩

end ContinuedStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
