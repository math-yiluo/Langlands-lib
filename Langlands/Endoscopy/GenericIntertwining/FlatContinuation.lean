import Langlands.Endoscopy.GenericIntertwining.TorusLine
import Langlands.Representation.Plancherel.CompactIntertwiningCompression

/-! # Meromorphic scalar tests on induced sections -/

open Filter
set_option maxHeartbeats 600000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ₀ ψ₁ ψ₂ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ}
    {h₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ}
    {h₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer χ}
    {C : CompactModel i} {A : SmoothRep.{0, u, uV} ℂ (levi χ)}
    {D : Set (unramifiedCharacters (normCharacters χ))}

namespace CompactModel

variable (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous χ))

/-- Varying induction on a fixed parabolic with the prescribed common Levi. -/
abbrev lineSection (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ)
    (A : SmoothRep.{0,u,uV} ℂ (levi χ)) (z : ℂ) :=
  UnramifiedLeviInduction (commonDecomposition χ ψ₀ h₀) (radical_isClosed ψ₀)
    (leviNormCharacters χ) (parameterTransport χ (Y.point z)) A

/-- Restriction to the fixed compact picture at a point of the line. -/
def lineRestriction (C : CompactModel i) (h₀ : Dynamic.centralizer ψ₀ = Dynamic.centralizer χ)
    (A : SmoothRep.{0,u,uV} ℂ (levi χ)) (z : ℂ) :
    lineSection Y h₀ A z ≃ₗ[ℂ] CompactInductionPicture (commonDecomposition χ ψ₀ h₀) C.K A :=
  compactEquiv χ C.level.reductive C.K C.compact ψ₀ h₀ (C.iwasawa ψ₀) (Y.point z) A

/-- Compact constancy in terms of the original ambient evaluations. -/
theorem lineRestriction_eq_iff (z t : ℂ) (f : lineSection Y h₀ A z) (g : lineSection Y h₀ A t) :
    C.lineRestriction Y h₀ A z f = C.lineRestriction Y h₀ A t g ↔
      ∀ k : C.K, Induction.eval _ _ f k.val = Induction.eval _ _ g k.val := by
  constructor
  · intro he k
    exact congrArg (fun v => Induction.eval _ _ v k) he
  · intro he
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact he k

theorem lineExtension_eval (z : ℂ) (v : CompactInductionPicture (commonDecomposition χ ψ₀ h₀) C.K A)
    (k : C.K) : Induction.eval _ _ ((C.lineRestriction Y h₀ A z).symm v) k.val =
      Induction.eval _ _ v k := by
  exact congrArg (fun w => Induction.eval _ _ w k) ((C.lineRestriction Y h₀ A z).apply_symm_apply v)

namespace PairOn

variable (ho : IsOpen D) (hn : D.Nonempty) (p : C.PairOn h₀ h₁ A D)

/-- Restricting the actual operator gives the continued compact operator. -/
theorem operator_restrict {z : ℂ} (hz : Y.point z ∈ p.presentation.regularRegion)
    (v : lineSection Y h₀ A z) :
    C.lineRestriction Y h₁ A z (p.operator ho hn ⟨Y.point z, hz⟩ v) =
      p.presentation.continuedOperator ⟨Y.point z, hz⟩ (C.lineRestriction Y h₀ A z v) := by
  have he := continuedFamily_compact χ C.level.reductive C.K C.compact ψ₀ h₀ (C.iwasawa ψ₀)
    ψ₁ h₁ (C.iwasawa ψ₁) p.modulus A D p.converges p.presentation ho hn subset_rfl ⟨Y.point z, hz⟩
  exact (congrArg (fun f => C.lineRestriction Y h₁ A z (p.operator ho hn ⟨Y.point z, hz⟩ f))
    ((C.lineRestriction Y h₀ A z).symm_apply_apply v).symm).trans
    (LinearMap.congr_fun he (C.lineRestriction Y h₀ A z v))

/-- A scalar test on the ambient induction. It suffices to test the target
functional on flat sections and know the operator in punctured germs. -/
theorem operator_meromorphic {U : Set ℂ} {t : ℂ} (ht : Y.point t ∈ p.presentation.regularRegion)
    (v : ∀ z, lineSection Y h₀ A z)
    (hv : ∀ z, C.lineRestriction Y h₀ A z (v z) = C.lineRestriction Y h₀ A 0 (v 0))
    (Λ : ∀ z, Module.Dual ℂ (lineSection Y h₁ A z))
    (hΛ : ∀ w, MeromorphicOn (fun z => Λ z ((C.lineRestriction Y h₁ A z).symm w)) U)
    (g : ℂ → ℂ) (hg : ∀ s ∈ U, ∀ᶠ z in 𝓝[≠] s, ∀ hz : Y.point z ∈ p.presentation.regularRegion,
      g z = Λ z (p.operator ho hn ⟨Y.point z, hz⟩ (v z))) : MeromorphicOn g U := by
  classical
  let l := fun z => (Λ z).comp (C.lineRestriction Y h₁ A z).symm.toLinearMap
  let f := fun z => if hz : Y.point z ∈ p.presentation.regularRegion then
    Λ z (p.operator ho hn ⟨Y.point z, hz⟩ (v z)) else 0
  have hm : MeromorphicOn f U := by
    apply Y.test_meromorphic p.presentation (t := t) ht (C.lineRestriction Y h₀ A 0 (v 0)) l hΛ
    intro z hz
    rw [← hv z, ← p.operator_restrict Y ho hn hz]
    simp only [l, f, dite_eq_left hz, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  intro s hs
  apply (hm s hs).congr
  filter_upwards [Y.eventually_ne_zero p.presentation.denominator (t := t) ht s, hg s hs]
    with z hz he
  have hr : Y.point z ∈ p.presentation.regularRegion := hz
  exact (dite_eq_left hr).trans (he hr).symm

end PairOn
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
