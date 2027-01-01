import Langlands.Stabilization.Local.WeightedPadic.HermitianTests

/-! # Hermitian tests supported on a single compact open subgroup -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open Plancherel
open Aubert.General Aubert.General.RepresentedParabolic Induction
open CompactInduction
open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.ActualCommonLeviCompactTensor Plancherel.ActualCommonLeviV3

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2 dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel leviLocallyCompact parabolicLocallyCompact
universe u v
open Filter MeasureTheory StandardIntertwining DynamicOppositeNonvanishing ActualCommonLeviIwasawa
open private ActualCommonLeviIwasawa.commonTestSupport from Langlands.Representation.Plancherel.ActualCommonLeviTestSections

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem reverse_local {X : Type u} [Group X] [TopologicalSpace X]
    {P P' M U V : Subgroup X} (d : IsSemidirectDecomposition P M U)
    (d' : IsSemidirectDecomposition P' M V) (Q : OpenSubgroup X)
    (hproj : ∀ p : P, p.val ∈ Q → (d.projection p).val ∈ Q)
    (hf : HasSourceLocalProduct P U V Q) : HasSourceLocalProduct P' V U Q := by
  intro x hx hx'
  obtain ⟨m,a,k,he⟩ := ActualCommonLeviIwasawa.commonTestSupport d d' Q hf
    (show ∃ p ∈ P, ∃ q ∈ Q, x = p * q from ⟨x,d.unipotent_le hx,1,Q.one_mem,(mul_one _).symm⟩) hx'
  let y : X := a.val.val
  change x = m.val * y * k.val at he
  have hy : y ∈ U := a.prop
  have hk : k.val ∈ P := by
    have h := mul_mem (inv_mem (mul_mem (d.levi_le m.prop) (d.unipotent_le hy))) (d.unipotent_le hx)
    rwa [he,inv_mul_cancel_left] at h
  have hmk : m.val * k.val ∈ U := by
    have hmy : m.val * y * m.val⁻¹ ∈ U := (d.levi_le_normalizer m.prop y).mp hy
    have h := mul_mem (inv_mem hmy) hx
    rw [he] at h
    convert h using 1
    group
  have hm : m.val ∈ Q := by
    have hm' : d.projection ⟨k.val,hk⟩ = m⁻¹ := by
      rw [d.projection_eq_iff]
      simpa only [Subgroup.coe_inv,inv_inv] using hmk
    have hi := hproj ⟨k.val,hk⟩ k.prop
    rw [hm',Subgroup.coe_inv] at hi
    exact Q.inv_mem_iff.mp hi
  refine ⟨m.val * y * m.val⁻¹,(d'.levi_le_normalizer m.prop y).mp a.val.prop,
    m.val * k.val,Q.mul_mem hm k.prop,hmk,?_⟩
  rw [he]
  group

private theorem fixed_dual {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {P M U : Subgroup X} (d : IsSemidirectDecomposition P M U) (A : SmoothRep.{0,u,v} ℂ M)
    (b : InvariantPositiveForm A.representation) {Q : OpenSubgroup X} {w : A}
    (hw : w ∈ fixedVectors (A.representation.comp d.projection)
      (conjOpenSubgroup P Q 1).toSubgroup) :
    b.toSmoothDual A.isSmooth w ∈ fixedVectors (A.contragredient.representation.comp d.projection)
      (conjOpenSubgroup P Q 1).toSubgroup := by
  intro p
  exact (b.toSmoothDual_apply_action A.isSmooth (d.projection p.val) w).symm.trans
    (congrArg (b.toSmoothDual A.isSmooth) (hw p))

private theorem hermitian_vector {X : Type u} [Group X] [TopologicalSpace X]
    [LocallyCompactSpace X] [NonarchimedeanGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {P M U : Subgroup X} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set X))
    (hP : IsClosed (P : Set X)) (K : OpenSubgroup X) (hK : IsCompact (K : Set X))
    (hr : Continuous h.projection) {I : Type*} (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
    (A : SmoothRep.{0,u,v} ℂ M) (hδ : IsUnimodularModulus U hU)
    (hPK : ∀ g : X, ∃ p : P, ∃ k : K, g = (p : X) * (k : X))
    (b : InvariantPositiveForm A.representation) {Q : OpenSubgroup X} (hQ : IsCompact (Q : Set X))
    (hQK : (Q : Set X) ⊆ K) {w : A}
    (hw : w ∈ fixedVectors (A.representation.comp h.projection) (conjOpenSubgroup P Q 1).toSubgroup)
    (f : CompactInductionPicture h K A) :
    compactPictureHermitianPairing h K hK A b
      (compactTestVector h hU hP K hK hr ν hν A hδ hPK hQ hQK hw) f =
    compactPictureDualPairing h K hK A f
      (compactTestVector h hU hP K hK hr ν hν A.contragredient hδ hPK hQ hQK (fixed_dual h A b hw)) := by
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have he : eval _ _ (compactTestVector h hU hP K hK hr ν hν A.contragredient hδ hPK hQ hQK
        (fixed_dual h A b hw)) k =
      b.toSmoothDual A.isSmooth (eval _ _ (compactTestVector h hU hP K hK hr ν hν A hδ hPK hQ hQK hw) k) := by
    let z : unramifiedCharacters ν := 1
    change eval P (leviInflatedInducingRepresentation h hU
      (A.contragredient.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)))
        (sourceTestVector h hU _ Q hQ _ (mem_fixedVectors_twist h hU hP K hK hr ν hν
          A.contragredient hQK (fixed_dual h A b hw) z)) k.val =
      b.toSmoothDual A.isSmooth (eval P (leviInflatedInducingRepresentation h hU
        (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)))
          (sourceTestVector h hU _ Q hQ _ (mem_fixedVectors_twist h hU hP K hK hr ν hν A hQK hw z)) k.val)
    by_cases hk : ∃ p ∈ P, ∃ q ∈ Q, k.val = p * q
    · obtain ⟨p,hp,q,hq,hk⟩ := hk
      have hpK : ((⟨p,hp⟩ : P) : X) ∈ K := by
        have ht := K.mul_mem k.prop (K.inv_mem (hQK hq))
        rwa [hk,mul_inv_cancel_right] at ht
      have hk' : k.val = (⟨p,hp⟩ : P).val * (⟨q,hq⟩ : Q).val := hk
      erw [hk',sourceTestVector_eval_mul,sourceTestVector_eval_mul,
        leviInflated_twist_apply_of_mem h hU hP K hK hr ν hν A.contragredient z hpK,
        leviInflated_twist_apply_of_mem h hU hP K hK hr ν hν A z hpK]
      exact (b.toSmoothDual_apply_action A.isSmooth _ _).symm
    · erw [sourceTestVector_eval_eq_zero _ _ _ _ _ _ _ _ hk,
        sourceTestVector_eval_eq_zero _ _ _ _ _ _ _ _ hk,map_zero]
      rfl
  exact congrArg (fun ℓ : SmoothDual A.representation => ℓ.val (eval _ _ f k)) he.symm

private theorem unit_vector {Y : Type u} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (A : SmoothRep.{0,u,v} ℂ Y) [Nontrivial A] (b : InvariantPositiveForm A.representation) :
    ∃ w : A, (b.toSmoothDual A.isSmooth w).val w = 1 := by
  obtain ⟨w,hw⟩ := exists_ne (0 : A)
  have h0 : b.toNormedCarrier w ≠ 0 := (map_ne_zero_iff _ b.toNormedCarrier.injective).mpr hw
  let v := NormedSpace.normalize (b.toNormedCarrier w)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize h0
  refine ⟨b.toNormedCarrier.symm v,?_⟩
  change b.inner _ _ = _
  rw [← b.inner_toNormedCarrier,b.toNormedCarrier.apply_symm_apply,inner_self_eq_norm_sq_to_K,hv]
  simp

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private theorem projection_in_subgroup
    (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (Q : OpenSubgroup (rationalPoints G)) (hf : HasOppositeIwahoriFactorization ψ Q)
    (p : parabolic ψ) (hp : p.val ∈ Q) :
    ((commonDecomposition χ ψ hψ).projection p).val ∈ Q := by
  obtain ⟨o,ho,m,hm,y,hy,_,hyQ,he⟩ := hf _ hp
  have hm' : m ∈ levi χ := by
    change m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _))
    rw [← hψ]
    exact hm
  let D := commonDecomposition χ ψ hψ
  have ho' : o ∈ parabolic ψ := by
    have h := mul_mem p.prop (inv_mem (mul_mem (D.levi_le hm') (D.unipotent_le hy)))
    rwa [he,mul_assoc o m y,mul_inv_cancel_right] at h
  rw [Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic ψ ho ho',one_mul] at he
  have hpm : D.projection p = ⟨m,hm'⟩ := by
    rw [D.projection_eq_iff]
    simp only [he,inv_mul_cancel_left]
    exact hy
  change (D.projection p).val ∈ Q
  rw [hpm]
  have h := Q.mul_mem hp (Q.inv_mem hyQ)
  rwa [he,mul_inv_cancel_right] at h

set_option maxHeartbeats 2400000 in
/-- The two continued operators admit fixed nonzero Hermitian coefficients
using the same pair of compact vectors. -/
theorem hermitianTests : HermitianTestsStatement.{u,v} := by
  intro F _ _ _ _ G _ _ χ hG A _ K hK ψ hψ hψK ψ' hψ' hψ'K p q b
  obtain ⟨w,hw⟩ := unit_vector A b
  obtain ⟨S,hS⟩ := A.isSmooth w
  let D := commonDecomposition χ ψ hψ
  let E := commonDecomposition χ ψ' hψ'
  have hD := commonProjection_continuous χ ψ hψ
  have hE := commonProjection_continuous χ ψ' hψ'
  obtain ⟨U,hU,hf⟩ := exists_nhds_fixedVectors_comp_projection D hD A.representation S w hS
  obtain ⟨V,hV,hg⟩ := exists_nhds_fixedVectors_comp_projection E hE A.representation S w hS
  obtain ⟨Q,hQc,hQ,hfac⟩ := exists_factored_compactOpen_subset ψ hG
    (inter_mem (inter_mem hU hV) (K.isOpen.mem_nhds K.one_mem))
  have hk : (Q : Set (rationalPoints G)) ⊆ K := fun _ hx => (hQ hx).2
  have h₀ := hf Q (fun _ hx => (hQ hx).1.1)
  have h₁ := hg Q (fun _ hx => (hQ hx).1.2)
  have hl := hasSourceLocalProduct_of_commonCentralizer χ hG ψ hψ ψ' hψ' Q hfac
  have hr := reverse_local D E Q (projection_in_subgroup χ ψ hψ Q hfac) hl
  let t : CompactAdjunctionTest χ K ψ hψ ψ' hψ' A :=
    ⟨Q,hQc,hk,hl,w,b.toSmoothDual A.isSmooth w,hw,h₀,fixed_dual E A b h₁⟩
  let t' : CompactAdjunctionTest χ K ψ' hψ' ψ hψ A :=
    ⟨Q,hQc,hk,hr,w,b.toSmoothDual A.isSmooth w,hw,h₁,fixed_dual D A b h₀⟩
  let f := sourceAdjunctionCompactTest χ K ψ hψ ψ' hψ' A t hG hK hψK
  let g := sourceAdjunctionCompactTest χ K ψ' hψ' ψ hψ A t' hG hK hψ'K
  have hν := fun a => (DynamicOppositeCanonicalScalar.normCharacters_continuous χ a).comp
    (parameterHomeomorph χ).symm.continuous
  refine ⟨f,g,_,_,compactAdjunctionTestValue_ne_zero χ K hK ψ hψ ψ' hψ' A t,
    compactAdjunctionTestValue_ne_zero χ K hK ψ' hψ' ψ hψ A t',fun z => ?_,fun z => ?_⟩
  · exact (hermitian_vector E (radical_isClosed ψ') (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ')
      K hK hE (leviNormCharacters χ) hν A (DynamicOppositeCanonicalScalar.radical_unimodular ψ' hG)
      hψ'K b hQc hk h₁ (p.presentation.continuedOperator z f)).trans
        (continuedPair_forwardTest_eq χ K ψ hψ ψ' hψ' A t hG hK hψK hψ'K p z)
  · exact (hermitian_vector D (radical_isClosed ψ) (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ)
      K hK hD (leviNormCharacters χ) hν A (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG)
      hψK b hQc hk h₀ (q.presentation.continuedOperator z g)).trans
        (continuedPair_forwardTest_eq χ K ψ' hψ' ψ hψ A t' hG hK hψ'K hψK q z)

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
