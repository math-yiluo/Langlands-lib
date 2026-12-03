import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorJacquet
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.JacquetHalfModulusAndDualPullback

/-! # Jacquet covariance of a descended weak-expansion factor -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uW uH uX

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor

/-- Transport a scalar multiple of a pulled-back action through an intertwining equivalence. -/
private theorem equiv_smul_pullback_action {H L : Type*} [Group H] [Group L]
    [TopologicalSpace H] [TopologicalSpace L] (p : H ≃ₜ* L)
    {A : SmoothRep.{0, _, uV} ℂ L} {C : SmoothRep.{0, _, uW} ℂ L}
    (e : A.representation.Equiv C.representation) (m : H) (c : ℂ)
    (x : (SmoothRep.pullbackFunctor p).obj A) :
    e (c • ((SmoothRep.pullbackFunctor p).obj A).representation m x) =
      c • C.representation (p m) (e x) :=
  (e.toLinearEquiv.map_smul c (A.representation (p m) x)).trans
    (congrArg (fun y => c • y) (e.toIntertwiningMap.isIntertwining _ _ (p m) x))

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  cFamilyAmbientAffine cFamilyLeviAffineHom cFamilyLeviAffine cFamilyLeviFiniteType

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "X" => unramifiedCharacters ν₀
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "Source" => normalizedInductionFunctor dM uM
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "pL" => parabolic_isClosed χs
set_option hygiene false in
local notation "rL" => projection_continuous χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
set_option hygiene false in
local notation "lrph" => leviRationalPointHomeomorph i ν I'

local instance cOppositePointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

section Descent

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "θ" => CommGroupScheme.groupHom α ≫ i
set_option hygiene false in
local notation "pe" => RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ)
  (Standard.leviHom i ν (rootSet i ν I')) (outer_isRepresentedBy (i := i) (ν := ν) I' α hα)
  (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I'))
set_option hygiene false in
local notation "Lθ" => DynamicOppositeStandardIntertwining.levi θ
set_option hygiene false in
local notation "cθ(" m ")" => ((HaarModulus.closedHalfCharacter (radical θ) (radical_isClosed θ)
  (Lθ) (decomposition θ).levi_le_normalizer m : ℂˣ) : ℂ)
set_option hygiene false in
local notation "StageChange(" B ")" => normalizedInductionEquivOfEquiv dL uL
  (restrictedConjugateEquiv hG hi hν I I' hζ n hn α hα B)

include hα in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- The standard Levi points of `M'` are the Levi points of the outer cocharacter. -/
theorem standardLeviPoints_eq_levi :
    standardLeviPoints i ν (rootSet i ν I') = (Lθ) :=
  congrArg (fun H : SubgroupFunctor G => H.carrier (Over.mk (𝟙 _))) hα.symm

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- On the standard Levi points, the inverse of the point identification of the outer centralizer
is the inverse of `leviRationalPointHomeomorph`. -/
theorem pointEquiv_symm_standardLevi (m : standardLeviPoints i ν (rootSet i ν I')) :
    (pe).symm ⟨m, (standardLeviPoints_eq_levi I' α hα).le m.2⟩ = (lrph).symm m := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  exact Subtype.ext (congrArg Subtype.val ((lrph).apply_symm_apply m)).symm

variable (B : SmoothRep.{0, u, uV} ℂ M₁)
  (J : ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition (CommGroupScheme.groupHom
        (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i) θs
        (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm)
      (radical_isClosed θs)).obj (conjugateRep hG hi hν I I' hζ n hn α hα B)).representation.IntertwiningMap
    ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition (CommGroupScheme.groupHom
        (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i)
        (CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i) rfl)
      (radical_isClosed (CommGroupScheme.groupHom
        (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i))).obj
      (conjugateRep hG hi hν I I' hζ n hn α hα B)).representation)

set_option backward.isDefEq.respectTransparency.types true in
/-- The descended map on vectors is invariant under the unipotent radical of the outer
parabolic. -/
theorem cFactorOfMap_radical (u : radical θ) (v : (Source).obj B) :
    cFactorOfMap hG hi hν I I' hζ n hn α hα B J (((Source).obj B).representation u v) =
      cFactorOfMap hG hi hν I I' hζ n hn α hα B J v := by
  have hmk : Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1
      (((Source).obj B).representation u v) =
      Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v := by
    rw [Jacquet.Localization.mk_apply_subgroup, MonoidHom.one_apply, Units.val_one, one_smul]
  have hl := cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J
    (((Source).obj B).representation u v)
  have hr := cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J v
  simp only [← hl, ← hr, hmk]

set_option backward.isDefEq.respectTransparency.types true in
/-- The descended map on vectors is covariant under the Levi of the outer parabolic, with the
half modulus of its radical. -/
theorem cFactorOfMap_levi (m : (Lθ)) (v : (Source).obj B) :
    cFactorOfMap hG hi hν I I' hζ n hn α hα B J (((Source).obj B).representation m v) =
      cθ(m) •
        ((normalizedInductionFunctor dL uL).obj (SmoothRep.pullback (eₛ).symm B)).representation
          ((pe).symm m) (cFactorOfMap hG hi hν I I' hζ n hn α hα B J v) := by
  let j := cFactorJacquetHomOfMap hG hi hν I I' hζ n hn α hα B J
  let q := Jacquet.Localization.mk ((Source).obj B).representation (radical θ) 1 v
  have hm := normalizedJacquetFunctor_mk_levi (radical θ) ((Lθ)) (radical_isClosed θ)
    (decomposition θ).levi_le_normalizer ((Source).obj B) m v
  have hj := j.isIntertwining _ _ m q
  have ha := equiv_smul_pullback_action (pe).symm (StageChange(B)) m cθ(m)
  let w := j q
  with_reducible_and_instances have he := ha w
  have hl := cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J
    (((Source).obj B).representation m v)
  have hr := cFactorJacquetHomOfMap_mk hG hi hν I I' hζ n hn α hα B J v
  simp only [j, q] at hj
  simp only [w, j, q] at he
  simp only [← hl, ← hr, hm, map_smul, hj]
  with_reducible_and_instances exact he

end Descent

end Langlands.HarishChandraSchwartz.WeakExpansion
