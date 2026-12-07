import Langlands.Representation.Plancherel.DynamicCommonLeviEqualPair
import Langlands.Representation.Plancherel.CompactInductionGeneration
import Langlands.Tactic.KernelCongr

/-! # Transport of a continued compact standard operator on the common Levi -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false
set_option hygiene false

universe u uV uW uW' uL uL' uI uI'

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

open UnramifiedOperatorFamily

namespace DynamicCommonLeviCompact

open Aubert.General Induction StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition

/-- Equal parabolics and a change of Levi presentation transport evaluation on the compact. -/
theorem compactEvalLinear_equalPairReindex {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {P Q U V M N : Subgroup H}
    (eP : P = Q) (eU : U = V) (eM : N = M) (e : N ≃ₜ* M)
    (he : ∀ m, (e m : H) = (m : H))
    (A : SmoothRep.{0, u, uV} ℂ M) (B : SmoothRep.{0, u, uV} ℂ N)
    (E : (SmoothRep.pullback e A).representation.Equiv B.representation)
    (d₀ : IsSemidirectDecomposition P M U) (d₁ : IsSemidirectDecomposition Q M V)
    (d₂ : IsSemidirectDecomposition Q N V) (K : OpenSubgroup H) (k : K)
    (f : CompactInductionPicture d₀ K A) :
    compactEvalLinear d₂ K B k
        (((DynamicCommonLeviStructuralComparison.compactPictureComparisonOfEq
          eP rfl eU d₀ d₁ K A).toLinearEquiv.trans
          (compactPictureReindex eM e he A B E d₁ d₂ K)) f) =
      E (compactEvalLinear d₀ K A k f) := by
  subst Q V N
  obtain rfl : e = ContinuousMulEquiv.refl M :=
    ContinuousMulEquiv.ext fun m => Subtype.ext (he m)
  rfl

private def OperatorSquare {S T : Type*} {V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (J : S → V₀ →ₗ[ℂ] V₁) (J' : T → W₀ →ₗ[ℂ] W₁)
    (f : T → S) (e₀ : V₀ ≃ₗ[ℂ] W₀) (e₁ : V₁ ≃ₗ[ℂ] W₁) : Prop :=
  ∀ z v, J' z (e₀ v) = e₁ (J (f z) v)

section ContinuationTransport

variable {L : Type uL} [Group L] [TopologicalSpace L] {I : Type uI}
  {L' : Type uL'} [Group L'] [TopologicalSpace L'] {I' : Type uI'}

private structure CharacterPullback (ν : I → (L →* ℝ≥0ˣ)) (ν' : I' → (L' →* ℝ≥0ˣ)) where
  parameter : unramifiedCharacters ν' ≃ₜ* unramifiedCharacters ν
  regularFunction : unramifiedRegularFunctions ν → unramifiedRegularFunctions ν'
  eval_regularFunction : ∀ b z, (regularFunction b).val z = b.val (parameter z)

variable {ν : I → (L →* ℝ≥0ˣ)} {ν' : I' → (L' →* ℝ≥0ˣ)}
  {V₀ V₁ W₀ W₁ : Type uV}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
  {Ω : Set (unramifiedCharacters ν)} {Ω' : Set (unramifiedCharacters ν')}
  {J : Ω → V₀ →ₗ[ℂ] V₁} {J' : Ω' → W₀ →ₗ[ℂ] W₁}
  (p : RationalOperatorContinuationData Ω J) (r : CharacterPullback ν ν')
  (hΩ : ∀ z ∈ Ω', r.parameter z ∈ Ω)
  (e₀ : V₀ ≃ₗ[ℂ] W₀) (e₁ : V₁ ≃ₗ[ℂ] W₁)
  (hJ : OperatorSquare J J' (fun z => ⟨r.parameter z.val, hΩ z.val z.property⟩) e₀ e₁)

private def transportContinuation : RationalOperatorContinuationData Ω' J' where
  denominator := r.regularFunction p.denominator
  denominator_nonzero z := fun hz =>
    p.denominator_nonzero ⟨r.parameter z.val, hΩ z.val z.property⟩
      ((r.eval_regularFunction p.denominator z.val).symm.trans hz)
  numerator z := e₁.toLinearMap.comp ((p.numerator (r.parameter z)).comp e₀.symm.toLinearMap)
  polynomial v := by
    obtain ⟨n, b, w, hw⟩ := p.polynomial (e₀.symm v)
    refine ⟨n, fun i => r.regularFunction (b i), fun i => e₁ (w i), fun z => ?_⟩
    change e₁ (p.numerator (r.parameter z.val) (e₀.symm v)) = _
    have hw' : p.numerator (r.parameter z.val) (e₀.symm v) =
        ∑ i, (b i).val (r.parameter z.val) • w i := hw ⟨r.parameter z.val, Set.mem_univ _⟩
    rw [hw', map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul e₁ _ _).trans
      (by rw [r.eval_regularFunction])
  clears z := by
    ext v
    change e₁ (p.numerator (r.parameter z.val) (e₀.symm v)) = _
    rw [p.clears ⟨r.parameter z.val, hΩ z.val z.property⟩, LinearMap.smul_apply, map_smul,
      r.eval_regularFunction, LinearMap.smul_apply, ← hJ z (e₀.symm v), e₀.apply_symm_apply]

private theorem continuedApply_of_coordinates (q : RationalOperatorContinuationData Ω' J')
    (z : p.regularRegion) (z' : q.regularRegion)
    (hd : q.denominator.val z'.val = p.denominator.val z.val)
    (hn : q.numerator z'.val = e₁.toLinearMap.comp ((p.numerator z.val).comp e₀.symm.toLinearMap))
    (v : V₀) :
    q.continuedOperator z' (e₀ v) = e₁ (p.continuedOperator z v) := by
  change (q.denominator.val z'.val)⁻¹ • q.numerator z'.val (e₀ v) =
    e₁ ((p.denominator.val z.val)⁻¹ • p.numerator z.val v)
  rw [hd, hn]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₀.symm_apply_apply, map_smul]

private theorem continuedComp_of_coordinates (q : RationalOperatorContinuationData Ω' J')
    (z : p.regularRegion) (z' : q.regularRegion)
    (hd : q.denominator.val z'.val = p.denominator.val z.val)
    (hn : q.numerator z'.val = e₁.toLinearMap.comp ((p.numerator z.val).comp e₀.symm.toLinearMap)) :
    (q.continuedOperator z').comp e₀.toLinearMap = e₁.toLinearMap.comp (p.continuedOperator z) :=
  LinearMap.ext fun v => continuedApply_of_coordinates p e₀ e₁ q z z' hd hn v

end ContinuationTransport

section SchemePullback

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {H H' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine H'.X.left]

local instance schemePointTopology (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] : TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X

private def schemeCharacterPullback (e : H ≅ H') :
    CharacterPullback (fun ψ => (rationalNormCharacters H ψ).toMul)
      (fun ψ => (rationalNormCharacters H' ψ).toMul) where
  parameter :=
    { toFun := rationalUnramifiedCharacterRestrict e.hom
      invFun := rationalUnramifiedCharacterRestrict e.inv
      left_inv := rationalUnramifiedCharacterRestrict_transport e.symm
      right_inv := rationalUnramifiedCharacterRestrict_transport e
      map_mul' := map_mul (rationalUnramifiedCharacterRestrict e.hom)
      continuous_toFun := (rationalUnramifiedCharacterRestrict e.hom).continuous
      continuous_invFun := (rationalUnramifiedCharacterRestrict e.inv).continuous }
  regularFunction := rationalUnramifiedRegularFunctionsMap e.hom
  eval_regularFunction := rationalUnramifiedRegularFunctionsMap_apply e.hom

end SchemePullback

section Composition

variable {L : Type uL} [Group L] [TopologicalSpace L] {I : Type uI}
    {L' : Type uL'} [Group L'] [TopologicalSpace L'] {I' : Type uI'}
    {ν : I → (L →* ℝ≥0ˣ)} {ν' : I' → (L' →* ℝ≥0ˣ)}
    {S T : Set (unramifiedCharacters ν)} {R : Set (unramifiedCharacters ν')}
    {V₀ V₁ W₀ W₁ Z₀ Z₁ : Type uV}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup Z₁] [Module ℂ Z₁]
    (J₀ : S → V₀ →ₗ[ℂ] V₁) (J₁ : T → W₀ →ₗ[ℂ] W₁) (J₂ : R → Z₀ →ₗ[ℂ] Z₁)
    (p : RationalOperatorContinuationData S J₀) (r : CharacterPullback ν ν')
    (a₀ : V₀ ≃ₗ[ℂ] W₀) (a₁ : V₁ ≃ₗ[ℂ] W₁) (r₀ : W₀ ≃ₗ[ℂ] Z₀) (r₁ : W₁ ≃ₗ[ℂ] Z₁)
    (hST : S = T)
    (hPair : ∀ (x : unramifiedCharacters ν) (hx : x ∈ S) (hx' : x ∈ T),
      (J₁ ⟨x, hx'⟩).comp a₀.toLinearMap = a₁.toLinearMap.comp (J₀ ⟨x, hx⟩))
    (hAnchor : ∀ (x : T) (hx : r.parameter.symm x.val ∈ R),
      (J₂ ⟨r.parameter.symm x.val, hx⟩).comp r₀.toLinearMap = r₁.toLinearMap.comp (J₁ x))
    (h : ∀ z ∈ R, r.parameter z ∈ S)

include hST hPair hAnchor in
private theorem chainCompactSquares :
    OperatorSquare J₀ J₂ (fun z => ⟨r.parameter z.val, h z.val z.property⟩)
        (a₀.trans r₀) (a₁.trans r₁) := by
  intro z v
  let w := r.parameter z.val
  have hz : w ∈ S := h z.val z.property
  have hw : w ∈ T := hST ▸ hz
  have hwz : r.parameter.symm w = z.val := ContinuousMulEquiv.symm_apply_apply r.parameter z.val
  have hz' : r.parameter.symm w ∈ R := hwz.symm ▸ z.property
  calc
    J₂ z (r₀ (a₀ v)) = J₂ ⟨r.parameter.symm w, hz'⟩ (r₀ (a₀ v)) :=
      congrArg (fun z' : R => J₂ z' (r₀ (a₀ v))) (Subtype.ext hwz.symm)
    _ = r₁ (J₁ ⟨w, hw⟩ (a₀ v)) := LinearMap.congr_fun (hAnchor ⟨w, hw⟩ hz') (a₀ v)
    _ = r₁ (a₁ (J₀ ⟨w, hz⟩ v)) := congrArg r₁ (LinearMap.congr_fun (hPair w hz hw) v)

private def transportThroughSquares : RationalOperatorContinuationData R J₂ :=
  transportContinuation p r h (a₀.trans r₀) (a₁.trans r₁)
    (chainCompactSquares J₀ J₁ J₂ r a₀ a₁ r₀ r₁ hST hPair hAnchor h)

end Composition

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
local notation "Gpt" => rationalPoints G

variable (χ ξ : Cochar) (hξ : Dynamic.centralizer ξ = Dynamic.centralizer χ)
  (K : OpenSubgroup Gpt) (hK : IsCompact (K : Set Gpt))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (B : SmoothRep.{0, u, uV} ℂ (levi ξ))
  (eB : (SmoothRep.pullback (leviChange ξ χ hξ.symm) A).representation.Equiv B.representation)

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Y" => unramifiedCharacters (normCharacters ξ)
local notation "iso" => parameterChangeIso ξ χ hξ.symm
local notation "res" => rationalUnramifiedCharacterRestrict (iso).hom
local notation "transp" => rationalUnramifiedCharacterRestrict (iso).inv

variable (x₀ y₀ x₁ y₁ : Cochar)
  (hx₀ : Dynamic.centralizer x₀ = Dynamic.centralizer χ)
  (hy₀ : Dynamic.centralizer y₀ = Dynamic.centralizer χ)
  (hx₁ : Dynamic.centralizer x₁ = Dynamic.centralizer χ)
  (hy₁ : Dynamic.centralizer y₁ = Dynamic.centralizer χ)
  (ex : parabolic x₀ = parabolic x₁) (ey : parabolic y₀ = parabolic y₁)
  (eu : radical x₀ = radical x₁) (ev : radical y₀ = radical y₁)

local notation "hx₂" => hx₁.trans hξ.symm
local notation "hy₂" => hy₁.trans hξ.symm
local notation "Ω" => pairFullDomainRegion χ K hK x₀ hx₀ y₀ A
local notation "Ω₁" => pairFullDomainRegion χ K hK x₁ hx₁ y₁ A
local notation "Ω₂" => pairFullDomainRegion ξ K hK x₁ hx₂ y₁ B

include ex eu ev eB in
/-- The two full domains agree after changing presentations of the parabolics
and reindexing the common Levi. -/
theorem pairFullDomainRegion_equalPair_reindex (z : Y) :
    transp z ∈ Ω ↔ z ∈ Ω₂ := by
  rw [pairFullDomainRegion_equalPair χ K hK A x₀ y₀ x₁ y₁ hx₀ hx₁ ex eu ev]
  have h := commonLeviFullDomain_reindex χ ξ x₁ y₁ hξ hx₁ K hK A B eB (transp z)
  simpa only [rationalUnramifiedCharacterRestrict_transport] using h

local notation "d₀" => commonDecomposition χ x₀ hx₀
local notation "d₁" => commonDecomposition χ y₀ hy₀
local notation "b₀" => commonDecomposition χ x₁ hx₁
local notation "b₁" => commonDecomposition χ y₁ hy₁
local notation "c₀" => commonDecomposition ξ x₁ hx₂
local notation "c₁" => commonDecomposition ξ y₁ hy₂
local notation "V₀" => CompactInductionPicture d₀ K A
local notation "V₁" => CompactInductionPicture d₁ K A
local notation "W₀" => CompactInductionPicture c₀ K B
local notation "W₁" => CompactInductionPicture c₁ K B

/-- Match compact sections by the ambient identity and the fixed Levi
representation equivalence. -/
abbrev compactPictureEqualPairReindex :
    CompactInductionPicture d₀ K A ≃ₗ[ℂ] CompactInductionPicture c₀ K B :=
  ((DynamicCommonLeviStructuralComparison.compactPictureComparisonOfEq
    ex rfl eu d₀ b₀ K A).toLinearEquiv).trans
    (compactPictureReindex
      (congrArg (fun L : SubgroupFunctor G =>
        L.carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) hξ)
      (leviChange ξ χ hξ.symm) (leviChange_apply_coe ξ χ hξ.symm) A B eB b₀ c₀ K)

local notation "e₀" => compactPictureEqualPairReindex χ ξ hξ K A B eB x₀ x₁ hx₀ hx₁ ex eu
local notation "e₁" => compactPictureEqualPairReindex χ ξ hξ K A B eB y₀ y₁ hy₀ hy₁ ey ev

variable (hG : IsConnectedReductive G)
  (hx₀K : ∀ g : Gpt, ∃ p : parabolic x₀, ∃ k : K, g = (p : Gpt) * (k : Gpt))
  (hy₀K : ∀ g : Gpt, ∃ p : parabolic y₀, ∃ k : K, g = (p : Gpt) * (k : Gpt))
  (hx₁K : ∀ g : Gpt, ∃ p : parabolic x₁, ∃ k : K, g = (p : Gpt) * (k : Gpt))
  (hy₁K : ∀ g : Gpt, ∃ p : parabolic y₁, ∃ k : K, g = (p : Gpt) * (k : Gpt))
  (sq₀ : SquaredModulusCompatibility d₀ (radical_isClosed x₀) d₁ (radical_isClosed y₀))
  (sq₁ : SquaredModulusCompatibility b₀ (radical_isClosed x₁) b₁ (radical_isClosed y₁))
  (sq₂ : SquaredModulusCompatibility c₀ (radical_isClosed x₁) c₁ (radical_isClosed y₁))

local notation "J₀" => compactFamily χ hG K hK x₀ hx₀ hx₀K y₀ hy₀ hy₀K sq₀ A
local notation "J₁" => compactFamily χ hG K hK x₁ hx₁ hx₁K y₁ hy₁ hy₁K sq₁ A
local notation "J₂" => compactFamily ξ hG K hK x₁ hx₂ hx₁K y₁ hy₂ hy₁K sq₂ B
local notation "hDom" => pairFullDomainRegion_equalPair_reindex χ ξ hξ K hK A B eB
  x₀ y₀ x₁ y₁ hx₀ hx₁ ex eu ev
local notation "a₀" => compactPictureEqualPair χ K A d₀ ex eu b₀
local notation "a₁" => compactPictureEqualPair χ K A d₁ ey ev b₁
local notation "r₀" => commonLeviCompactReindex χ ξ x₁ hξ hx₁ K A B eB
local notation "r₁" => commonLeviCompactReindex χ ξ y₁ hξ hy₁ K A B eB

private theorem compactEqualPairSquare (x : X) (hx : x ∈ Ω) (hx' : x ∈ Ω₁) :
    (J₁ ⟨x, hx'⟩).comp (a₀).toLinearMap = (a₁).toLinearMap.comp (J₀ ⟨x, hx⟩) := by
  kexact compactFamily_equalPair χ K hK A x₀ y₀ x₁ y₁ hx₀ hy₀ hx₁ hy₁
    ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ x hx hx'

variable (p : RationalOperatorContinuationData Ω J₀)

private def reindexCharRestriction : CharacterPullback (normCharacters χ) (normCharacters ξ) :=
  schemeCharacterPullback (iso).symm

local notation "r" => reindexCharRestriction χ ξ hξ

/-- The parameter change going from the new Levi anchor to the original one. -/
abbrev compactContinuationParameterEquiv : Y ≃ₜ* X :=
  (r).parameter

local notation "f" => compactContinuationParameterEquiv χ ξ hξ

private theorem compactAnchorSquare (x : Ω₁) (hx : (r).parameter.symm x.val ∈ Ω₂) :
    (J₂ ⟨(r).parameter.symm x.val, hx⟩).comp (r₀).toLinearMap = (r₁).toLinearMap.comp (J₁ x) := by
  have hx' : res x.val ∈ Ω₂ := by kexact hx
  kexact commonLeviCompactFamily_reindex χ ξ x₁ y₁ hξ hx₁ hy₁ hG K hK
    hx₁K hy₁K A B eB sq₁ sq₂ x hx'

include eB ex eu ev in
private theorem pulledDomain (z : Y) (hz : z ∈ Ω₂) : (r).parameter z ∈ Ω := by
  kexact (hDom z).mpr hz

local notation "hΩ" => pulledDomain χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁ hx₀ hx₁ ex eu ev

include eB ex eu ev in
/-- The parameter equivalence matches the two convergent regions. -/
theorem compactContinuationParameter_fullDomain (z : Y) :
    f z ∈ Ω ↔ z ∈ Ω₂ := by
  constructor
  · intro hz
    have hz' : transp z ∈ Ω := by kexact hz
    exact (hDom z).mp hz'
  · exact hΩ z

include sq₁ in
private def compactReindexCore :=
  @transportThroughSquares
    (rationalPoints (parameterScheme χ)) _ _ _
    (rationalPoints (parameterScheme ξ)) _ _ _ (normCharacters χ) (normCharacters ξ)
    Ω Ω₁ Ω₂ V₀ V₁ (CompactInductionPicture b₀ K A) (CompactInductionPicture b₁ K A) W₀ W₁
    _ _ _ _ _ _ _ _ _ _ _ _ J₀ J₁ J₂

local notation "core" => compactReindexCore χ ξ hξ K hK A B x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂

include sq₁ in
private def compactReindexSource := core p r

local notation "source" => compactReindexSource χ ξ hξ K hK A B x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

include sq₁ in
private def compactReindexEqualPair := source a₀ a₁

local notation "equalPair" => compactReindexEqualPair χ ξ hξ K hK A B x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

include sq₁ in
private def compactReindexCoordinates := equalPair r₀ r₁

local notation "coords" => compactReindexCoordinates χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

include sq₁ in
private def compactReindexDomain := coords
  (pairFullDomainRegion_equalPair χ K hK A x₀ y₀ x₁ y₁ hx₀ hx₁ ex eu ev)

local notation "domain" => compactReindexDomain χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

include sq₁ in
private def compactReindexPair := domain
  (compactEqualPairSquare χ K hK A x₀ y₀ x₁ y₁ hx₀ hy₀ hx₁ hy₁
    ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁)

local notation "pair" => compactReindexPair χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

include sq₁ in
private def compactReindexAnchor := pair
  (compactAnchorSquare χ ξ hξ K hK A B eB x₁ y₁ hx₁ hy₁ hG hx₁K hy₁K sq₁ sq₂)

local notation "anchor" => compactReindexAnchor χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

include sq₁ in
/-- Transport a continuation through the equal parabolic presentations and the
common Levi. -/
def compactContinuationEqualPairReindex : RationalOperatorContinuationData Ω₂ J₂ :=
  anchor hΩ

local notation "p'" => compactContinuationEqualPairReindex χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

private theorem compactReindex_denominator :
    (p').denominator = (r).regularFunction p.denominator := rfl

local notation "hden" => compactReindex_denominator χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
  hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p

private theorem compactReindex_denominator_eval (z : Y) :
    (p').denominator.val z = p.denominator.val (f z) := by
  exact (congrArg (fun b => b.val z) hden).trans
    ((r).eval_regularFunction p.denominator z)

/-- The new regular region is the pullback of the original regular region. -/
theorem compactContinuationEqualPairReindex_regular (z : Y) :
    z ∈ (p').regularRegion ↔ f z ∈ p.regularRegion := by
  change (p').denominator.val z ≠ 0 ↔ p.denominator.val (f z) ≠ 0
  have h := compactReindex_denominator_eval χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
    hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p z
  rw [h]

private theorem compactReindex_numerator (z : Y) :
    (p').numerator z =
      (e₁).toLinearMap.comp ((p.numerator (f z)).comp (e₀).symm.toLinearMap) :=
  rfl

/-- Evaluation commutes with the changes of compact coordinates at a regular parameter. -/
theorem compactContinuationEqualPairReindex_apply (z : Y) (hz : f z ∈ p.regularRegion)
    (v : V₀) :
    let hreg := compactContinuationEqualPairReindex_regular χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
      hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p z
    (p').continuedOperator ⟨z, hreg.mpr hz⟩ (e₀ v) =
      e₁ (p.continuedOperator ⟨f z, hz⟩ v) := by
  intro hreg
  have hd := compactReindex_denominator_eval χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
    hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p z
  have hn := compactReindex_numerator χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
    hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p z
  kexact continuedApply_of_coordinates p e₀ e₁ (p') ⟨f z, hz⟩ ⟨z, hreg.mpr hz⟩ hd hn v

/-- Linear-map form of `compactContinuationEqualPairReindex_apply`: at a regular
parameter, the transported continuation after the source change of compact
coordinates is the target change of compact coordinates after the original
continuation. -/
theorem compactContinuationEqualPairReindex_comp (z : Y) (hz : f z ∈ p.regularRegion)
    (hz' : z ∈ (p').regularRegion) :
    ((p').continuedOperator ⟨z, hz'⟩).comp (e₀).toLinearMap =
      (e₁).toLinearMap.comp (p.continuedOperator ⟨f z, hz⟩) := by
  have hd := compactReindex_denominator_eval χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
    hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p z
  have hn := compactReindex_numerator χ ξ hξ K hK A B eB x₀ y₀ x₁ y₁
    hx₀ hy₀ hx₁ hy₁ ex ey eu ev hG hx₀K hy₀K hx₁K hy₁K sq₀ sq₁ sq₂ p z
  kexact continuedComp_of_coordinates p e₀ e₁ (p') ⟨f z, hz⟩ ⟨z, hz'⟩ hd hn

end DynamicCommonLeviCompact

end Langlands.Plancherel
