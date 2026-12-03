import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorCompactTranslation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorBaseChange
import Langlands.Representation.Plancherel.CompactFamilyTestDual

/-! # The dual vector of a test functional of the positive c-integral

For a compact open subgroup `Q` and a smooth functional `x̌` on the positive conjugate of `B`,
take the test vector on `P(ψ₊) Q` with value `dualConjugateLinearEquiv … B x̌` at `1` in the
negative base. The compact picture of its reverse integral, transported through the inverse
compact translation by `n`, is the section `ǔ` of the compact picture for `B^∨`. When `n ∈ K`,
the section `ǔ` is right invariant under `Q ∩ K`. The compact pairing with `ǔ` on
`(Q ∩ K)`-invariant sections evaluates `x̌` on the positive compact integral at `1` and
multiplies by the upper test support mass under the hypotheses of
`compactPictureDualPairing_auxiliaryDualVector`. -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open StandardIntertwining UnramifiedOperatorFamily ActualCommonLeviTensor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance auxiliaryDualAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance auxiliaryDualLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance auxiliaryDualLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance auxiliaryDualLeviFiniteType (J : Set (characterLattice T)) :
    LocallyOfFiniteType (Standard.leviScheme i ν J).X.hom :=
  leviScheme_locallyOfFiniteType i ν J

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

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

attribute [local instance] ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "ψ₋" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i (-ζ') (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "a₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "a₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "c₊" => centralizer_auxiliary hG hi hν I I' hζ n hn ζ' a₊
set_option hygiene false in
local notation "c₋" => centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') a₋
set_option hygiene false in
local notation "A₊(" B ")" => conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B
set_option hygiene false in
local notation "Č₊[" B "]" => (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).contragredient
set_option hygiene false in
local notation "Č₋[" B "]" => conjugateRep hG hi hν I I' hζ n hn (-ζ') a₋ (B).contragredient
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'

local instance auxiliaryDualPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "par₊" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn ζ' a₊).symm
set_option hygiene false in
local notation "par₋" => rationalUnramifiedCharacterTransport
  (factorParameterIso hG hi hν I I' hζ n hn (-ζ') a₋).symm

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "fθ" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₊" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₊)
set_option hygiene false in
local notation "Lc₊" => cFactorCompactTranslation hG hi hν I I' hζ n hn ζ' a₊ K hK hPK
set_option hygiene false in
local notation "Lc₋" => cFactorCompactTranslation hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)
  (hδ₁ : SquaredModulusCompatibility
    (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
    (commonDecomposition ψ₋ θs c₋.symm) (radical_isClosed θs))
  (z : unramifiedCharacters ν₀)
  (h₁ : par₋ z⁻¹ ∈ pairFullDomainRegion ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs Č₋[B])
  (Q : OpenSubgroup (rationalPoints G)) (hQ : IsCompact (Q : Set (rationalPoints G)))
  (x : Č₊[B]) (hx : x ∈ fixedVectors (leviInflatedInducingRepresentation
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
      (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (conjOpenSubgroup (parabolic ψ₊) Q 1).toSubgroup)

/-- The test vector of `P(ψ₊)` on `Q` with value `dualConjugateLinearEquiv … B x̌` at `1` in the
base `ψ₋`. It is a section of the induction from `P(ψ₊)` of `ⁿ(B^∨)` twisted by `par₋ z⁻¹`. -/
def negativeBaseTestVector :
    UnramifiedLeviInduction (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
      (leviNormCharacters ψ₋) (parameterTransport ψ₋ (par₋ z⁻¹)) Č₋[B] :=
  sourceTestVector (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm)) (radical_isClosed ψ₊)
    (twistObject ψ₋ (par₋ z⁻¹) Č₋[B]) Q hQ (dCLE B x)
    (StandardIntertwining.mem_fixedVectors_of_levi_eq
      (levi_eq_of_centralizer_eq ψ₊ ψ₋ ψ₊ rfl (c₊.trans c₋.symm))
      (commonDecomposition ψ₊ ψ₊ rfl) (commonDecomposition ψ₋ ψ₊ (c₊.trans c₋.symm))
      (radical_isClosed ψ₊)
      (A₀ := twistObject ψ₊ (par₊ z)⁻¹ Č₊[B])
      (A₁ := twistObject ψ₋ (par₋ z⁻¹) Č₋[B])
      (dCLE B).toLinearMap
      (twistObject_apply_of_base_eq ψ₊ ψ₋ ψ₊ rfl (c₊.trans c₋.symm) Č₊[B] Č₋[B]
        (dCLE B).toLinearMap (dualConjugateLinearEquiv_intertwines hG hi hν I I' hζ n hn hζ' B)
        (par₊ z)⁻¹ (par₋ z⁻¹) (dualFactor_parameterTransport_eq hG hi hν I I' hζ n hn hζ' z))
      (conjOpenSubgroup (parabolic ψ₊) Q 1).toSubgroup hx)

/-- The compact picture, for the induction from `s·P = P(θ_s)` in the base `ψ₋`, of the reverse
integral `J_{s·P|P_s}` applied to `negativeBaseTestVector`. -/
def negativeBaseReverseSection : CompactInductionPicture (commonDecomposition ψ₋ θs c₋.symm) K
    Č₋[B] :=
  compactEquiv ψ₋ hG K hK θs c₋.symm fθ (par₋ z⁻¹) Č₋[B]
    (pairFamily ψ₋ K hK ψ₊ (c₊.trans c₋.symm) θs c₋.symm hδ₁ Č₋[B] ⟨_, h₁⟩
      (negativeBaseTestVector hG hi hν I I' hζ n hn hζ' B z Q hQ x hx))

/-- **The auxiliary dual vector.** The section `ǔ` of the compact picture of `Ind_P^G(B^∨)` whose
compact translation by `n` (in the base `ψ₋`, at the parameter `z⁻¹`) is
`negativeBaseReverseSection`. -/
def auxiliaryDualVector : CompactInductionPicture dM K B.contragredient :=
  (LinearEquiv.ofBijective (Lc₋ B.contragredient z⁻¹)
    (cFactorCompactTranslation_bijective hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
      B.contragredient z⁻¹)).symm
    (negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx)

set_option hygiene false in
local notation "ǔ" => auxiliaryDualVector hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx

include hG hi hν hζ hn hζ' in
/-- The compact translation by `n` of the auxiliary dual vector is `negativeBaseReverseSection`;
so for `n ∈ K` its value at `n⁻¹ k` is the value of that section at `k`. -/
theorem auxiliaryDualVector_eval_translate (hnK : (n : rationalPoints G) ∈ K) (k : K) :
    Induction.eval _ _ ǔ (representativeTranslate n K hnK k) =
      Induction.eval _ _
        (negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx) k := by
  rw [← cFactorCompactTranslation_eval_of_mem hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
    B.contragredient hnK z⁻¹ ǔ k]
  exact congrArg (fun w : CompactInductionPicture (commonDecomposition ψ₋ θs c₋.symm) K
      Č₋[B] => Induction.eval _ _ w k)
    ((LinearEquiv.ofBijective (Lc₋ B.contragredient z⁻¹)
      (cFactorCompactTranslation_bijective hG hi hν I I' hζ n hn (-ζ') a₋ K hK hPK
        B.contragredient z⁻¹)).apply_symm_apply _)

include hG hi hν hζ hn hζ' in
/-- **The values of the reverse integral in the two bases.** As functionals of `B`, the values
of `negativeBaseReverseSection` are those of the reverse integral `J_{s·P|P_s}` in the base `ψ₊`
of the test vector of `P(ψ₊)` on `Q` with value `x̌`. -/
theorem negativeBaseReverseSection_eval
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊) (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs))
    (h₀ : (par₊ z)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B]) (k : K) (y : B) :
    (Induction.eval _ _
        (negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx)
        k).val y =
      (Induction.eval (parabolic θs) (leviInflatedInducingRepresentation
        (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
        (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (pairFamily ψ₊ K hK ψ₊ rfl θs c₊.symm hδ₀ Č₊[B] ⟨_, h₀⟩
        (sourceTestVector (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
          (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]) Q hQ x hx)) (k : rationalPoints G)).val y := by
  have h := dualFactor_pairFamily_sourceTestVector_eval hG hi hν I I' hζ n hn hζ' K hK B hδ₀ hδ₁
    z h₀ h₁ Q hQ x hx (k : rationalPoints G)
  have hv := dualConjugateLinearEquiv_val hG hi hν I I' hζ n hn hζ' B
    (Induction.eval (parabolic θs) (leviInflatedInducingRepresentation
        (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
        (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]))
      (pairFamily ψ₊ K hK ψ₊ rfl θs c₊.symm hδ₀ Č₊[B] ⟨_, h₀⟩
        (sourceTestVector (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
          (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]) Q hQ x hx)) (k : rationalPoints G))
  rw [negativeBaseReverseSection, compactEquiv_eval, negativeBaseTestVector]
  exact (congrArg (fun φ : SmoothDual B.representation => φ.val y) h).symm.trans
    (congrArg (fun f => f y) hv)

include hG hi hν hζ hn hζ' in
/-- For `n ∈ K`, the compact translation by `n` (for the positive auxiliary factor) preserves
right invariance under a subgroup of `K`. -/
theorem cFactorCompactTranslation_eval_mul (hnK : (n : rationalPoints G) ∈ K)
    (w : unramifiedCharacters ν₀) (Q' : Subgroup K) (s : CompactInductionPicture dM K B)
    (hs : ∀ (q : Q') (k : K), Induction.eval _ _ s (k * q) = Induction.eval _ _ s k)
    (q : Q') (k : K) :
    Induction.eval _ _ (Lc₊ B w s) (k * q) = Induction.eval _ _ (Lc₊ B w s) k := by
  rw [cFactorCompactTranslation_eval_of_mem hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B hnK w s,
    cFactorCompactTranslation_eval_of_mem hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B hnK w s]
  have he : representativeTranslate n K hnK (k * (q : K)) =
      representativeTranslate n K hnK k * (q : K) := by
    apply Subtype.ext
    show (n : rationalPoints G)⁻¹ * ((k : rationalPoints G) * ((q : K) : rationalPoints G)) =
      (n : rationalPoints G)⁻¹ * (k : rationalPoints G) * ((q : K) : rationalPoints G)
    exact (mul_assoc _ _ _).symm
  rw [he]
  exact hs q _

include hG hi hν hζ hn hζ' in
/-- **The pairing with the auxiliary dual vector.** Let `n ∈ K` and `Q ≤ K`. Use the compact
form `J` of the forward integral `J_{P_s|s·P}` at `par₊ z`, and assume full convergence there and
of the reverse integral on `(ⁿB)^∨` at `(par₊ z)⁻¹`, with the squared-modulus compatibilities.
The coefficient representation `ⁿB ⊗ par₊ z` is admissible and both its normalized inductions
from `s·P` and `P_s` are irreducible. For every compact-picture section `s` of `Ind_P^G(B)` that
is right invariant under `Q ∩ K`, `⟨s, ǔ⟩_K = μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · x̌((J (Lc₊ s))(1))`,
where `Lc₊` is the positive compact translation. -/
theorem compactPictureDualPairing_auxiliaryDualVector (hnK : (n : rationalPoints G) ∈ K)
    (hQK : Q ≤ K) [Nontrivial (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B)]
    (hδ : SquaredModulusCompatibility (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs)
      (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊))
    (hδ₀ : SquaredModulusCompatibility (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊) (commonDecomposition ψ₊ θs c₊.symm) (radical_isClosed θs))
    (hz : par₊ z ∈ pairFullDomainRegion ψ₊ K hK θs c₊.symm ψ₊ A₊(B))
    (h₀ : (par₊ z)⁻¹ ∈ pairFullDomainRegion ψ₊ K hK ψ₊ rfl θs Č₊[B])
    (hA : (twistObject ψ₊ (par₊ z) A₊(B)).IsAdmissible)
    (hi₀ : ((normalizedInductionFunctor (commonDecomposition ψ₊ θs c₊.symm)
      (radical_isClosed θs)).obj (twistObject ψ₊ (par₊ z) A₊(B))).IsIrreducible)
    (hi₁ : ((normalizedInductionFunctor (commonDecomposition ψ₊ ψ₊ rfl)
      (radical_isClosed ψ₊)).obj (twistObject ψ₊ (par₊ z) A₊(B))).IsIrreducible)
    (s : CompactInductionPicture dM K B)
    (hs : ∀ (q : Q.toSubgroup.subgroupOf K.toSubgroup) (k : K),
      Induction.eval _ _ s (k * q) = Induction.eval _ _ s k) :
    compactPictureDualPairing dM K hK B s ǔ =
      ((CompactInduction.measure K hK (compactTestSupport (parabolic ψ₊) K
          (Q.toSubgroup.subgroupOf K.toSubgroup))).toReal : ℂ) *
        smoothDualPairing (A₊(B)).representation x
          (Induction.eval _ _ (compactFamily ψ₊ hG K hK θs c₊.symm fθ ψ₊ rfl f₊ hδ A₊(B)
            ⟨_, hz⟩ (Lc₊ B z s)) 1) := by
  have hu : ∀ (k : K) (y : B),
      (Induction.eval _ _ (compactFamily ψ₊ hG K hK ψ₊ rfl f₊ θs c₊.symm fθ hδ₀ Č₊[B]
        ⟨(par₊ z)⁻¹, h₀⟩ (compactEquiv ψ₊ hG K hK ψ₊ rfl f₊ (par₊ z)⁻¹ Č₊[B]
          (sourceTestVector (commonDecomposition ψ₊ ψ₊ rfl) (radical_isClosed ψ₊)
            (twistObject ψ₊ (par₊ z)⁻¹ Č₊[B]) Q hQ x hx))) k).val y =
        (Induction.eval _ _ ǔ (representativeTranslate n K hnK k)).val y := by
    intro k y
    rw [auxiliaryDualVector_eval_translate hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx
        hnK k,
      negativeBaseReverseSection_eval hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx hδ₀
        h₀ k y,
      compactFamily_eval, LinearEquiv.symm_apply_apply]
    rfl
  rw [← compactPictureDualPairing_cFactorCompactTranslation hG hi hν I I' hζ n hn ζ' a₊ K hK hPK B
    hnK z s _ ǔ hu]
  have hQo : IsOpen ((Q.toSubgroup.subgroupOf K.toSubgroup : Subgroup K) : Set K) :=
    Q.isOpen.preimage continuous_subtype_val
  exact ActualCommonLeviV3.compactPictureDualPairing_compactFamily_test ψ₊ A₊(B) K θs c₊.symm ψ₊
    rfl hG hK fθ f₊ hδ hδ₀ ⟨_, hz⟩ h₀ hA hi₀ hi₁ (Q.toSubgroup.subgroupOf K.toSubgroup) hQo x _
    (ActualCommonLeviV3.compactEquiv_sourceTestVector_eval_of_mem ψ₊ Č₊[B] K ψ₊ rfl hG hK f₊
      (par₊ z)⁻¹ Q hQ x hx)
    (ActualCommonLeviV3.compactEquiv_sourceTestVector_eval_eq_zero ψ₊ Č₊[B] K ψ₊ rfl hG hK f₊
      (par₊ z)⁻¹ Q hQ hQK x hx)
    (Lc₊ B z s)
    (ActualCommonLeviV3.compactFamily_eval_mul_of_eval_mul ψ₊ A₊(B) K θs c₊.symm ψ₊ rfl hG hK fθ
      f₊ hδ ⟨_, hz⟩ (Q.toSubgroup.subgroupOf K.toSubgroup) (Lc₊ B z s)
      (cFactorCompactTranslation_eval_mul hG hi hν I I' hζ n hn hζ' K hK hPK B hnK z _ s hs))

include hG hi hν hζ hn hζ' in
/-- **Right invariance of the auxiliary dual vector.** For `n ∈ K`, the auxiliary dual vector is
right invariant under `Q ∩ K`: its translate by `n` is the compact picture of the reverse
integral of a test vector on `Q`, which is right invariant under `Q`. -/
theorem auxiliaryDualVector_eval_mul (hnK : (n : rationalPoints G) ∈ K)
    (q : Q.toSubgroup.subgroupOf K.toSubgroup) (k : K) :
    Induction.eval _ _ ǔ (k * q) = Induction.eval _ _ ǔ k := by
  let k₀ : K := ⟨(n : rationalPoints G) * k, K.mul_mem hnK k.2⟩
  have e₁ : representativeTranslate n K hnK k₀ = k := by
    apply Subtype.ext
    show (n : rationalPoints G)⁻¹ * ((n : rationalPoints G) * (k : rationalPoints G)) =
      (k : rationalPoints G)
    group
  have e₂ : representativeTranslate n K hnK (k₀ * q) = k * q := by
    apply Subtype.ext
    show (n : rationalPoints G)⁻¹ * ((n : rationalPoints G) * (k : rationalPoints G) *
      ((q : K) : rationalPoints G)) = (k : rationalPoints G) * ((q : K) : rationalPoints G)
    group
  have hq : ((q : K) : rationalPoints G) ∈ Q := Subgroup.mem_subgroupOf.mp q.2
  have h1 := auxiliaryDualVector_eval_translate hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ
    x hx hnK (k₀ * q)
  have h2 := auxiliaryDualVector_eval_translate hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ
    x hx hnK k₀
  rw [e₂] at h1
  rw [e₁] at h2
  have h3 : Induction.eval _ _
        (negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx)
        (k₀ * q) =
      Induction.eval _ _
        (negativeBaseReverseSection hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx)
        k₀ := by
    rw [negativeBaseReverseSection, compactEquiv_eval, compactEquiv_eval]
    exact ActualCommonLeviV3.pairFamily_sourceTestVector_eval_mul ψ₋ Č₋[B] K ψ₊
      (c₊.trans c₋.symm) θs c₋.symm hK hδ₁ ⟨_, h₁⟩ Q hQ (dCLE B x) _
      (k₀ : rationalPoints G) ⟨((q : K) : rationalPoints G), hq⟩
  exact h1.trans (h3.trans h2.symm)

include hG hi hν hζ hn hζ' in
/-- **Invariance of the pairing with the auxiliary dual vector.** For `n ∈ K`, the compact pairing
with `ǔ` is unchanged when a section is translated on the right by an element of `Q ∩ K`. -/
theorem compactPictureDualPairing_compactPictureAction_auxiliaryDualVector
    (hnK : (n : rationalPoints G) ∈ K) (q : Q.toSubgroup.subgroupOf K.toSubgroup)
    (s : CompactInductionPicture dM K B) :
    compactPictureDualPairing dM K hK B (compactPictureAction dM K B (q : K) s) ǔ =
      compactPictureDualPairing dM K hK B s ǔ := by
  have hfix : compactPictureAction dM K B.contragredient (q : K) ǔ = ǔ :=
    Subtype.ext (Subtype.ext (funext fun k =>
      auxiliaryDualVector_eval_mul hG hi hν I I' hζ n hn hζ' K hK hPK B hδ₁ z h₁ Q hQ x hx hnK q
        k))
  conv_lhs => rw [← hfix]
  exact compactPictureDualPairing_compactPictureAction dM K hK B (q : K) s ǔ

end Langlands.HarishChandraSchwartz.WeakExpansion
