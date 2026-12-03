import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorCompact
import Langlands.Representation.Plancherel.CompactPictureTestPairing

/-! # Restriction of test sections to the lower Levi -/

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Plancherel

section LowerTestSubgroup

variable {G L : Type*} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
  (K : OpenSubgroup G) (K' : OpenSubgroup L) (e : L →* G)

/-- The points of `K'` that `e` maps into `Q`. -/
def lowerTestSubgroup (Q : Subgroup G) : Subgroup K' :=
  Q.comap (e.comp K'.toSubgroup.subtype)

omit [TopologicalSpace G] in
theorem mem_lowerTestSubgroup {Q : Subgroup G} {k : K'} :
    k ∈ lowerTestSubgroup K' e Q ↔ e k ∈ Q :=
  Iff.rfl

/-- The lower test subgroup of an open subgroup is open when `e` is continuous. -/
theorem isOpen_lowerTestSubgroup (he : Continuous e) {Q : Subgroup G}
    (hQ : IsOpen (Q : Set G)) : IsOpen (lowerTestSubgroup K' e Q : Set K') :=
  hQ.preimage (he.comp continuous_subtype_val)

variable {K K' e} {X : Type*} (hKL : ∀ k : K', e k ∈ K) (V : K → X)

/-- Right invariance under `Q` on `K` gives right invariance of the pullback under the lower
test subgroup. -/
theorem lowerTest_mul {Q : Subgroup G} (hV : ∀ k q : K, (q : G) ∈ Q → V (k * q) = V k)
    (k : K') (q : lowerTestSubgroup K' e Q) :
    V ⟨e ((k * q : K') : L), hKL _⟩ = V ⟨e k, hKL k⟩ := by
  have he : (⟨e ((k * q : K') : L), hKL _⟩ : K) = ⟨e k, hKL k⟩ * ⟨e (q : K'), hKL q⟩ :=
    Subtype.ext (map_mul e _ _)
  rw [he]
  exact hV _ _ q.property

/-- A function constant on `Q ∩ K` pulls back to a function constant on the lower test
subgroup. -/
theorem lowerTest_eval_of_mem {Q : Subgroup G} {x : X} (hVQ : ∀ k : K, (k : G) ∈ Q → V k = x)
    (q : lowerTestSubgroup K' e Q) : V ⟨e (q : K'), hKL q⟩ = x :=
  hVQ _ q.property

/-- **Support of the pullback.** Let `e` map `L` into `M_b`, with `e(l) ∈ P` only for
`l ∈ P_L`, and let every point of `Q ∩ M_b` be the image of a point of `K'`. If `V` vanishes at
the points of `K ∩ M_b` outside `(P ∩ M_b)(Q ∩ M_b)`, then its pullback vanishes off
`(P_L ∩ K') Q'`, where `Q'` is the lower test subgroup. -/
theorem lowerTest_eval_eq_zero [Zero X] {P Mb Q : Subgroup G} {PL : Subgroup L}
    (hMb : ∀ l, e l ∈ Mb) (hP : ∀ l, e l ∈ P → l ∈ PL)
    (hQK' : ∀ g ∈ Q, g ∈ Mb → ∃ k : K', e k = g)
    (hV0 : ∀ k : K, (k : G) ∈ Mb →
      (¬ ∃ p ∈ P, p ∈ Mb ∧ ∃ q ∈ Q, q ∈ Mb ∧ (k : G) = p * q) → V k = 0)
    (k : K') (hk : k ∉ compactTestSupport PL K' (lowerTestSubgroup K' e Q)) :
    V ⟨e k, hKL k⟩ = 0 := by
  refine hV0 _ (hMb _) ?_
  rintro ⟨p, hp, -, q, hq, hqM, he⟩
  obtain ⟨l, hl⟩ := hQK' q hq hqM
  apply hk
  refine ⟨k * l⁻¹, ?_, l, ?_, by group⟩
  · apply hP
    change e ((k : L) * (l : L)⁻¹) ∈ P
    have he' : e k = p * q := he
    rw [map_mul, map_inv, hl, he', mul_inv_cancel_right]
    exact hp
  · exact (mem_lowerTestSubgroup K' e).mpr (hl ▸ hq)

end LowerTestSubgroup

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open StandardIntertwining UnramifiedOperatorFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance lowerTestAmbientAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance lowerTestLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance lowerTestLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance lowerTestLeviFiniteType (J : Set (characterLattice T)) :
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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ψα" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
local instance lowerTestPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "j" => Standard.leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "L" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "θα" => CommGroupScheme.groupHom α ≫ i
set_option hygiene false in
local notation "hj" => outer_isRepresentedBy (i := i) (ν := ν) I' α hα
set_option hygiene false in
local notation "hc" => Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "hReal" => auxiliary_realization hG hi hν I I' hζ n hn α hα
set_option hygiene false in
local notation "d₁" => commonDecomposition ψα ψα rfl
set_option hygiene false in
local notation "X" => unramifiedCharacters ν₀
set_option hygiene false in
local notation "A(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "ι" => RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θα) j hj hc

/-- The lower points mapped into `G(F)`: `l ↦ j(l)` through the outer Levi. -/
def lowerPointHom : rationalPoints L →* rationalPoints G :=
  (DynamicOppositeStandardIntertwining.levi θα).subtype.comp (ι).toMulEquiv.toMonoidHom

set_option hygiene false in
local notation "ιG" => lowerPointHom I' α hα

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
theorem lowerPointHom_apply (l : rationalPoints L) :
    ιG l = ((ι l : DynamicOppositeStandardIntertwining.levi θα) : rationalPoints G) :=
  rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
theorem continuous_lowerPointHom : Continuous (ιG) :=
  continuous_subtype_val.comp (ι).continuous

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
theorem lowerPointHom_mem_levi (l : rationalPoints L) :
    ιG l ∈ DynamicOppositeStandardIntertwining.levi θα :=
  (ι l).property

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- The map of lower points does not depend on the outer cocharacter: for two cocharacters
`α`, `α'` with the same centralizer `M'`, both maps send `l` to its image `j(l)` in `G(F)`. -/
theorem lowerPointHom_eq_of_centralizer (α' : cocharacterLattice T)
    (hα' : Dynamic.centralizer (CommGroupScheme.groupHom α' ≫ i) =
      standardLevi i ν (rootSet i ν I')) (l : rationalPoints L) :
    ιG l = lowerPointHom I' α' hα' l :=
  (lowerPointHom_apply I' α hα l).trans
    ((RepresentedDynamicTransport.pointEquiv_apply_coe F _ j hj hc l).trans
      ((RepresentedDynamicTransport.pointEquiv_apply_coe F _ j
        (outer_isRepresentedBy (i := i) (ν := ν) I' α' hα') hc l).symm.trans
        (lowerPointHom_apply I' α' hα' l).symm))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hn hα in
/-- A lower point that `ι` maps into the auxiliary parabolic `P(ψ_α)` lies in the parabolic of
the lower cocharacter `χ_s`. -/
theorem mem_lowerParabolic_of_lowerPointHom_mem (l : rationalPoints L)
    (hl : ιG l ∈ DynamicOppositeStandardIntertwining.parabolic ψα) :
    l ∈ DynamicOppositeStandardIntertwining.parabolic χs :=
  (RealizedLeviTransport.parabolic_mem F θα j hj hc χs ψα hReal l).mpr hl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hn hα in
/-- Conversely, `ι` maps the parabolic `P(χ_s)` of the lower cocharacter into the auxiliary
parabolic `P(ψ_α)`. -/
theorem lowerPointHom_mem_of_mem_lowerParabolic (l : rationalPoints L)
    (hl : l ∈ DynamicOppositeStandardIntertwining.parabolic χs) :
    ιG l ∈ DynamicOppositeStandardIntertwining.parabolic ψα :=
  (RealizedLeviTransport.parabolic_mem F θα j hj hc χs ψα hReal l).mp hl

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

section Lower

variable (K' : OpenSubgroup (rationalPoints L)) (hK' : IsCompact (K' : Set (rationalPoints L)))
  (hPK' : ∀ g : rationalPoints L, ∃ p : DynamicOppositeStandardIntertwining.parabolic χs,
    ∃ k : K', g = (p : rationalPoints L) * (k : rationalPoints L))

set_option hygiene false in
local notation "Rc" => cFactorCompactRestriction hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'

include hG hi hν hζ hn hα in
/-- When `K'` maps into `K`, the lower compact restriction is evaluation at the image point:
the outer half character is trivial on `K`. -/
theorem cFactorCompactRestriction_eval_of_mem
    (hKL : ∀ k : K', ιG (k : rationalPoints L) ∈ K)
    (z : X) (v : CompactInductionPicture d₁ K (A(B))) (k : K') :
    ((Rc z v).1.1 k : B) = (v.1.1 ⟨_, hKL k⟩ : B) := by
  have h := cFactorCompactRestriction_eval hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
    hKL z v k
  have h1 := HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen
    (radical θα) (DynamicOppositeStandardIntertwining.levi θα) (radical_isClosed θα)
    (decomposition θα).levi_le_normalizer (levi_isClosed θα) K hK
    (p := ι (k : rationalPoints L)) (hKL k)
  rw [h1, inv_one, one_smul] at h
  exact h

include hG hi hν hζ hn hα in
/-- Right invariance of a compact section under `Q` gives right invariance of its lower
restriction under the lower test subgroup. -/
theorem cFactorCompactRestriction_mul_lowerTest
    (hKL : ∀ k : K', ιG (k : rationalPoints L) ∈ K) (z : X)
    (v : CompactInductionPicture d₁ K (A(B))) {Q : Subgroup (rationalPoints G)}
    (hv : ∀ k q : K, (q : rationalPoints G) ∈ Q → (v.1.1 (k * q) : B) = v.1.1 k)
    (q : lowerTestSubgroup K' ιG Q) (k : K') :
    ((Rc z v).1.1 (k * q) : B) = (Rc z v).1.1 k := by
  rw [cFactorCompactRestriction_eval_of_mem hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
      hKL z v (k * q),
    cFactorCompactRestriction_eval_of_mem hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
      hKL z v k]
  exact lowerTest_mul hKL (fun k : K => (v.1.1 k : B)) hv k q

include hG hi hν hζ hn hα in
/-- A compact section equal to `x` on `Q ∩ K` restricts to a lower section equal to `x` on the
lower test subgroup. -/
theorem cFactorCompactRestriction_eval_lowerTest
    (hKL : ∀ k : K', ιG (k : rationalPoints L) ∈ K) (z : X)
    (v : CompactInductionPicture d₁ K (A(B))) {Q : Subgroup (rationalPoints G)} {x : B}
    (hv : ∀ k : K, (k : rationalPoints G) ∈ Q → (v.1.1 k : B) = x)
    (q : lowerTestSubgroup K' ιG Q) :
    ((Rc z v).1.1 (q : K') : B) = x := by
  rw [cFactorCompactRestriction_eval_of_mem hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
      hKL z v (q : K')]
  exact lowerTest_eval_of_mem hKL (fun k : K => (v.1.1 k : B)) hv q

include hG hi hν hζ hn hα in
/-- **Support of the lower restriction.** Let `P` be a subgroup of `G(F)` such that a lower
point `l` with `ι(l) ∈ P` lies in the parabolic `P(χ_s)`. Suppose every point of `Q ∩ M(α)` is
the image of a point of `K'`, and that the compact section `v` vanishes at the points of
`K ∩ M(α)` outside `(P ∩ M(α))(Q ∩ M(α))`. Then its lower restriction vanishes off
`(P(χ_s) ∩ K') Q'`, where `Q'` is the lower test subgroup of `Q`. -/
theorem cFactorCompactRestriction_eval_eq_zero
    (hKL : ∀ k : K', ιG (k : rationalPoints L) ∈ K) (z : X)
    (v : CompactInductionPicture d₁ K (A(B))) {P Q : Subgroup (rationalPoints G)}
    (hP : ∀ l : rationalPoints L, ιG l ∈ P → l ∈ DynamicOppositeStandardIntertwining.parabolic χs)
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θα → ∃ k : K', ιG k = g)
    (hv : ∀ k : K, (k : rationalPoints G) ∈ DynamicOppositeStandardIntertwining.levi θα →
      (¬ ∃ p ∈ P, p ∈ DynamicOppositeStandardIntertwining.levi θα ∧ ∃ q ∈ Q,
          q ∈ DynamicOppositeStandardIntertwining.levi θα ∧ (k : rationalPoints G) = p * q) →
        (v.1.1 k : B) = 0)
    (k : K')
    (hk : k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      (lowerTestSubgroup K' ιG Q)) :
    ((Rc z v).1.1 k : B) = 0 := by
  rw [cFactorCompactRestriction_eval_of_mem hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
      hKL z v k]
  exact lowerTest_eval_eq_zero hKL (fun k : K => (v.1.1 k : B))
    (lowerPointHom_mem_levi I' α hα) hP hQK' hv k hk

include hG hi hν hζ hn hα in
/-- The support statement for `P = P(ψ_α)`, the auxiliary parabolic of the factor. -/
theorem cFactorCompactRestriction_eval_eq_zero_of_auxiliary
    (hKL : ∀ k : K', ιG (k : rationalPoints L) ∈ K) (z : X)
    (v : CompactInductionPicture d₁ K (A(B))) {Q : Subgroup (rationalPoints G)}
    (hQK' : ∀ g ∈ Q, g ∈ DynamicOppositeStandardIntertwining.levi θα → ∃ k : K', ιG k = g)
    (hv : ∀ k : K, (k : rationalPoints G) ∈ DynamicOppositeStandardIntertwining.levi θα →
      (¬ ∃ p ∈ DynamicOppositeStandardIntertwining.parabolic ψα,
        p ∈ DynamicOppositeStandardIntertwining.levi θα ∧ ∃ q ∈ Q,
          q ∈ DynamicOppositeStandardIntertwining.levi θα ∧ (k : rationalPoints G) = p * q) →
        (v.1.1 k : B) = 0)
    (k : K')
    (hk : k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
      (lowerTestSubgroup K' ιG Q)) :
    ((Rc z v).1.1 k : B) = 0 :=
  cFactorCompactRestriction_eval_eq_zero hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' hKL z v
    (mem_lowerParabolic_of_lowerPointHom_mem hG hi hν I I' hζ n hn α hα) hQK' hv k hk

end Lower

end Langlands.HarishChandraSchwartz.WeakExpansion
