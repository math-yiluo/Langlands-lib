import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionLowerTestSection
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorBaseChange
import Langlands.Representation.Plancherel.CompactPictureNondegeneracy

/-! # Lower test sections with a prescribed value

Let `x̌` be a smooth functional on the conjugate `ⁿB` of a representation `B` of `M_I(F)` (a
representation of the Levi of the auxiliary cocharacter `ψ₊`), fixed by the Levi projections of
the points of `P(ψ₊) ∩ Q` for an open subgroup `Q` of `G(F)`. Then the same functional, read on
`B`, is fixed by the lower Levi projections of the points of `P(χ_s) ∩ K'` that map into `Q`
(`dualConjugate_fixed_lowerTest`). Hence there is a lower test section with value
`dualConjugateLinearEquiv … B x̌` on the lower test subgroup of `Q` (`exists_lowerTestSection`). -/

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Plancherel

section Projection

variable {G L : Type*} [Group G] [Group L] {P M U : Subgroup G} {PL ML UL : Subgroup L}

/-- **Projections along a homomorphism of semidirect decompositions.** If `e : L → G` maps the
parabolic, Levi and unipotent subgroups of one semidirect decomposition into those of another,
it carries the Levi projection of `p` to the Levi projection of `e p`. -/
theorem projection_map_of_le (h : IsSemidirectDecomposition P M U)
    (hL : IsSemidirectDecomposition PL ML UL) (e : L →* G) (hP : ∀ l ∈ PL, e l ∈ P)
    (hM : ∀ l ∈ ML, e l ∈ M) (hU : ∀ l ∈ UL, e l ∈ U) (p : PL) :
    ((h.projection ⟨e p, hP p p.2⟩ : M) : G) = e (hL.projection p : L) := by
  have key := (h.projection_eq_iff ⟨e p, hP p p.2⟩
    ⟨e (hL.projection p : L), hM _ (hL.projection p).2⟩).mpr (by
      change (e (hL.projection p : L))⁻¹ * e p ∈ U
      rw [← map_inv, ← map_mul]
      exact hU _ (hL.projection_inv_mul_mem p))
  rw [key]

end Projection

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

local instance lowerTestExistenceAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance lowerTestExistenceLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance lowerTestExistenceLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance lowerTestExistenceLeviFiniteType (J : Set (characterLattice T)) :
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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => RationalPointFamily.levi i ν I
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ψ₊" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i ζ' (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "θ₊" => CommGroupScheme.groupHom ζ' ≫ i
set_option hygiene false in
local notation "a₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "Č₊[" B "]" => (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).contragredient
set_option hygiene false in
local notation "dCLE" => dualConjugateLinearEquiv hG hi hν I I' hζ n hn hζ'
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "L" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "ιG₊" => lowerPointHom I' ζ' a₊
set_option hygiene false in
local notation "j" => Standard.leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "hj" => outer_isRepresentedBy (i := i) (ν := ν) I' ζ' a₊
set_option hygiene false in
local notation "hc" => Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "hReal" => auxiliary_realization hG hi hν I I' hζ n hn ζ' a₊
set_option hygiene false in
local notation "dS" => DynamicOppositeStandardIntertwining.decomposition χs
set_option hygiene false in
local notation "d₁" => commonDecomposition ψ₊ ψ₊ rfl

local instance lowerTestExistencePointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hn hζ' in
/-- The lower points map the Levi of `χ_s` into the Levi of `ψ₊`. -/
theorem lowerPointHom_mem_auxiliaryLevi (l : rationalPoints L)
    (hl : l ∈ DynamicOppositeStandardIntertwining.levi χs) :
    ιG₊ l ∈ DynamicOppositeStandardIntertwining.levi ψ₊ :=
  Subgroup.mem_subgroupOf.mp
    ((RealizedLeviTransport.centralizer_mem F θ₊ j hj hc χs ψ₊ hReal l).mp hl)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hn hζ' in
/-- The lower points map the radical of `χ_s` into the radical of `ψ₊`. -/
theorem lowerPointHom_mem_auxiliaryRadical (l : rationalPoints L)
    (hl : l ∈ DynamicOppositeStandardIntertwining.radical χs) :
    ιG₊ l ∈ DynamicOppositeStandardIntertwining.radical ψ₊ :=
  Subgroup.mem_subgroupOf.mp
    ((RealizedLeviTransport.unipotent_mem F θ₊ j hj hc χs ψ₊ hReal l).mp hl)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hG hi hν hζ hn hζ' in
/-- The Levi projection of `P(ψ₊)` at the image of a lower parabolic point is the image of its
lower Levi projection. -/
theorem auxiliaryProjection_lowerPointHom (p : DynamicOppositeStandardIntertwining.parabolic χs) :
    (((d₁).projection ⟨ιG₊ (p : rationalPoints L),
        lowerPointHom_mem_of_mem_lowerParabolic hG hi hν I I' hζ n hn ζ' a₊ p p.2⟩ :
        DynamicOppositeStandardIntertwining.levi ψ₊) : rationalPoints G) =
      ιG₊ ((dS).projection p : rationalPoints L) :=
  projection_map_of_le d₁ dS ιG₊
    (fun l hl => lowerPointHom_mem_of_mem_lowerParabolic hG hi hν I I' hζ n hn ζ' a₊ l hl)
    (fun l hl => lowerPointHom_mem_auxiliaryLevi hG hi hν I I' hζ n hn hζ' l hl)
    (fun l hl => lowerPointHom_mem_auxiliaryRadical hG hi hν I I' hζ n hn hζ' l hl) p

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

/-- **The dual action at a lower Levi point.** For `m` in the Levi of `χ_s` with image `ι(m)`
in the Levi of `ψ₊`, the action of `B^∨` at `e_s⁻¹ m` on `dualConjugateLinearEquiv … B x̌`
is the transported action of `(ⁿB)^∨` at `ι(m)` on `x̌`. Both linear functionals on `B`
evaluate `v` by applying `x̌` to `B((n⁻¹ ι(m) n)⁻¹) v`. -/
theorem pullback_contragredient_dualConjugate (m : DynamicOppositeStandardIntertwining.levi χs)
    (hm : ιG₊ (m : rationalPoints L) ∈ DynamicOppositeStandardIntertwining.levi ψ₊) (y : Č₊[B]) :
    (SmoothRep.pullback (eₛ).symm B.contragredient).representation m (dCLE B y) =
      dCLE B ((Č₊[B]).representation ⟨_, hm⟩ y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hg : (eₛ).symm m = conjugationEquiv (n : rationalPoints G)
      (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn ζ' a₊) ⟨_, hm⟩ :=
    Subtype.ext rfl
  have hinv : ((eₛ).symm m)⁻¹ = conjugationEquiv (n : rationalPoints G)
      (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn ζ' a₊) (⟨_, hm⟩⁻¹) := by
    rw [hg, map_inv]
  exact congrArg (fun g => (y : SmoothDual (SmoothRep.pullback (conjugationEquiv
    (n : rationalPoints G) (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn ζ' a₊)) B).representation).val
      (B.representation g v)) hinv

include hG hi hν hζ hn hζ' in
/-- **Fixedness of the dual conjugate on the lower test subgroup.** Let `x̌` be fixed by the Levi
projections of the points of `P(ψ₊) ∩ Q`. Then, read on `B`, it is fixed by the inducing action
of the lower compact picture at every point of `P(χ_s) ∩ K'` whose image lies in `Q`. -/
theorem dualConjugate_fixed_lowerTest (K' : OpenSubgroup (rationalPoints L))
    (Q : OpenSubgroup (rationalPoints G)) (x : Č₊[B])
    (hx : x ∈ fixedVectors ((Č₊[B]).representation.comp (d₁).projection)
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup)
    (p : (DynamicOppositeStandardIntertwining.parabolic χs).comap K'.toSubgroup.subtype)
    (hp : (p : K') ∈ lowerTestSubgroup K' ιG₊ Q.toSubgroup) :
    compactPictureInducingRepresentation dS K' (SmoothRep.pullback (eₛ).symm B.contragredient) p
      (dCLE B x) = dCLE B x := by
  let pL : DynamicOppositeStandardIntertwining.parabolic χs := ⟨((p : K') : rationalPoints L), p.2⟩
  have hP : ιG₊ (pL : rationalPoints L) ∈ DynamicOppositeStandardIntertwining.parabolic ψ₊ :=
    lowerPointHom_mem_of_mem_lowerParabolic hG hi hν I I' hζ n hn ζ' a₊ pL pL.2
  have hQ : ιG₊ (pL : rationalPoints L) ∈ Q := hp
  have hmem : (⟨_, hP⟩ : DynamicOppositeStandardIntertwining.parabolic ψ₊) ∈
      conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1 := by
    rw [mem_conjOpenSubgroup]
    simpa using hQ
  have hfix := hx ⟨_, hmem⟩
  have hm := lowerPointHom_mem_auxiliaryLevi hG hi hν I I' hζ n hn hζ'
    ((dS).projection pL : rationalPoints L) ((dS).projection pL).2
  have hproj : (d₁).projection ⟨_, hP⟩ = ⟨_, hm⟩ :=
    Subtype.ext (auxiliaryProjection_lowerPointHom hG hi hν I I' hζ n hn hζ' pL)
  change (SmoothRep.pullback (eₛ).symm B.contragredient).representation ((dS).projection pL)
      (dCLE B x) = dCLE B x
  rw [pullback_contragredient_dualConjugate hG hi hν I I' hζ n hn hζ' B _ hm x]
  congr 1
  rw [← hproj]
  exact hfix

include hG hi hν hζ hn hζ' in
/-- **Existence of lower test sections.** Under the hypothesis of `dualConjugate_fixed_lowerTest`,
the lower compact picture for the pullback of `B^∨` along `e_s⁻¹` has a section `t` with value
`dualConjugateLinearEquiv … B x̌` on the lower test subgroup `Q'` of `Q` and vanishing off
`(P(χ_s) ∩ K') Q'` (`compactTestSection`). -/
theorem exists_lowerTestSection (K' : OpenSubgroup (rationalPoints L))
    (Q : OpenSubgroup (rationalPoints G)) (x : Č₊[B])
    (hx : x ∈ fixedVectors ((Č₊[B]).representation.comp (d₁).projection)
      (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup) :
    ∃ t : CompactInductionPicture dS K' (SmoothRep.pullback (eₛ).symm B.contragredient),
      (∀ q : lowerTestSubgroup K' ιG₊ Q.toSubgroup, Induction.eval _ _ t q = dCLE B x) ∧
      (∀ k : K', k ∉ compactTestSupport (DynamicOppositeStandardIntertwining.parabolic χs) K'
        (lowerTestSubgroup K' ιG₊ Q.toSubgroup) → Induction.eval _ _ t k = 0) := by
  have hQo : IsOpen (lowerTestSubgroup K' ιG₊ Q.toSubgroup : Set K') :=
    isOpen_lowerTestSubgroup K' ιG₊ (continuous_lowerPointHom I' ζ' a₊) Q.isOpen
  have hfix := dualConjugate_fixed_lowerTest hG hi hν I I' hζ n hn hζ' B K' Q x hx
  exact ⟨compactTestSection dS K' _ _ (dCLE B x) hQo hfix,
    fun q => compactTestSection_eval_of_mem hQo hfix q,
    fun k hk => compactTestSection_eval_eq_zero hQo hfix k hk⟩

end Langlands.HarishChandraSchwartz.WeakExpansion
