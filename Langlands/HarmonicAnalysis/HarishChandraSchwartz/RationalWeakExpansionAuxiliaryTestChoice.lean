import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryLowerTestExistence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryOuterCell
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionChainDomainProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorOpposite
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionMapsJacquet
import Langlands.Representation.Plancherel.SpecialCompactCommonLeviSplittingProof
import Langlands.GroupScheme.Dynamic.EqualCentralizerDeterminantBalance
import Langlands.Representation.Induction.CompactPairingDuality

/-! # Choices for the test-vector identity at one Weyl index

The ingredients of the dual identity at one Weyl index that are chosen rather than computed:
- a nonzero smooth functional `x̌` on the conjugate `ⁿπ` (`exists_conjugateDual_ne_zero`) and an
  identity neighbourhood on which the Levi projections of `P(ψ₊)` fix it
  (`exists_nhds_dualConjugate_fixed`, from the generic `exists_nhds_projection_fixed`);
- an identity neighbourhood on whose standard Levi points the modulus of `U'` is trivial
  (`exists_nhds_standardRadicalModulus`);
- the factorization `k = ū (m u')` of the points of an outer test subgroup
  (`outerTestSubgroup_factor`);
- the comparison of the lower compact `K' = K ∩ M'(F)` with `K` (`lowerPointHom_mem_iff`,
  `exists_lower_of_mem_levi`, `exists_lower_of_mem_parabolic`);
- the common-Levi splittings of the special compact `K` (`splitsAlong_of_special`);
- the nonempty interior of the convergence domain of the test-vector chain for a square-integrable
  `π` (`chainDomain_interior_nonempty_of_squareIntegrable`). -/

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

universe u uV uG

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Plancherel

section ProjectionFixed

variable {G : Type uG} [Group G] [TopologicalSpace G] {P M U : Subgroup G}

/-- **A neighbourhood fixing a vector through the Levi projection.** For a semidirect
decomposition `P = M ⋉ U` with continuous Levi projection and a vector `x` of a smooth
representation `A` of `M`, some identity neighbourhood `W` of `G` has `A(pr(p)) x = x` for every
`p ∈ P ∩ W`. -/
theorem exists_nhds_projection_fixed (h : IsSemidirectDecomposition P M U)
    (hm : Continuous h.projection) (A : SmoothRep.{0, uG, uV} ℂ M) (x : A) :
    ∃ W ∈ 𝓝 (1 : G), ∀ p : P, (p : G) ∈ W → A.representation (h.projection p) x = x := by
  obtain ⟨Hx, hHx⟩ := A.isSmooth x
  let Hp : OpenSubgroup P := Hx.comap h.projection hm
  obtain ⟨O, hO, he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp Hp.isOpen
  have h1 : (1 : G) ∈ O := by
    have hh : (1 : P) ∈ (Subtype.val : P → G) ⁻¹' O :=
      (Set.ext_iff.mp he (1 : P)).mpr Hp.one_mem
    exact hh
  refine ⟨O, hO.mem_nhds h1, fun p hp => ?_⟩
  have hpH : p ∈ Hp := (Set.ext_iff.mp he p).mp hp
  exact hHx ⟨_, hpH⟩

end ProjectionFixed

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open StandardIntertwining UnramifiedOperatorFamily Langlands.Jacquet
open Langlands.BruhatTits.SpecialCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance testChoiceAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance testChoiceLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance testChoiceLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance testChoiceLeviFiniteType (J : Set (characterLattice T)) :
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
local notation "θs" => CommGroupScheme.groupHom (conjugatedCocharacter i ζ n) ≫ i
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
local notation "L" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "ιG₊" => lowerPointHom I' ζ' a₊
set_option hygiene false in
local notation "j" => Standard.leviHom i ν (rootSet i ν I')
set_option hygiene false in
local notation "ιP" => RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer θ₊) j
  (outer_isRepresentedBy (i := i) (ν := ν) I' ζ' a₊) (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I'))
set_option hygiene false in
local notation "d₁" => commonDecomposition ψ₊ ψ₊ rfl
set_option hygiene false in
local notation "Mstd" => standardLeviPoints i ν (rootSet i ν I')
set_option hygiene false in
local notation "δN" => standardRadicalModulus i ν (rootSet i ν I')

local instance testChoicePointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

/-! ### A nonzero functional and its fixing neighbourhood -/

section Functional

variable (B : SmoothRep.{0, u, uV} ℂ 𝐌)

/-- The smooth dual of the conjugate `ⁿB` of a nonzero representation `B` has a nonzero
vector: smooth functionals separate the vectors of `ⁿB`, the Levi of `ψ₊` having a cofinal
supply of compact open subgroups. -/
theorem exists_conjugateDual_ne_zero [Nontrivial B] : ∃ x : Č₊[B], x ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B, v ≠ 0 := exists_ne (0 : B)
  have hcof := compactOpenCofinal_of_isClosed (levi_isClosed ψ₊)
  obtain ⟨lam, hlam⟩ := exists_smoothDual_ne_zero hcof
    (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).representation
    (conjugateRep hG hi hν I I' hζ n hn ζ' a₊ B).isSmooth v hv
  have hne : lam ≠ 0 := by
    rintro rfl
    exact hlam (by rw [map_zero, LinearMap.zero_apply])
  exact ⟨lam, hne⟩

/-- **A neighbourhood on which `x̌` is fixed by the Levi projections of `P(ψ₊)`.** For every
functional `x̌` on `ⁿB` there is an identity neighbourhood `W` of `G(F)` such that for every open
subgroup `Q ⊆ W`, `x̌` is fixed by the Levi projections of the points of `P(ψ₊) ∩ Q`. -/
theorem exists_nhds_dualConjugate_fixed (x : Č₊[B]) :
    ∃ W ∈ 𝓝 (1 : rationalPoints G), ∀ Q : OpenSubgroup (rationalPoints G),
      (Q : Set (rationalPoints G)) ⊆ W →
        x ∈ fixedVectors ((Č₊[B]).representation.comp (d₁).projection)
          (conjOpenSubgroup (DynamicOppositeStandardIntertwining.parabolic ψ₊) Q 1).toSubgroup := by
  obtain ⟨W, hW, hfix⟩ := exists_nhds_projection_fixed d₁ (projection_continuous ψ₊) (Č₊[B]) x
  refine ⟨W, hW, fun Q hQW => (Representation.mem_invariants _ _).mpr fun p => ?_⟩
  have hp : ((p : DynamicOppositeStandardIntertwining.parabolic ψ₊) : rationalPoints G) ∈ Q := by
    have h := mem_conjOpenSubgroup.mp p.2
    simpa using h
  exact hfix p (hQW hp)

end Functional

/-! ### The modulus and the factorization on an outer test subgroup -/

/-- Some identity neighbourhood of `G(F)` meets `M'(F)` inside the kernel of the modulus of
`U'`. -/
theorem exists_nhds_standardRadicalModulus :
    ∃ W ∈ 𝓝 (1 : rationalPoints G), ∀ m : Mstd, (m : rationalPoints G) ∈ W → δN m = 1 := by
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.mp
    (isOpen_ker_standardRadicalModulus (i := i) (ν := ν) (J := rootSet i ν I'))
  have hone : (1 : rationalPoints G) ∈ U := by
    have h : (1 : Mstd) ∈ ((δN).ker : Set Mstd) := (δN).ker.one_mem
    rw [← hUO] at h
    exact h
  refine ⟨U, hU.mem_nhds hone, fun m hm => ?_⟩
  have h : m ∈ ((δN).ker : Set Mstd) := by
    rw [← hUO]
    exact hm
  exact MonoidHom.mem_ker.mp h

include hG hi hν hζ' in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- **The factorization on an outer test subgroup.** Every point `k` of an outer test subgroup `Q`
for `ζ'` is a product `ū (m u')` with `ū` in the opposite radical `Ū'(F)`, `m ∈ Q ∩ M'(F)` and
`u' ∈ U'(F)` with `m u' ∈ Q`. -/
theorem outerTestSubgroup_factor {β : cocharacterLattice T} {Q : OpenSubgroup (rationalPoints G)}
    (hQ : IsOuterTestSubgroup i ζ' β Q) :
    ∀ k ∈ Q, ∃ u ∈ standardOppositeUnipotentPoints i ν (rootSet i ν I'),
      ∃ m : Mstd, (m : rationalPoints G) ∈ Q ∧
        ∃ u' ∈ standardUnipotentPoints i ν (rootSet i ν I'), (m : rationalPoints G) * u' ∈ Q ∧
          k = u * ((m : rationalPoints G) * u') := by
  intro k hk
  obtain ⟨k₁, hk₁Q, hk₁P, k₂, -, hk₂U, he⟩ :=
    IsOuterTestSubgroup.exists_mul_negRadical hG hi hQ (Q.inv_mem hk)
  obtain ⟨p, hpdef⟩ : ∃ p : DynamicOppositeStandardIntertwining.parabolic θ₊,
      (p : rationalPoints G) = k₁⁻¹ :=
    ⟨⟨k₁⁻¹, (DynamicOppositeStandardIntertwining.parabolic θ₊).inv_mem hk₁P⟩, rfl⟩
  have hpQ : (p : rationalPoints G) ∈ Q := by
    rw [hpdef]
    exact Q.inv_mem hk₁Q
  have hmQ := IsOuterTestSubgroup.projection_mem hG hi hQ p hpQ
  have hmL : (((decomposition θ₊).projection p : DynamicOppositeStandardIntertwining.levi θ₊) :
      rationalPoints G) ∈ Mstd := by
    rw [standardLeviPoints_eq_levi I' ζ' a₊]
    exact ((decomposition θ₊).projection p).2
  refine ⟨k₂⁻¹, ?_, ⟨_, hmL⟩, hmQ,
    (((decomposition θ₊).projection p : DynamicOppositeStandardIntertwining.levi θ₊) :
      rationalPoints G)⁻¹ * (p : rationalPoints G), ?_, ?_, ?_⟩
  · rw [standardOppositeUnipotentPoints_eq_radical_neg hG hi hν I' hζ']
    exact (DynamicOppositeStandardIntertwining.radical _).inv_mem hk₂U
  · rw [standardUnipotentPoints_eq_radical hG hi hν I' hζ']
    exact (decomposition θ₊).projection_inv_mul_mem p
  · simp only [mul_inv_cancel_left]
    exact hpQ
  · simp only [mul_inv_cancel_left, hpdef]
    rw [← mul_inv_rev, ← he, inv_inv]

/-! ### The lower compact subgroup -/

section Lower

variable (K : OpenSubgroup (rationalPoints G)) (K' : OpenSubgroup (rationalPoints L))
  (hlower : K'.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))

include hlower in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- A lower point lies in `K' = K ∩ M'(F)` exactly when its image in `G(F)` lies in `K`. -/
theorem lowerPointHom_mem_iff (l : rationalPoints L) : l ∈ K' ↔ ιG₊ l ∈ K := by
  change l ∈ K'.toSubgroup ↔ _
  rw [hlower]
  exact Iff.rfl

include hlower in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- A point of `K` in the Levi of `ζ'` is the image of a point of `K'`. -/
theorem exists_lower_of_mem_levi {g : rationalPoints G} (hgK : g ∈ K)
    (hg : g ∈ DynamicOppositeStandardIntertwining.levi θ₊) :
    ∃ k : K', ιG₊ (k : rationalPoints L) = g := by
  have he : ιG₊ ((ιP).symm ⟨g, hg⟩) = g :=
    congrArg Subtype.val ((ιP).apply_symm_apply ⟨g, hg⟩)
  refine ⟨⟨(ιP).symm ⟨g, hg⟩,
    (lowerPointHom_mem_iff hG hi hν I' hζ' K K' hlower _).mpr (by rw [he]; exact hgK)⟩, he⟩

include hlower in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- **Parabolic points of a special compact.** If `K` has the parabolic factorization of a
special compact subgroup, every point `p ∈ P(ζ') ∩ K` is `ι(k) u` with `k ∈ K'` and `u` in the
radical of `ζ'`. -/
theorem exists_lower_of_mem_parabolic
    (hfac : BruhatTits.SpecialCompact.HasParabolicFactorization i ν
      (K : Subgroup (rationalPoints G))) :
    ∀ p ∈ DynamicOppositeStandardIntertwining.parabolic θ₊, p ∈ K →
      ∃ k : K', (ιG₊ (k : rationalPoints L))⁻¹ * p ∈ DynamicOppositeStandardIntertwining.radical θ₊ := by
  intro p hp hpK
  have hL := standardLeviPoints_eq_levi I' ζ' a₊
  have hU := standardUnipotentPoints_eq_radical hG hi hν I' hζ'
  have dJ := isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I')
  let pp : DynamicOppositeStandardIntertwining.parabolic θ₊ := ⟨p, hp⟩
  have hm : (((decomposition θ₊).projection pp : DynamicOppositeStandardIntertwining.levi θ₊) :
      rationalPoints G) ∈ Mstd := by
    rw [hL]
    exact ((decomposition θ₊).projection pp).2
  have hu : (((decomposition θ₊).projection pp : DynamicOppositeStandardIntertwining.levi θ₊) :
      rationalPoints G)⁻¹ * p ∈ standardUnipotentPoints i ν (rootSet i ν I') := by
    rw [hU]
    exact (decomposition θ₊).projection_inv_mul_mem pp
  have hpP : p ∈ standardParabolicPoints i ν (rootSet i ν I') := by
    have e := (mul_inv_cancel_left (((decomposition θ₊).projection pp :
      DynamicOppositeStandardIntertwining.levi θ₊) : rationalPoints G) p).symm
    rw [e]
    exact (standardParabolicPoints i ν (rootSet i ν I')).mul_mem (dJ.levi_le hm)
      (dJ.unipotent_le hu)
  have hmem : p ∈ (((K : Subgroup (rationalPoints G)) ⊓ standardParabolicPoints i ν
      (rootSet i ν I') : Subgroup (rationalPoints G)) : Set (rationalPoints G)) :=
    SetLike.mem_coe.mpr (Subgroup.mem_inf.mpr ⟨hpK, hpP⟩)
  have h2 := (Set.ext_iff.mp (hfac _ (rootSet_subset i ν I')) p).mp hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp h2
  have ha' := Subgroup.mem_inf.mp (SetLike.mem_coe.mp ha)
  have hb' := Subgroup.mem_inf.mp (SetLike.mem_coe.mp hb)
  obtain ⟨k, hk⟩ := exists_lower_of_mem_levi hG hi hν I' hζ' K K' hlower ha'.1
    (by rw [← hL]; exact ha'.2)
  refine ⟨k, ?_⟩
  rw [hk, ← hab, inv_mul_cancel_left, ← hU]
  exact hb'.2

end Lower

/-! ### The special compact subgroup -/

section Special

variable {K : OpenSubgroup (rationalPoints G)}

omit [LocallyOfFiniteType G.X.hom] in
/-- The special maximal compact subgroup has the parabolic factorization. -/
theorem hasParabolicFactorization_of_special (hspec : IsSpecialVertexCompact ν hi K) :
    BruhatTits.SpecialCompact.HasParabolicFactorization i ν (K : Subgroup (rationalPoints G)) := by
  let := hi.isSplitSubtorus.mono
  obtain ⟨C, D, _, _, x, _, hc, he⟩ := hspec
  have hh : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν
      (K : Subgroup (rationalPoints G)) := he ▸ hc
  exact hh.2.2.2

include hG hν in
/-- **Common-Levi splittings of the special compact.** For cocharacters `t`, `m` of the maximal
split torus with the same centralizer, the special maximal compact subgroup `K` splits along
`t` and `m`. -/
theorem splitsAlong_of_special (hspec : IsSpecialVertexCompact ν hi K)
    {t m : cocharacterLattice T}
    (hEq : Dynamic.centralizer (CommGroupScheme.groupHom t ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom m ≫ i)) :
    CommonLeviSplitting.SplitsAlong K (CommGroupScheme.groupHom t ≫ i)
      (CommGroupScheme.groupHom m ≫ i) := by
  let := hG.smooth
  let := hi.isSplitSubtorus.mono
  obtain ⟨C, D, _, _, x, _, hc, he⟩ := hspec
  have hh : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν
      (K : Subgroup (rationalPoints G)) := he ▸ hc
  exact CommonLeviSplitting.specialCompactSplitsAlong hG hi hν K hh.2.2.1 hh.2.2.2 t m
    (fun c hc => latticePairing_eq_zero_iff_of_centralizer_eq hi.isSplitSubtorus.1 i t m hEq c
      (mem_relativeRoots.mp hc).2)

end Special

/-! ### The convergence domain of the test-vector chain -/

section Domain

set_option hygiene false in
local notation "M₁" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}

variable {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  [MeasurableSpace (M₁ ⧸ CM)]
  (mu : Measure (M₁ ⧸ CM)) [mu.IsHaarMeasure]

include hζ' in
/-- **The test-vector chain converges on a nonempty open set for a square-integrable `π`.**
A square-integrable `π` is unitarizable, so is its smooth dual, and both are admissible;
conjugation to the Levi of `θ_s` preserves these properties, `theta_parabolic_mul_compact` gives
`G(F) = (s·P)(F) K` and `isIwasawaPair_dynamicParabolic_of_minimal` gives `G(F) = P_s(F) K`, so
`chainDomainInteriorNonempty` applies. -/
theorem chainDomain_interior_nonempty_of_squareIntegrable [BorelSpace (M₁ ⧸ CM)]
    (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
    (hspec : IsSpecialVertexCompact ν hi K)
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G))) :
    (interior (chainDomain hG hi hν I I' hζ hζ' n hn K hK
      (thetaConjugateRep hG hi hν I hζ n π.obj)
      (thetaConjugateRep hG hi hν I hζ n π.obj.contragredient))).Nonempty := by
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : LocallyCompactSpace M₁ :=
    (isClosed_standardLeviPoints i ν (rootSet i ν I)).locallyCompactSpace
  have : mu.IsInvInvariant := leviSplitQuotientHaar_isInvInvariant hG hi hν I sc hs mu
  let hcof := compactOpenCofinal_of_nonarchimedean M₁
  have hunit : IsUnitarizable π.obj.representation :=
    HarishChandraSchwartz.isUnitarizable_of_isSquareIntegrableModCentralSubgroup CM hCM mu hcof hsq
  have hadm : π.obj.IsAdmissible := hsq.1
  have hdadm := (SmoothRep.isAdmissible_contragredient_iff hcof π.obj).mpr hadm
  have hdunit : IsUnitarizable π.obj.contragredient.representation := by
    obtain ⟨b⟩ := hunit
    let e := b.smoothDualEquiv hcof hadm
    exact (isUnitarizable_iff_of_conjugateEquiv
      (ρ := π.obj.representation) (σ := π.obj.contragredient.representation) e
      (b.toSmoothDual_apply_action hadm.1)).mp ⟨b⟩
  let e := thetaLeviConjugation hG hi hν I hζ n
  exact chainDomainInteriorNonempty hG hi hν I I' hζ hζ' n hn K hK _ _
    (isAdmissible_comp_continuousMulEquiv _ e.symm hadm) (hunit.comp e.symm.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv _ e.symm hdadm) (hdunit.comp e.symm.toMonoidHom)
    (theta_parabolic_mul_compact hG hi hν I hζ n hspec hPK)
    (factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ₊))

end Domain

end Langlands.HarishChandraSchwartz.WeakExpansion
