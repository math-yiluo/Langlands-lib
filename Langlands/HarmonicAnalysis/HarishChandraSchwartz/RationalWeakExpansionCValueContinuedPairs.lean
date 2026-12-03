import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakContinuedFactorCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorContinuation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueCoefficient

/-! # The c-value through two regular continued pairs

The value of a regular extension `CExtensionAt` at a unitary character is computed through two
continued pairs of the signed auxiliary factors that are regular at the transported parameter
and at its inverse. Each pair gives a clearing numerator and denominator for the actual compact
factor on the transported interior of the joint convergence domain; the two clearings build a
second regular extension, and `CExtensionAt.value_eq` identifies the values. -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.Plancherel.UnramifiedOperatorFamily

section Clearing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [TopologicalSpace (GroupScheme.rationalPoints G)]
  (hp : Continuous (rationalValuationImageProjection G))
  (hG : GroupScheme.IsConnectedReductive G)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

set_option hygiene false in
local notation "XG" => unramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul)

include hp hG in
/-- **Clearing propagates from an open subset.** Let `p` be a whole-operator continuation of a
family `A` on a region `D`. If a global polynomial numerator `N` and a regular function `d`
satisfy `N = d • A` on a nonempty open subset of `D`, then `N = d • A` on all of `D`. -/
theorem RationalOperatorContinuationData.clears_of_isOpen {D : Set XG}
    {A : D → V →ₗ[ℂ] W} (p : RationalOperatorContinuationData D A)
    (d : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters G ψ).toMul))
    (N : XG → V →ₗ[ℂ] W) (hN : IsPolynomialOperatorOn Set.univ (fun χ => N χ.val))
    {U : Set XG} (hU : IsOpen U) (hne : U.Nonempty) (hUD : U ⊆ D)
    (hc : ∀ χ (hχ : χ ∈ U), N χ = d.val χ • A ⟨χ, hUD hχ⟩) (χ : D) :
    N χ.val = d.val χ.val • A χ := by
  apply LinearMap.ext
  intro v
  have hpoly : IsPolynomialOn Set.univ (fun ψ : (Set.univ : Set XG) =>
      p.denominator.val ψ.val • N ψ.val v - d.val ψ.val • p.numerator ψ.val v) :=
    ((hN v).regular_smul p.denominator).sub ((p.polynomial v).regular_smul d)
  have h0 := rationalUnramifiedPolynomial_eq_zero_of_isOpen G hp hG hU hne
    (fun _ _ => Set.mem_univ _) _ hpoly
    (by
      intro ψ hψ
      dsimp only
      rw [hc ψ hψ, p.clears ⟨ψ, hUD hψ⟩]
      simp only [LinearMap.smul_apply, smul_smul, mul_comm, sub_self])
    ⟨χ.val, Set.mem_univ _⟩
  have h1 : p.denominator.val χ.val • N χ.val v =
      p.denominator.val χ.val • (d.val χ.val • A χ v) := by
    refine (sub_eq_zero.mp h0).trans ?_
    rw [p.clears χ, LinearMap.smul_apply, smul_smul, smul_smul, mul_comm]
  exact smul_right_injective W (p.denominator_nonzero χ) h1

end Clearing

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [IsAffine J.X.left]
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] {V₂ : Type*} [AddCommGroup V₂] [Module ℂ V₂]
  {W₁ : Type*} [AddCommGroup W₁] [Module ℂ W₁] {W₂ : Type*} [AddCommGroup W₂] [Module ℂ W₂]

local instance continuedPairsTransportTopology (Y : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine Y.X.left] : TopologicalSpace (GroupScheme.rationalPoints Y) :=
  rationalPointTopology F Y.X

set_option hygiene false in
local notation "χ(" Y ")" => unramifiedCharacters (fun a => (rationalNormCharacters Y a).toMul)

/-- **Polynomial families under parameter transport and composition.** If `N` is a polynomial
family of operators on the unramified characters of `J` and `L` a polynomial family on those of
`H`, then for an isomorphism `e : H ≅ J` the family `z ↦ R ∘ N(e_* z) ∘ L(z)` is polynomial,
for any fixed linear map `R`. -/
theorem IsPolynomialOperatorOn.transport_comp (e : H ≅ J) {N : χ(J) → V₂ →ₗ[ℂ] W₁}
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val)) {L : χ(H) → V₁ →ₗ[ℂ] V₂}
    (hL : IsPolynomialOperatorOn Set.univ (fun z => L z.val)) (R : W₁ →ₗ[ℂ] W₂) :
    IsPolynomialOperatorOn Set.univ
      (fun z => R ∘ₗ N (rationalUnramifiedCharacterTransport e z.val) ∘ₗ L z.val) := by
  have hP : IsPolynomialOperatorOn Set.univ (fun z : (Set.univ : Set χ(H)) =>
      N (rationalUnramifiedCharacterTransport e z.val)) := fun v => by
    simpa only [Set.preimage_univ, Function.comp_def, Set.restrictPreimage, Set.MapsTo.restrict,
      Subtype.map] using (hN v).parameterPullback e
  exact (hP.comp hL).postcomp R

end Transport

section Univ

variable {H H' : Type*} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  {J : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- **Polynomial families under inversion of the parameter**, on all parameters. -/
theorem IsPolynomialOperatorOn.inv_univ {ν : J → H →* ℝ≥0ˣ}
    {A : unramifiedCharacters ν → V →ₗ[ℂ] W}
    (hA : IsPolynomialOperatorOn Set.univ (fun y => A y.val)) :
    IsPolynomialOperatorOn Set.univ
      (fun y : (Set.univ : Set (unramifiedCharacters ν)) => A y.val⁻¹) :=
  fun v => (hA v).inversion

/-- **Polynomial families under the character homeomorphism of an isomorphism of topological
groups**, on all parameters. -/
theorem IsPolynomialOperatorOn.transport_univ (e : H ≃ₜ* H') (ν : J → H →* ℝ≥0ˣ)
    {A : unramifiedCharacters ν → V →ₗ[ℂ] W}
    (hA : IsPolynomialOperatorOn Set.univ (fun y => A y.val)) :
    IsPolynomialOperatorOn Set.univ
      (fun w : (Set.univ : Set (unramifiedCharacters
          (fun j => (ν j).comp e.symm.toMulEquiv.toMonoidHom))) =>
        A ((unramifiedCharactersHomeomorph e ν).symm w.val)) := by
  intro v
  obtain ⟨r, b, u, hu⟩ := hA v
  exact ⟨r, fun j => unramifiedRegularFunctionsEquiv e ν (b j), u,
    fun y => hu ⟨(unramifiedCharactersHomeomorph e ν).symm y.val, Set.mem_univ _⟩⟩

end Univ

end Langlands.Plancherel.UnramifiedOperatorFamily

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily DynamicCommonLeviComposition
open DynamicCommonLeviCompact DynamicCommonLeviContinuation
open DynamicOppositeCanonicalScalar ActualCommonLeviTensor UnramifiedOperatorFamily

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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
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

local instance cValuePairsPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

section Factor

variable (α : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (B : SmoothRep.{0, u, uV} ℂ M₁)

set_option hygiene false in
local notation "ψ" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i α (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "hθψ" => (centralizer_auxiliary hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "Bconj(" B ")" => conjugateRep hG hi hν I I' hζ n hn α hα B
set_option hygiene false in
local notation "E" => (factorParameterIso hG hi hν I I' hζ n hn α hα).symm
set_option hygiene false in
local notation "par" => rationalUnramifiedParameterHomeomorph E
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ)
set_option hygiene false in
local notation "Dα" => cFactorConvergenceRegion hG hi hν I I' hζ n hn α hα K hK B
set_option hygiene false in
local notation "Pair" => ContinuedPair ψ hG K hK θs hθψ f₀ ψ rfl f₁ (Bconj(B))

/-- The parameters of `M` whose auxiliary parameter lies in the starting region of a continued
pair lie in the convergence region of the factor. -/
theorem continuedPairRegion_subset (p : Pair) : par ⁻¹' p.region ⊆ Dα :=
  (Set.preimage_mono p.converges).trans
    (cFactorConvergenceRegion_eq hG hi hν I I' hζ n hn α hα K hK B).superset

variable (K' : OpenSubgroup (rationalPoints 𝐋))
  (hK' : IsCompact (K' : Set (rationalPoints 𝐋)))
  (hPK' : ∀ g : rationalPoints 𝐋, ∃ q : parabolic χs, ∃ k : K', g = (q : _) * (k : _))

set_option hygiene false in
local notation "Lc" => cFactorCompactTranslation hG hi hν I I' hζ n hn α hα K hK hPK B
set_option hygiene false in
local notation "Rc" => cFactorCompactRestriction hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK'
set_option hygiene false in
local notation "ι" => RepresentedDynamicTransport.pointEquiv F
  (Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i)) (Standard.leviHom i ν (rootSet i ν I'))
  (outer_isRepresentedBy (i := i) (ν := ν) I' α hα) (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I'))
set_option hygiene false in
local notation "factorCompact" =>
  cFactorOnCompact hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK'
set_option hygiene false in
local notation "CS" => CompactInductionPicture
  (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K B
set_option hygiene false in
local notation "CL" => CompactInductionPicture (decomposition χs) K'
  (SmoothRep.pullback (lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
    (rootSet_subset i ν I) ζ hζ n hn).symm B)

/-- The polynomial numerator of a continued pair, pulled back to the parameters of `M` and read
between the compact translation and the compact restriction at the trivial parameter. -/
def continuedPairNumerator (p : Pair) (y : X) : CS →ₗ[ℂ] CL :=
  Rc 1 ∘ₗ p.presentation.numerator (par y) ∘ₗ Lc y

/-- The denominator of a continued pair, pulled back to the parameters of `M`. -/
def continuedPairDenominator (p : Pair) : unramifiedRegularFunctions ν₀ :=
  (rationalUnramifiedRegularFunctionsEquiv E).symm p.presentation.denominator

/-- The pulled-back denominator at `y` is the denominator of the pair at the auxiliary
parameter of `y`. -/
theorem continuedPairDenominator_val (p : Pair) (y : X) :
    (continuedPairDenominator hG hi hν I I' hζ n hn α hα K hK hPK B p).val y =
      p.presentation.denominator.val (par y) :=
  rfl

/-- The pulled-back numerator of a continued pair is polynomial on all parameters of `M`. -/
theorem continuedPairNumerator_polynomial (p : Pair) :
    IsPolynomialOperatorOn Set.univ (fun y : (Set.univ : Set X) =>
      continuedPairNumerator hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' p y.val) :=
  IsPolynomialOperatorOn.transport_comp E p.presentation.polynomial
    (cFactorCompactTranslation_polynomial hG hi hν I I' hζ n hn α hα K hK hPK B) (Rc 1)

private theorem comp_eq_smul_of_clears {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {a : ℂ} {R R' : W₁ →ₗ[ℂ] W₂} {N T : V₂ →ₗ[ℂ] W₁} {L : V₁ →ₗ[ℂ] V₂}
    {A : V₁ →ₗ[ℂ] W₂} (hN : N = a • T) (hR : R = R') (hA : A = R' ∘ₗ T ∘ₗ L) :
    R ∘ₗ N ∘ₗ L = a • A := by
  subst hN hR hA
  rw [LinearMap.smul_comp, LinearMap.comp_smul]

private theorem smul_comp_eq_of_eq {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {a : ℂ} {R R' : W₁ →ₗ[ℂ] W₂} {N : V₂ →ₗ[ℂ] W₁} {L : V₁ →ₗ[ℂ] V₂}
    (hR : R = R') : a • (R ∘ₗ N ∘ₗ L) = R' ∘ₗ (a • N) ∘ₗ L := by
  subst hR
  rw [LinearMap.smul_comp, LinearMap.comp_smul]

/-- On the pulled-back starting region of a continued pair, the actual compact factor is the
restricted compact family of the pair between the compact translation and the compact
restriction. -/
theorem continuedPairCompact_eq (p : Pair) (y : X) (hy : y ∈ par ⁻¹' p.region) :
    factorCompact ⟨y, continuedPairRegion_subset hG hi hν I I' hζ n hn α hα K hK hPK B p hy⟩ =
      Rc y ∘ₗ restrictedCompactFamily ψ hG K hK θs hθψ f₀ ψ rfl f₁ p.modulus (Bconj(B))
        p.region p.converges ⟨par y, Set.mem_preimage.mp hy⟩ ∘ₗ Lc y :=
  cFactorOnCompact_eq hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' _

/-- The pulled-back denominator does not vanish where the auxiliary parameter lies in the
regular region of the pair. -/
theorem continuedPairDenominator_ne_zero (p : Pair) (x : X) (hx : par x ∈ p.regularRegion) :
    (continuedPairDenominator hG hi hν I I' hζ n hn α hα K hK hPK B p).val x ≠ 0 :=
  hx

/-- On the pulled-back starting region of a continued pair, its pulled-back numerator equals
its pulled-back denominator times the actual compact factor. -/
theorem continuedPairNumerator_eq (hKL : ∀ k : K', ((ι (k : rationalPoints 𝐋)) : rationalPoints G) ∈ K)
    (p : Pair) (y : X) (hy : y ∈ par ⁻¹' p.region) :
    continuedPairNumerator hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' p y =
      (continuedPairDenominator hG hi hν I I' hζ n hn α hα K hK hPK B p).val y •
        factorCompact ⟨y, continuedPairRegion_subset hG hi hν I I' hζ n hn α hα K hK hPK B p hy⟩ :=
  comp_eq_smul_of_clears (p.presentation.clears ⟨par y, Set.mem_preimage.mp hy⟩)
    (cFactorCompactRestriction_eq hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' hKL 1 y)
    (continuedPairCompact_eq hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' p y hy)

/-- At a point of the denominator locus, the normalized pulled-back numerator is the continued
compact factor of the pair. -/
theorem continuedPairNumerator_continued
    (hKL : ∀ k : K', ((ι (k : rationalPoints 𝐋)) : rationalPoints G) ∈ K)
    (p : Pair) (x : X) (hx : par x ∈ p.regularRegion) :
    ((continuedPairDenominator hG hi hν I I' hζ n hn α hα K hK hPK B p).val x)⁻¹ •
        continuedPairNumerator hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' p x =
      cFactorContinuedOnCompact hG hi hν I I' hζ n hn α hα K hK hPK B p x hx K' hK' hPK' :=
  smul_comp_eq_of_eq
    (cFactorCompactRestriction_eq hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' hKL 1 x)

/-- **A clearing pair for a continued factor on any open part of its convergence region.** For
a continued pair `p` regular at the auxiliary parameter of `x`, there are a global polynomial
numerator `N` and a regular denominator `d` on the parameters of `M` with `N = d • F` on the
given open subset `U` of the convergence region of the actual compact factor `F`, `d(x) ≠ 0`,
and `d(x)⁻¹ N(x)` the continued compact factor of `p` at `x`. The starting region of `p` may be
disjoint from `U`. -/
theorem exists_continuedPair_clearing {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc) (hiB : B.IsIrreducible)
    (hB : B.IsAdmissible)
    (hKL : ∀ k : K', ((ι (k : rationalPoints 𝐋)) : rationalPoints G) ∈ K)
    {U : Set X} (hU : IsOpen U) (hUD : U ⊆ Dα) (p : Pair) (x : X)
    (hx : par x ∈ p.regularRegion) :
    ∃ (d : unramifiedRegularFunctions ν₀) (N : X → CS →ₗ[ℂ] CL),
      IsPolynomialOperatorOn Set.univ (fun y => N y.val) ∧
      (∀ y (hy : y ∈ U), N y = d.val y • factorCompact ⟨y, hUD hy⟩) ∧
      d.val x ≠ 0 ∧
      (d.val x)⁻¹ • N x =
        cFactorContinuedOnCompact hG hi hν I I' hζ n hn α hα K hK hPK B p x hx K' hK' hPK' := by
  have hU'o : IsOpen (par ⁻¹' p.region) := p.isOpen_region.preimage (par).continuous
  have hU'n : (par ⁻¹' p.region).Nonempty := by
    obtain ⟨w, hw⟩ := p.nonempty_region
    refine ⟨(par).symm w, Set.mem_preimage.mpr ?_⟩
    rw [Homeomorph.apply_symm_apply]
    exact hw
  have hWD : U ∪ par ⁻¹' p.region ⊆ Dα :=
    Set.union_subset hUD (continuedPairRegion_subset hG hi hν I I' hζ n hn α hα K hK hPK B p)
  have hWo := hU.union hU'o
  have hWn : (U ∪ par ⁻¹' p.region).Nonempty := hU'n.mono Set.subset_union_right
  have hp := exists_cFactorOnCompactContinuationWithPoles hG hi hν I I' hζ n hn α hα
    K hK hPK hCST B hWo hWn hWD K' hK' hPK' sc hsc hiB hB hKL
  obtain ⟨p₁, _⟩ := hp
  have hM := lowerAmbient_isConnectedReductive hG hi hν I
  let d := continuedPairDenominator hG hi hν I I' hζ n hn α hα K hK hPK B p
  let N := continuedPairNumerator hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' p
  have hN := continuedPairNumerator_polynomial hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' p
  have hregion (w : X) (hw : w ∈ par ⁻¹' p.region) :=
    continuedPairNumerator_eq hG hi hν I I' hζ n hn α hα K hK hPK hCST B K' hK' hPK' hKL p w hw
  have hclear := RationalOperatorContinuationData.clears_of_isOpen M₀
    (continuous_rationalValuationImageProjection _) hM (D := U ∪ par ⁻¹' p.region) p₁
    d N hN hU'o hU'n Set.subset_union_right hregion
  refine ⟨d, N, hN, ?_,
    continuedPairDenominator_ne_zero hG hi hν I I' hζ n hn α hα K hK hPK B p x hx,
    continuedPairNumerator_continued hG hi hν I I' hζ n hn α hα K hK hPK B K' hK' hPK' hKL p x hx⟩
  intro y hy
  have he := hclear ⟨y, Set.mem_union_left _ hy⟩
  with_reducible_and_instances exact he

end Factor

section Signed

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M₁))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)

set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph eM ν₀
set_option hygiene false in
local notation "ψe" => unramifiedRegularFunctionsEquiv eM ν₀
set_option hygiene false in
local notation "K'" => lowerK hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hK'" => lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hPK'" => lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "D" => cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj
set_option hygiene false in
local notation "Ω" => (Φ ⁻¹' interior D : Set X)
set_option hygiene false in
local notation "Ωᵛ" => (Inv.inv ⁻¹' Ω : Set X)
set_option hygiene false in
local notation "α₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "α₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "F₊" => cFactorOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK hCST π.obj K' hK' hPK'
set_option hygiene false in
local notation "F₋" => cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK hCST π.obj.contragredient K' hK' hPK'
set_option hygiene false in
local notation "source" => (cCompactSourceChart hG hi hν I K hK hPK π.obj).symm.toLinearMap
set_option hygiene false in
local notation "target" => cCompactTargetMap hG hi hν I I' hζ (ζ' := ζ') n hn K hK π.obj K' hK' hPK'
set_option hygiene false in
local notation "CF" => lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
set_option hygiene false in
local notation "CE" => CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "CS₊" => CompactInductionPicture dM K π.obj
set_option hygiene false in
local notation "CS₋" => CompactInductionPicture dM K π.obj.contragredient
set_option hygiene false in
local notation "CT₊" => CompactInductionPicture (decomposition χs) K' (SmoothRep.pullback (eₛ).symm π.obj)
set_option hygiene false in
local notation "CT₋" => CompactInductionPicture (decomposition χs) K'
  (SmoothRep.pullback (eₛ).symm π.obj.contragredient)
set_option hygiene false in
local notation "x(" z ")" => (Φ).symm (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "hsub₊" => cValueCoefficient_subset_pos hG hi hν I I' hζ hζ' n hn K hK π
set_option hygiene false in
local notation "hsub₋" => cValueCoefficient_subset_neg hG hi hν I I' hζ hζ' n hn K hK π

private theorem signedClearingDivide
    {V W V' W' S T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (a b : ℂ) (A : V →ₗ[ℂ] V') (B : W →ₗ[ℂ] W')
    (e : S →ₗ[ℂ] V ⊗[ℂ] W) (f : V' ⊗[ℂ] W' →ₗ[ℂ] T) :
    (a * b)⁻¹ • (f ∘ₗ TensorProduct.map A B ∘ₗ e) =
      f ∘ₗ TensorProduct.map (a⁻¹ • A) (b⁻¹ • B) ∘ₗ e := by
  simp only [TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, mul_inv, mul_comm]

private theorem signedClearingMultiply
    {V W V' W' S T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (a b : ℂ) (A : V →ₗ[ℂ] V') (B : W →ₗ[ℂ] W')
    (e : S →ₗ[ℂ] V ⊗[ℂ] W) (f : V' ⊗[ℂ] W' →ₗ[ℂ] T) :
    f ∘ₗ TensorProduct.map (a • A) (b • B) ∘ₗ e = (a * b) • (f ∘ₗ TensorProduct.map A B ∘ₗ e) := by
  simp only [TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, mul_comm]

/-- The compact subgroup of the lower ambient group lies in the ambient compact subgroup, when
the lower compact subgroup is the Levi part of the ambient one. -/
theorem lowerK_mem_ambient
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    (α : cocharacterLattice T)
    (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))
    (k : K') :
    ((RepresentedDynamicTransport.pointEquiv F (Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i))
      (Standard.leviHom i ν (rootSet i ν I')) (outer_isRepresentedBy (i := i) (ν := ν) I' α hα)
      (Standard.isClosedSubgroup_leviHom i ν (rootSet i ν I')) k.val) : rationalPoints G) ∈ K := by
  have hk : k.val ∈ PM.K.toSubgroup := k.property
  rw [hKL] at hk
  exact hk

/-- The product `d₊(x) d₋(x⁻¹)` of two regular functions on the parameters of `M`, transported
to the unramified characters of `M_I(F)`. -/
def clearingDenominator (dpos dneg : unramifiedRegularFunctions ν₀) :
    unramifiedRegularFunctions νM :=
  ψe (dpos * unramifiedRegularInversion ν₀ dneg)

omit [LocallyOfFiniteType G.X.hom] in
/-- The value of the clearing denominator at a character `w` of `M_I(F)`. -/
theorem clearingDenominator_val (dpos dneg : unramifiedRegularFunctions ν₀)
    (w : unramifiedCharacters νM) :
    (clearingDenominator I dpos dneg).val w =
      dpos.val ((Φ).symm w) * dneg.val ((Φ).symm w)⁻¹ :=
  rfl

/-- The operator `target ∘ (N₊(x) ⊗ N₋(x⁻¹)) ∘ source` at the transported parameter `x` of a
character of `M_I(F)`. -/
def clearingNumerator (Npos : X → CS₊ →ₗ[ℂ] CT₊) (Nneg : X → CS₋ →ₗ[ℂ] CT₋)
    (w : unramifiedCharacters νM) :
    ProductInducedCompactPicture dM K π.obj →ₗ[ℂ]
      ProductInducedCompactPicture (decomposition χs) K' (SmoothRep.pullback (eₛ).symm π.obj) :=
  target ∘ₗ TensorProduct.map (Npos ((Φ).symm w)) (Nneg ((Φ).symm w)⁻¹) ∘ₗ source

/-- Unfolding of the clearing numerator. -/
theorem clearingNumerator_apply (Npos : X → CS₊ →ₗ[ℂ] CT₊) (Nneg : X → CS₋ →ₗ[ℂ] CT₋)
    (w : unramifiedCharacters νM) :
    clearingNumerator hG hi hν I I' hζ (ζ' := ζ') n hn K hK hRefl hCST hPK π PM Npos Nneg w =
      target ∘ₗ TensorProduct.map (Npos ((Φ).symm w)) (Nneg ((Φ).symm w)⁻¹) ∘ₗ source :=
  rfl

/-- The clearing numerator is polynomial when both numerators are. -/
theorem clearingNumerator_polynomial {Npos : X → CS₊ →ₗ[ℂ] CT₊} {Nneg : X → CS₋ →ₗ[ℂ] CT₋}
    (hNpos : IsPolynomialOperatorOn Set.univ (fun y => Npos y.val))
    (hNneg : IsPolynomialOperatorOn Set.univ (fun y => Nneg y.val)) :
    IsPolynomialOperatorOn Set.univ (fun w : (Set.univ : Set (unramifiedCharacters νM)) =>
      clearingNumerator hG hi hν I I' hζ (ζ' := ζ') n hn K hK hRefl hCST hPK π PM Npos Nneg w.val) := by
  have hpoly := ((hNpos.tensor hNneg.inv_univ).precomp source).postcomp target
  have he := IsPolynomialOperatorOn.transport_univ eM ν₀
    (A := fun y => target ∘ₗ TensorProduct.map (Npos y) (Nneg y⁻¹) ∘ₗ source) hpoly
  unfold clearingNumerator
  delta leviRationalNormCharacters leviRationalNormContinuousCharacter rationalNormContinuousCharacter
  with_reducible_and_instances exact he

/-- Inversion maps the transported interior `Ω` to its inverse `Ωᵛ`. -/
theorem inv_mem_jointInterior_inv {y : X} (hy : y ∈ Ω) : y⁻¹ ∈ Ωᵛ := by
  show y⁻¹⁻¹ ∈ Ω
  rw [inv_inv]
  exact hy

/-- On the transported interior, the tensor of two clearing pairs is the product of the
denominators times the tensor of the signed compact factors. -/
theorem clearing_tensor_eq {dpos dneg : unramifiedRegularFunctions ν₀}
    {Npos : X → CS₊ →ₗ[ℂ] CT₊} {Nneg : X → CS₋ →ₗ[ℂ] CT₋}
    (hcpos : ∀ y (hy : y ∈ Ω), Npos y = dpos.val y • F₊ ⟨y, hsub₊ hy⟩)
    (hcneg : ∀ y (hy : y ∈ Ωᵛ), Nneg y = dneg.val y • F₋ ⟨y, hsub₋ hy⟩)
    (y : X) (hy : y ∈ Ω) :
    target ∘ₗ TensorProduct.map (Npos y) (Nneg y⁻¹) ∘ₗ source =
      (dpos.val y * dneg.val y⁻¹) • (target ∘ₗ TensorProduct.map (F₊ ⟨y, hsub₊ hy⟩)
        (F₋ ⟨y⁻¹, hsub₋ (inv_mem_jointInterior_inv hG hi hν I I' hζ hζ' n hn K hK π hy)⟩) ∘ₗ
        source) :=
  (congrArg₂ (fun A B => target ∘ₗ TensorProduct.map A B ∘ₗ source) (hcpos y hy)
    (hcneg y⁻¹ (inv_mem_jointInterior_inv hG hi hν I I' hζ hζ' n hn K hK π hy))).trans
    (signedClearingMultiply _ _ _ _ source target)

/-- On the transported interior, the tensor of the signed compact factors is the compact
c-family. -/
theorem signed_tensor_eq_family (y : X) (hy : y ∈ Ω) (hD : Φ y ∈ D) :
    target ∘ₗ TensorProduct.map (F₊ ⟨y, hsub₊ hy⟩)
        (F₋ ⟨y⁻¹, hsub₋ (inv_mem_jointInterior_inv hG hi hν I I' hζ hζ' n hn K hK π hy)⟩) ∘ₗ
        source = CF ⟨Φ y, hD⟩ := by
  have h := cCompactFamily_eq_tensor hG hi hν I I' hζ hζ' n hn K hK hCST hPK π.obj K' hK' hPK' y hD
  unfold lowerCompactCFamily
  with_reducible_and_instances exact h.symm

/-- The clearing numerator clears the clearing denominator of the compact c-family on the
interior of the joint domain. -/
theorem clearingNumerator_clears {dpos dneg : unramifiedRegularFunctions ν₀}
    {Npos : X → CS₊ →ₗ[ℂ] CT₊} {Nneg : X → CS₋ →ₗ[ℂ] CT₋}
    (hcpos : ∀ y (hy : y ∈ Ω), Npos y = dpos.val y • F₊ ⟨y, hsub₊ hy⟩)
    (hcneg : ∀ y (hy : y ∈ Ωᵛ), Nneg y = dneg.val y • F₋ ⟨y, hsub₋ hy⟩)
    (w : unramifiedCharacters νM) (hw : w ∈ interior D) :
    clearingNumerator hG hi hν I I' hζ (ζ' := ζ') n hn K hK hRefl hCST hPK π PM Npos Nneg w =
      (clearingDenominator I dpos dneg).val w • CF ⟨w, interior_subset hw⟩ := by
  have hy : (Φ).symm w ∈ Ω := Set.mem_preimage.mpr (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hw)
  have hD : Φ ((Φ).symm w) ∈ D := interior_subset (Set.mem_preimage.mp hy)
  have hw' : CF ⟨Φ ((Φ).symm w), hD⟩ = CF ⟨w, interior_subset hw⟩ :=
    congrArg CF (Subtype.ext (ContinuousMulEquiv.apply_symm_apply _ _))
  refine (clearing_tensor_eq hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM hcpos hcneg
    ((Φ).symm w) hy).trans ?_
  exact congrArg (fun t => (dpos.val ((Φ).symm w) * dneg.val ((Φ).symm w)⁻¹) • t)
    ((signed_tensor_eq_family hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
      ((Φ).symm w) hy hD).trans hw')

omit [LocallyOfFiniteType G.X.hom] in
/-- The clearing denominator does not vanish at `z` when `d₊` does not vanish at `x` and `d₋`
does not vanish at `x⁻¹`. -/
theorem clearingDenominator_regular {z : unitaryUnramifiedCharacters νM}
    {dpos dneg : unramifiedRegularFunctions ν₀}
    (hdpos : dpos.val x(z) ≠ 0) (hdneg : dneg.val (x(z))⁻¹ ≠ 0) :
    (clearingDenominator I dpos dneg).val ⟨z.val, z.property.1⟩ ≠ 0 :=
  mul_ne_zero hdpos hdneg

/-- The regular extension built from two clearing pairs. -/
def clearingExtension {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (dpos dneg : unramifiedRegularFunctions ν₀) (Npos : X → CS₊ →ₗ[ℂ] CT₊)
    (Nneg : X → CS₋ →ₗ[ℂ] CT₋)
    (hNpos : IsPolynomialOperatorOn Set.univ (fun y => Npos y.val))
    (hNneg : IsPolynomialOperatorOn Set.univ (fun y => Nneg y.val))
    (hcpos : ∀ y (hy : y ∈ Ω), Npos y = dpos.val y • F₊ ⟨y, hsub₊ hy⟩)
    (hcneg : ∀ y (hy : y ∈ Ωᵛ), Nneg y = dneg.val y • F₋ ⟨y, hsub₋ hy⟩)
    (hdpos : dpos.val x(z) ≠ 0) (hdneg : dneg.val (x(z))⁻¹ ≠ 0) : CE z where
  interior_nonempty := C.interior_nonempty
  denominator := clearingDenominator I dpos dneg
  numerator := clearingNumerator hG hi hν I I' hζ (ζ' := ζ') n hn K hK hRefl hCST hPK π PM Npos Nneg
  polynomial := clearingNumerator_polynomial hG hi hν I I' hζ (ζ' := ζ') n hn K hK hRefl hCST hPK π PM
    hNpos hNneg
  clears := clearingNumerator_clears hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
    hcpos hcneg
  regular := clearingDenominator_regular I hdpos hdneg

/-- **The value of a regular extension through two clearing pairs.** Let `N₊ = d₊ • F₊` on the
transported interior `Ω` of the joint domain and `N₋ = d₋ • F₋` on its inverse, with global
polynomial numerators `N₊`, `N₋` and regular denominators `d₊`, `d₋`. If `d₊` does not vanish at
the transported parameter `x` of `z` and `d₋` does not vanish at `x⁻¹`, the value of any regular
extension at `z` is `target ∘ (d₊(x)⁻¹ N₊(x) ⊗ d₋(x⁻¹)⁻¹ N₋(x⁻¹)) ∘ source`. The denominators
may vanish elsewhere on `Ω`. -/
theorem cExtensionAt_value_eq_of_clearing {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (dpos dneg : unramifiedRegularFunctions ν₀) (Npos : X → CS₊ →ₗ[ℂ] CT₊)
    (Nneg : X → CS₋ →ₗ[ℂ] CT₋)
    (hNpos : IsPolynomialOperatorOn Set.univ (fun y => Npos y.val))
    (hNneg : IsPolynomialOperatorOn Set.univ (fun y => Nneg y.val))
    (hcpos : ∀ y (hy : y ∈ Ω), Npos y = dpos.val y • F₊ ⟨y, hsub₊ hy⟩)
    (hcneg : ∀ y (hy : y ∈ Ωᵛ), Nneg y = dneg.val y • F₋ ⟨y, hsub₋ hy⟩)
    (hdpos : dpos.val x(z) ≠ 0) (hdneg : dneg.val (x(z))⁻¹ ≠ 0) :
    C.value = target ∘ₗ TensorProduct.map ((dpos.val x(z))⁻¹ • Npos x(z))
      ((dneg.val (x(z))⁻¹)⁻¹ • Nneg (x(z))⁻¹) ∘ₗ source := by
  let C' := clearingExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM C dpos dneg
    Npos Nneg hNpos hNneg hcpos hcneg hdpos hdneg
  have hv : C'.value = ((clearingDenominator I dpos dneg).val ⟨z.val, z.property.1⟩)⁻¹ •
      clearingNumerator hG hi hν I I' hζ (ζ' := ζ') n hn K hK hRefl hCST hPK π PM Npos Nneg
        ⟨z.val, z.property.1⟩ :=
    rfl
  refine ((C.value_eq C').trans hv).trans ?_
  exact signedClearingDivide _ _ _ _ source target

set_option hygiene false in
local notation "ψ(" a ")" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i a (conjugatedCocharacter i ζ n)) ≫ i
set_option hygiene false in
local notation "f₀" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK θs)
set_option hygiene false in
local notation "f₁(" a ")" =>
  factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hPK ψ(a))
set_option hygiene false in
local notation "Pair₊" => ContinuedPair ψ(ζ') hG K hK θs
  (centralizer_auxiliary hG hi hν I I' hζ n hn ζ' α₊).symm f₀ ψ(ζ') rfl f₁(ζ')
  (conjugateRep hG hi hν I I' hζ n hn ζ' α₊ π.obj)
set_option hygiene false in
local notation "Pair₋" => ContinuedPair ψ(-ζ') hG K hK θs
  (centralizer_auxiliary hG hi hν I I' hζ n hn (-ζ') α₋).symm f₀ ψ(-ζ') rfl f₁(-ζ')
  (conjugateRep hG hi hν I I' hζ n hn (-ζ') α₋ π.obj.contragredient)
set_option hygiene false in
local notation "par₊" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn ζ' α₊).symm
set_option hygiene false in
local notation "par₋" =>
  rationalUnramifiedParameterHomeomorph (factorParameterIso hG hi hν I I' hζ n hn (-ζ') α₋).symm

/-- A clearing pair on the transported interior for the positive factor, from a continued pair
regular at the auxiliary parameter. -/
theorem exists_clearing_pos {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    (ppos : Pair₊) (x : X) (hx : par₊ x ∈ ppos.regularRegion) :
    ∃ (d : unramifiedRegularFunctions ν₀) (N : X → CS₊ →ₗ[ℂ] CT₊),
      IsPolynomialOperatorOn Set.univ (fun y => N y.val) ∧
      (∀ y (hy : y ∈ Ω), N y = d.val y • F₊ ⟨y, hsub₊ hy⟩) ∧
      d.val x ≠ 0 ∧
      (d.val x)⁻¹ • N x =
        cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x hx
          K' hK' hPK' :=
  exists_continuedPair_clearing hG hi hν I I' hζ n hn ζ' α₊ K hK hPK hCST π.obj K' hK' hPK' sc hsc
    π.property.1 π.property.2
    (lowerK_mem_ambient hG hi hν I I' hζ n hn K hRefl hCST π PM hKL ζ' α₊)
    (isOpen_interior.preimage (Φ).continuous) (hsub₊) ppos x hx

/-- A clearing pair on the inverse transported interior for the negative factor, from a
continued pair regular at the auxiliary parameter. -/
theorem exists_clearing_neg {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    (pneg : Pair₋) (x : X) (hx : par₋ x ∈ pneg.regularRegion) :
    ∃ (d : unramifiedRegularFunctions ν₀) (N : X → CS₋ →ₗ[ℂ] CT₋),
      IsPolynomialOperatorOn Set.univ (fun y => N y.val) ∧
      (∀ y (hy : y ∈ Ωᵛ), N y = d.val y • F₋ ⟨y, hsub₋ hy⟩) ∧
      d.val x ≠ 0 ∧
      (d.val x)⁻¹ • N x =
        cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient
          pneg x hx K' hK' hPK' := by
  have hcof := compactOpenCofinal_of_isClosed (isClosed_standardLeviPoints i ν (rootSet i ν I))
  have hadm : π.obj.contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof π.obj).mpr π.property.2
  have hirr : π.obj.contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof π.obj π.property.2).mpr π.property.1
  exact exists_continuedPair_clearing hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK hCST
    π.obj.contragredient K' hK' hPK' sc hsc hirr hadm
    (lowerK_mem_ambient hG hi hν I I' hζ n hn K hRefl hCST π PM hKL (-ζ') α₋)
    ((isOpen_interior.preimage (Φ).continuous).preimage continuous_inv) (hsub₋) pneg x hx


/-- **The value of a regular extension through two regular continued pairs.** Let `x` be the
transported parameter of the unitary twist `z`. If a continued pair `p₊` of the positive factor
is regular at the auxiliary parameter of `x` and a continued pair `p₋` of the negative factor is
regular at the auxiliary parameter of `x⁻¹`, then the value of any regular extension at `z` is the
tensor of the two continued compact factors between the source chart and the target map. -/
theorem cExtensionAt_value_eq_continuedPairs {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion) :
    C.value = target ∘ₗ TensorProduct.map
      (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
        K' hK' hPK')
      (cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient
        pneg (x(z))⁻¹ hpneg K' hK' hPK') ∘ₗ source := by
  have hp := exists_clearing_pos hG hi hν I I' hζ hζ' n hn
    K hK hRefl hCST hPK π PM sc hsc hKL ppos x(z) hppos
  have hq := exists_clearing_neg hG hi hν I I' hζ hζ' n hn
    K hK hRefl hCST hPK π PM sc hsc hKL pneg (x(z))⁻¹ hpneg
  obtain ⟨dpos, Npos, hNpos, hcpos, hdpos, hvpos⟩ := hp
  obtain ⟨dneg, Nneg, hNneg, hcneg, hdneg, hvneg⟩ := hq
  exact (cExtensionAt_value_eq_of_clearing hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM C
    dpos dneg Npos Nneg hNpos hNneg hcpos hcneg hdpos hdneg).trans
    (congrArg₂ (fun A B => target ∘ₗ TensorProduct.map A B ∘ₗ source) hvpos hvneg)

/-- **Statement form.** For every split component of the Levi scheme, if the lower compact
subgroup is the Levi part of the ambient one, then at every unitary character `z`, the value of
every regular extension at `z` is the tensor of the continued compact factors of any continued
pairs `p₊`, `p₋` regular at the auxiliary parameters of `x` and of `x⁻¹`. -/
def CExtensionAtContinuedPairsStatement : Prop :=
  ∀ {Tc : CommGroupScheme (Spec (CommRingCat.of F))} (sc : Tc.toGrp ⟶ M₀),
    IsSplitComponent sc →
    PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I') →
    ∀ {z : unitaryUnramifiedCharacters νM} (C : CE z)
      (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
      (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion),
      C.value = target ∘ₗ TensorProduct.map
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
          K' hK' hPK')
        (cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient
          pneg (x(z))⁻¹ hpneg K' hK' hPK') ∘ₗ source

/-- Proof of `CExtensionAtContinuedPairsStatement`. -/
theorem cExtensionAtContinuedPairs :
    CExtensionAtContinuedPairsStatement hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM :=
  fun {_} sc hsc hKL {_} C ppos hppos pneg hpneg =>
    cExtensionAt_value_eq_continuedPairs hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM sc hsc
      hKL C ppos hppos pneg hpneg

attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

set_option hygiene false in
local notation "Aₛ" => SmoothRep.pullback (eₛ).symm π.obj
set_option hygiene false in
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "pM" => isClosed_standardParabolicPoints_rootSet hG hi hν I
set_option hygiene false in
local notation "fM" => factorization_subtype (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK)
set_option hygiene false in
local notation "rM" => continuous_projection_standard hG hi hν (rootSet_subset i ν I) _
set_option hygiene false in
local notation "cM" => continuous_leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "pL" => parabolic_isClosed χs
set_option hygiene false in
local notation "rL" => projection_continuous χs
set_option hygiene false in
local notation "cL" => DynamicInducedOrbit.leviNormCharacters_continuous χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
set_option hygiene false in
local notation "λγ" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i) K hK : ℂ)⁻¹)
set_option hygiene false in
local notation "dbase" => SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm π.obj).symm
set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv dL K' dbase
set_option hygiene false in
local notation "κT(" w ")" => unramifiedNormalizedInductionCompactEquiv dL K' uL pL hK' hPK' νL cL rL w (Aₛ)
set_option hygiene false in
local notation "κTᵛ(" w ")" => normalizedDualCompactEquiv νL dL K' uL pL hK' hPK' cL rL (Aₛ) w
set_option hygiene false in
local notation "Bₛ(" w ")" => (Aₛ).twist (w).val.toMonoidHom (unramifiedCharacter_isOpen_ker νL w)
set_option hygiene false in
local notation "lowerCoeff" => lowerCompactCoefficient hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "z₁(" z ")" => (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ => (normalizedInductionFunctor dM uM).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "compactTensor" χ => rationalCompactCoefficientTensorEquiv hG hi hν I hK hPK π χ
set_option hygiene false in
local notation "zι(" z ")" => unitaryUnramifiedInclusion νM z
set_option hygiene false in
local notation "κS(" w ")" => unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM cM rM w π.obj
set_option hygiene false in
local notation "κSᵛ(" w ")" => normalizedDualCompactEquiv νM dM K uM pM hK fM cM rM π.obj w
set_option hygiene false in
local notation "hGM" => fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG
  standardCocharacter g
set_option hygiene false in
local notation "hδM" => modularCharacter_standardParabolicPoints hG hi hν I rfl (rootSet_subset i ν I)
set_option hygiene false in
local notation "Eᵢ(" z ")" => CompactInduction.integralDualEquiv dM uM pM rM K hK
  (compactFactorization_mem K fM) hGM hδM (twistRep z).val.obj (twistRep z).val.property.2

/-- **The lower coefficient of a c-value through two regular continued pairs.** Under the
hypotheses of `cExtensionAt_value_eq_continuedPairs`, let `P` and `Q` be the continued compact
factors of `p₊` at `x` and of `p₋` at `x⁻¹`. Then the lower coefficient at `m` of the value of
any regular extension at `z` on the compact picture of `v ⊗ ℓ` is the inverse source gamma times
the compact integral over `K'` of the pairing of the extended lower dual section of `δ (Q b)` at
`k` with the extended lower section of `P a` at `k m`, where `a` is the compact picture of `v`
and `b` the compact picture of the integral dual of `ℓ`. The two factors enter through
equations `hP` and `hQ`, so that the formula is stated for the operators held abstract. -/
theorem cValueTensorCoefficient_of_continuedPairs {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc : Tc.toGrp ⟶ M₀) (hsc : IsSplitComponent sc)
    (hKL : PM.K.toSubgroup = leviSchemeCompact K.toSubgroup i ν (rootSet i ν I'))
    {z : unitaryUnramifiedCharacters νM} (C : CE z)
    (ppos : Pair₊) (hppos : par₊ x(z) ∈ ppos.regularRegion)
    (pneg : Pair₋) (hpneg : par₋ (x(z))⁻¹ ∈ pneg.regularRegion)
    (P : CS₊ →ₗ[ℂ] CT₊) (Q : CS₋ →ₗ[ℂ] CT₋)
    (hP : cFactorContinuedOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK π.obj ppos x(z) hppos
      K' hK' hPK' = P)
    (hQ : cFactorContinuedOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK π.obj.contragredient
      pneg (x(z))⁻¹ hpneg K' hK' hPK' = Q)
    (v : induced z) (ℓ : SmoothDual (induced z).representation) (m : RationalPoint F 𝐋.X) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m =
      λγ * ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient)
          ((κTᵛ(σ z₁(z))).symm (δ (Q (κSᵛ(zι(z)) (Eᵢ(z) ℓ))))) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z))))
          ((κT(σ z₁(z))).symm (P (κS(zι(z)) v)))
          ((k : RationalPoint F 𝐋.X) * m))
        ∂CompactInduction.measure K' hK' := by
  have hActual := cExtensionAt_value_eq_continuedPairs hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
    sc hsc hKL C ppos hppos pneg hpneg
  have hC := hActual.trans (congrArg₂ (fun A B => target ∘ₗ TensorProduct.map A B ∘ₗ source) hP hQ)
  have he := cValueTensorCoefficient hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM z C P Q hC
    v ℓ m
  with_reducible_and_instances exact he

end Signed

end Langlands.HarishChandraSchwartz.WeakExpansion
