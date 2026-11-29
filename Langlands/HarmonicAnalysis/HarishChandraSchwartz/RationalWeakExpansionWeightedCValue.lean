import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularPointInputs
import Langlands.Representation.Plancherel.UnramifiedOperatorTransport
import Langlands.Representation.Plancherel.RationalUnramifiedScalarContinuation
import Langlands.Representation.Plancherel.DynamicOppositeConjugationScalar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeightedCDomain
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionWeightedCovariance
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviLowerPacket

/-! # The weighted and the unweighted values of the c-family

Waldspurger, Corollary V.2.3 (printed p.294), defines the weighted family
`c̃_{P'|P}(s, ω) = µ^G(ω) µ^{M'}(sω)⁻¹ c_{P'|P}(s, ω)` as rational functions of `ω`. This module
proves `WeightedCValueRelationStatement` (`weightedCValueRelation`): at a unitary unramified `χ`,
for an extension `E` of the weighted family and an extension `C` of the unweighted one regular at
`χ`, `µ^{M'}(sω) · E.unitaryValue χ = µ^G(ω) · C.value` at `ω = π ⊗ χ`.

The proof, for one Weyl index (`weightedValue_relation`):

* each density has, on `X(M_I)`, a presentation `m/d` with `d(χ) ≠ 0` whose quotient is the
  density on `cWeightedDomain` wherever `d ≠ 0` (`exists_standardDensity_presentation`,
  `exists_lowerDensity_presentation`; the lower one from a reduced fraction,
  `exists_reducedFraction_regularAt`, transported along `regularFunctionTransport`);
* the cleared combination of the numerators of `E` and `C` vanishes on the interior of
  `cWeightedDomain` (`weightedValue_cleared_interior`) and is polynomial, so it vanishes
  everywhere by the identity theorem `leviPolynomial_eq_zero_of_isOpen`
  (`weightedValue_cleared`);
* at `χ` all denominators are nonzero and the relation follows by division
  (`weightedValue_relation_of_presentations`).

The statement form then rewrites the two orbit weights by `lowerOrbitMap_orbitMap`,
`LowerPacket.lowerPlancherelWeight_orbitMap` and `standardLeviPlancherelWeight_orbitMap`. -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily

/-! ### Transport of regular functions to the literal Levi subgroup -/

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H S : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [IsAffine S.X.left]

local instance valueRelationTopologyH : TopologicalSpace (rationalPoints H) :=
  rationalPointTopology F H.X
local instance valueRelationTopologyS : TopologicalSpace (rationalPoints S) :=
  rationalPointTopology F S.X

variable {M : Type u} [Group M] [TopologicalSpace M]
  (e : H ≅ S) (eM : rationalPoints S ≃ₜ* M)

set_option hygiene false in
local notation "νS" => fun ψ => (rationalNormCharacters S ψ).toMul
set_option hygiene false in
local notation "νH" => fun ψ => (rationalNormCharacters H ψ).toMul
set_option hygiene false in
local notation "νM" => fun ψ => (νS ψ).comp eM.symm.toMulEquiv.toMonoidHom

/-- Regular functions on the unramified characters of `H(F)`, pulled back first along a scheme
isomorphism `e : H ≅ S` and then along a homeomorphism `S(F) ≅ M`. -/
def regularFunctionTransport :
    unramifiedRegularFunctions νH ≃ₐ[ℂ] unramifiedRegularFunctions νM :=
  (rationalUnramifiedRegularFunctionsEquiv e).trans (unramifiedRegularFunctionsEquiv eM νS)

/-- The value of a transported regular function at `z` is the value of the original function at
the restriction of `z`. -/
theorem regularFunctionTransport_val (a : unramifiedRegularFunctions νH)
    (z : unramifiedCharacters νM) :
    (regularFunctionTransport e eM a).val z = a.val (rationalUnramifiedCharacterRestrict e.hom
      ((unramifiedCharactersHomeomorph eM νS).symm z)) := rfl

end Transport

/-! ### Presentations of a package density at a unitary character -/

section Package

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


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H} {ξ : cocharacterLattice S}
  {hRefl : RelativeRootReflectionExistenceStatement.{u}}
  {hCST : CentralSplitTorusCharacterStatement.{u}} {hH : IsConnectedReductive H}
  {A : SmoothRep.{0, u, uV} ℂ (levi (CommGroupScheme.groupHom ξ ≫ j))}

/-- **The package weight through a presentation of the density.** At every unitary character
`z`, the package density `µ` has a presentation `µ = m/d` with `d(z) ≠ 0`, and the package weight
at `z` is `m(z)/d(z)`. -/
theorem exists_packageWeight_presentation
    (P : DynamicInducedOrbit.DensityPackage j ξ hRefl hCST hH A)
    (z : unitaryUnramifiedCharacters
      (fun ψ => (rationalNormCharacters (parameterScheme (CommGroupScheme.groupHom ξ ≫ j)) ψ).toMul)) :
    ∃ m d : unramifiedRegularFunctions
        (fun ψ => (rationalNormCharacters (parameterScheme (CommGroupScheme.groupHom ξ ≫ j)) ψ).toMul),
      d.val (unitaryToUnramified _ z) ≠ 0 ∧
      packageDensity P = algebraMap _ _ m / algebraMap _ _ d ∧
      P.weight z = m.val (unitaryToUnramified _ z) / d.val (unitaryToUnramified _ z) := by
  obtain ⟨m, d, hd, hf⟩ := plancherelDensity_unitaryRegular j ξ hRefl
    hCST hH P.K P.hK P.hPK P.hOppK A P.p P.q P.hneForward P.hDForwardΩ P.hneReverse P.hDReverseΩ
    P.hne P.hirr P.hreg z
  exact ⟨m, d, hd, hf, rationalUnitaryValue_eq _ _ _ z hd hf⟩

/-- The package density is regular at every unitary character. -/
theorem packageDensity_regularAt_unitary
    (P : DynamicInducedOrbit.DensityPackage j ξ hRefl hCST hH A)
    (z : unitaryUnramifiedCharacters
      (fun ψ => (rationalNormCharacters (parameterScheme (CommGroupScheme.groupHom ξ ≫ j)) ψ).toMul)) :
    RationalFunctionRegularAt _ _ _ (packageDensity P) (unitaryToUnramified _ z) :=
  plancherelDensity_unitaryRegular j ξ hRefl hCST hH P.K P.hK P.hPK P.hOppK A P.p P.q
    P.hneForward P.hDForwardΩ P.hneReverse P.hDReverseΩ P.hne P.hirr P.hreg z

/-- The package weight at a unitary character is the value of the package density there. -/
theorem packageWeight_eq_rationalValueAt
    (P : DynamicInducedOrbit.DensityPackage j ξ hRefl hCST hH A)
    (z : unitaryUnramifiedCharacters
      (fun ψ => (rationalNormCharacters (parameterScheme (CommGroupScheme.groupHom ξ ≫ j)) ψ).toMul)) :
    P.weight z = rationalValueAt (packageDensity P) (packageDensity_regularAt_unitary P z) := rfl

end Package

/-! ### Reduced fractions -/

section ReducedFraction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (H : GroupScheme (Spec (CommRingCat.of F))) [TopologicalSpace (rationalPoints H)]
  (hp : Continuous (rationalValuationImageProjection H)) (hH : IsConnectedReductive H)

/-- A rational function on the unramified characters has a presentation `a/b` whose
denominator decides regularity at every point, the value at a regular point being `a(z)/b(z)`:
take the reduced fraction in the Laurent UFD of regular functions. Its numerator is nonzero
exactly when the rational function is nonzero. -/
theorem exists_reducedFraction_regularAt
    (f : rationalUnramifiedFunctionField H hp hH) :
    ∃ a b : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters H ψ).toMul),
      (a ≠ 0 ↔ f ≠ 0) ∧ (∀ z, RationalFunctionRegularAt H hp hH f z ↔ b.val z ≠ 0) ∧
      (∀ z (hz : RationalFunctionRegularAt H hp hH f z),
        rationalValueAt f hz = a.val z / b.val z) := by
  let R := unramifiedRegularFunctions (fun ψ => (rationalNormCharacters H ψ).toMul)
  let L := rationalUnramifiedFunctionField H hp hH
  let : IsDomain R := rationalUnramifiedRegularFunctions_isDomain H hp hH
  let : UniqueFactorizationMonoid R :=
    rationalUnramifiedRegularFunctions_uniqueFactorizationMonoid H hp hH
  let a := IsFractionRing.num R f
  let b : R := IsFractionRing.den R f
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den R f).property
  have hcop : IsRelPrime a b := IsFractionRing.num_den_reduced R f
  have hf : f = algebraMap R L a / algebraMap R L b := (IsFractionRing.mk'_num_den' R f).symm
  have hreg (z) (hz : RationalFunctionRegularAt H hp hH f z) : b.val z ≠ 0 := by
    obtain ⟨m, n, hn, he⟩ := hz
    have hn₀ : n ≠ 0 := fun h => hn (by rw [h]; rfl)
    let i := algebraMap R L
    have hi := rationalUnramifiedFunctionField_algebraMap_injective H hp hH
    have hmap {d : R} (hd : d ≠ 0) : i d ≠ 0 := fun h => hd (hi (h.trans (map_zero i).symm))
    have hcross : a * n = m * b :=
      hi (by simpa only [map_mul] using
        (div_eq_div_iff (hmap hb) (hmap hn₀)).mp (hf.symm.trans he))
    obtain ⟨t, ht⟩ := hcop.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact dvd_mul_left _ _)
    intro hz
    apply hn
    rw [ht]
    change b.val z * t.val z = 0
    rw [hz, zero_mul]
  exact ⟨a, b, not_congr (IsFractionRing.num_eq_zero (A := R) f),
    fun z => ⟨hreg z, fun hz => ⟨a, b, hz, hf⟩⟩,
    fun z hz => rationalValueAt_eq hz (hreg z hz) hf⟩

end ReducedFraction

/-! ### Scalar algebra -/

section Scalar

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The cleared relation between the weighted and the unweighted family at a point where the
two densities are `q/a` and `p/b` whenever `a ≠ 0`, resp. `b ≠ 0`. -/
theorem cleared_smul_sub_eq_zero {a b c e p q ρG ρM : ℂ} (x : V)
    (hG : a ≠ 0 → ρG = q / a) (hM : b ≠ 0 → ρM = p / b) (h0 : ρM ≠ 0) :
    (a * b * (c * a * p)) • (e • ((ρG * ρM⁻¹) • x)) - (a * b * (e * q * b)) • (c • x) = 0 := by
  rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
  by_cases hab : a * b = 0
  · rw [hab]
    simp
  · have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have hp : p ≠ 0 := by
      intro h
      apply h0
      rw [hM hb, h, zero_div]
    rw [hG ha, hM hb]
    convert zero_smul ℂ x using 2
    field_simp
    ring

/-- The cleared relation for vectors `N_E = e • ((ρG * ρM⁻¹) • x)` and `N_C = c • x`. -/
theorem cleared_sub_eq_zero_of_eq {a b c e p q ρG ρM : ℂ} {NE NC x : V}
    (hE : NE = e • ((ρG * ρM⁻¹) • x)) (hC : NC = c • x) (hG : a ≠ 0 → ρG = q / a)
    (hM : b ≠ 0 → ρM = p / b) (h0 : ρM ≠ 0) :
    (a * b * (c * a * p)) • NE - (a * b * (e * q * b)) • NC = 0 := by
  rw [hE, hC]
  exact cleared_smul_sub_eq_zero x hG hM h0

/-- Division of the cleared relation by its nonzero factors. -/
theorem smul_value_eq_of_cleared {a b c e p q : ℂ} {y z : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (he : e ≠ 0) (h : (a * b * (c * a * p)) • y = (a * b * (e * q * b)) • z) :
    (p / b) • (e⁻¹ • y) = (q / a) • (c⁻¹ • z) := by
  have h1 : p / b * e⁻¹ = (a * b * c * a * b * e)⁻¹ * (a * b * (c * a * p)) := by
    field_simp
  have h2 : q / a * c⁻¹ = (a * b * c * a * b * e)⁻¹ * (a * b * (e * q * b)) := by
    field_simp
  rw [smul_smul, smul_smul, h1, h2, mul_smul, h, smul_smul]

/-- A quotient presentation transported along equalities of numerator and denominator. -/
theorem eq_div_of_eq_div {a m d m' d' : ℂ} (h : a = m / d) (hm : m' = m) (hd : d' = d) :
    a = m' / d' := by
  rw [hm, hd]
  exact h

/-- An equality of scalar multiples transported along equalities of the scalars. -/
theorem smul_eq_smul_of_eq {W : Type*} [SMul ℂ W] {a b a' b' : ℂ} {x y : W}
    (h : a • x = b • y) (ha : a' = a)
    (hb : b' = b) : a' • x = b' • y := by
  rw [ha, hb]
  exact h

end Scalar

/-! ### The value relation for one Weyl index -/

section Relation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "X" => unramifiedCharacters νM
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "zG" => standardLeviUnramifiedRestrict hG hi hν I hζ
set_option hygiene false in
local notation "zM" => fun z => (parameterTransport χs).symm
  (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn z)

attribute [local instance] weightedDomainPointTopology in
include hG hi hν hζ hn in
/-- The parameter of the lower density at `z` is the restriction of `z` along the lower
parameter isomorphism. -/
theorem lowerDensityParameter_eq_restrict (z : X) :
    zM z = rationalUnramifiedCharacterRestrict (lowerParameterIso hG hi hν I I' hζ n hn).hom
      ((unramifiedCharactersHomeomorph eM
        (fun ψ => (rationalNormCharacters M₀ ψ).toMul)).symm z) := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro y
  let e := lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
    (rootSet_subset i ν I) ζ hζ n hn
  change z.val (e.symm (parameterHomeomorph χs y)) =
    z.val (eM (rationalPoints.map (lowerParameterIso hG hi hν I I' hζ n hn).hom y))
  exact congrArg (fun x : levi i ν I => z.val x)
    (Subtype.ext (leviRationalPointHomeomorph_lowerParameterIso hG hi hν I I' hζ n hn y).symm)

omit [LocallyOfFiniteType G.X.hom] in
/-- A regular function on the unramified characters of the parameter scheme of `ζ`, transported
to `X(M_I)`, takes at `z` its value at the restriction `zG z` of `z`. -/
theorem standardTransport_val (a : unramifiedRegularFunctions
      (fun ψ => (rationalNormCharacters (parameterScheme (CommGroupScheme.groupHom ζ ≫ i)) ψ).toMul))
    (z : X) :
    (regularFunctionTransport (standardLeviParameterIso hG hi hν I hζ) eM a).val z =
      a.val (zG z) := rfl

include hG hi hν hζ hn in
/-- A regular function on the unramified characters of the parameter scheme of `χ_s`,
transported to `X(M_I)`, takes at `z` its value at the parameter `zM z` of the lower density. -/
theorem lowerTransport_val (a : unramifiedRegularFunctions _) (z : X) :
    (regularFunctionTransport (lowerParameterIso hG hi hν I I' hζ n hn) eM a).val z =
      a.val (zM z) :=
  (congrArg a.val (lowerDensityParameter_eq_restrict hG hi hν I I' hζ n hn z)).symm

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)
  (hN : CommonCompactNormalization hG hi hν I I' hζ n hn K hRefl hCST π PG PM)

set_option maxHeartbeats 100000 in
/-- The weighted c-family applied to a vector is the Library's `cWeightedCompactFamily` applied to
it. -/
theorem weightedCompactFamily_apply_def (w : X)
    (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN ⟨w, hw⟩ v =
      cWeightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
        (lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM)
        (lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM) π PG PM hN ⟨w, hw⟩ v :=
  rfl

set_option maxHeartbeats 100000 in
/-- The unweighted c-family applied to a vector is the Library's `cCompactFamily` applied to
it. -/
theorem lowerCompactCFamily_apply_def (w : X)
    (hw : w ∈ cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM ⟨w, hw⟩ v =
      cCompactFamily hG hi hν I I' hζ hζ' n hn K hK hCST hPK
        (lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM)
        (lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM) π.obj ⟨w, hw⟩ v :=
  rfl

set_option maxHeartbeats 200000 in
/-- On its domain, the weighted c-family applied to a vector is the unweighted one multiplied by
`µ^G µ^{M'}(s·)⁻¹`. -/
theorem weightedCompactFamily_apply_eq_smul (w : X)
    (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN ⟨w, hw⟩ v =
      (rationalValueAt (packageDensity PG) hw.2.1 *
        (rationalValueAt (packageDensity PM) hw.2.2.fst)⁻¹) •
        lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM ⟨w, hw.1⟩ v :=
  (weightedCompactFamily_apply_def hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
    w hw v).trans
    ((cWeightedCompactFamily_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
      (lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM)
      (lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM) π PG PM hN w hw v).trans
      (congrArg (fun x => (rationalValueAt (packageDensity PG) hw.2.1 *
          (rationalValueAt (packageDensity PM) hw.2.2.fst)⁻¹) • x)
        (lowerCompactCFamily_apply_def hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
          w hw.1 v).symm))

set_option maxHeartbeats 200000 in
/-- The clearing identity of a weighted extension, applied to a vector. -/
theorem WeightedCExtension.numerator_apply
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj)
    (w : X) (hw : w ∈ interior (cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM)) :
    E.numerator w v = (E.denominator.val w •
      weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
        ⟨w, interior_subset hw⟩) v :=
  LinearMap.congr_fun (E.clears w hw) v

set_option maxHeartbeats 200000 in
/-- The clearing identity of an unweighted extension, applied to a vector. -/
theorem CExtensionAt.numerator_apply {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj)
    (w : X) (hw : w ∈ interior (cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj)) :
    C.numerator w v = (C.denominator.val w •
      lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
        ⟨w, interior_subset hw⟩) v :=
  LinearMap.congr_fun (C.clears w hw) v

set_option maxHeartbeats 200000 in
/-- A scalar multiple of the weighted c-family, applied to a vector. -/
theorem weightedCompactFamily_smul_apply (c : ℂ) (w : X)
    (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    (c • weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
        ⟨w, hw⟩) v =
      c • weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
        ⟨w, hw⟩ v :=
  LinearMap.smul_apply _ _ _

set_option maxHeartbeats 200000 in
/-- A scalar multiple of the unweighted c-family, applied to a vector. -/
theorem lowerCompactCFamily_smul_apply (c : ℂ) (w : X)
    (hw : w ∈ cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    (c • lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM ⟨w, hw⟩) v =
      c • lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM ⟨w, hw⟩ v :=
  LinearMap.smul_apply _ _ _

set_option maxHeartbeats 200000 in
/-- `weightedCompactFamily_apply_eq_smul` with the point of the unweighted domain given by an
arbitrary membership proof. -/
theorem weightedCompactFamily_apply_eq_smul' (w : X)
    (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM)
    (hw' : w ∈ cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN ⟨w, hw⟩ v =
      (rationalValueAt (packageDensity PG) hw.2.1 *
        (rationalValueAt (packageDensity PM) hw.2.2.fst)⁻¹) •
        lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM ⟨w, hw'⟩ v := by
  have hpt : (⟨w, hw.1⟩ : cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj) = ⟨w, hw'⟩ :=
    Subtype.ext rfl
  exact (weightedCompactFamily_apply_eq_smul hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG
    PM hN w hw v).trans
    (congrArg (fun y : cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj =>
      (rationalValueAt (packageDensity PG) hw.2.1 *
        (rationalValueAt (packageDensity PM) hw.2.2.fst)⁻¹) •
        lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM y v) hpt)

set_option maxHeartbeats 1000000 in
/-- At a point of the interior of the weighted domain, the cleared relation between an extension
`E` of the weighted c-family and an extension `C` of the unweighted one, for presentations
`MG/DG` and `MM/DM` of the two densities. -/
theorem weightedValue_cleared_interior
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (MG DG MM DM : unramifiedRegularFunctions νM)
    (hρG : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DG.val w ≠ 0 → rationalValueAt (packageDensity PG) hw.2.1 = MG.val w / DG.val w)
    (hρM : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DM.val w ≠ 0 → rationalValueAt (packageDensity PM) hw.2.2.fst = MM.val w / DM.val w)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj)
    (w : X) (hw : w ∈ interior (cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM)) :
    (DG.val w * DM.val w * (C.denominator.val w * DG.val w * MM.val w)) • E.numerator w v -
      (DG.val w * DM.val w * (E.denominator.val w * MG.val w * DM.val w)) •
        C.numerator w v = 0 := by
  have hwD : w ∈ interior (cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj) :=
    interior_mono (fun _ h => h.1) hw
  have hE1 := WeightedCExtension.numerator_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π
    PG PM hN E v w hw
  have hE2 := weightedCompactFamily_smul_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG
    PM hN (E.denominator.val w) w (interior_subset hw) v
  have hE3 := weightedCompactFamily_apply_eq_smul' hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN w (interior_subset hw) (interior_subset hwD) v
  have hC1 := CExtensionAt.numerator_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM C
    v w hwD
  have hC2 := lowerCompactCFamily_smul_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
    (C.denominator.val w) w (interior_subset hwD) v
  have hE := hE1.trans (hE2.trans (congrArg (fun y => E.denominator.val w • y) hE3))
  have hC := hC1.trans hC2
  exact cleared_sub_eq_zero_of_eq hE hC (hρG w (interior_subset hw)) (hρM w (interior_subset hw))
    (interior_subset hw).2.2.snd

set_option maxHeartbeats 1000000 in
/-- The cleared relation between an extension `E` of the weighted c-family and an extension `C`
of the unweighted one, for presentations `MG/DG` and `MM/DM` of the two densities, at every
unramified character: both sides are polynomial and agree on the interior of the weighted
domain. -/
theorem weightedValue_cleared
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (MG DG MM DM : unramifiedRegularFunctions νM)
    (hρG : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DG.val w ≠ 0 → rationalValueAt (packageDensity PG) hw.2.1 = MG.val w / DG.val w)
    (hρM : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DM.val w ≠ 0 → rationalValueAt (packageDensity PM) hw.2.2.fst = MM.val w / DM.val w)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj)
    (z : X) :
    (DG.val z * DM.val z * (C.denominator.val z * DG.val z * MM.val z)) • E.numerator z v -
      (DG.val z * DM.val z * (E.denominator.val z * MG.val z * DM.val z)) •
        C.numerator z v = 0 := by
  have hpoly := ((E.polynomial v).regular_smul (DG * DM * (C.denominator * DG * MM))).sub
    ((C.polynomial v).regular_smul (DG * DM * (E.denominator * MG * DM)))
  exact leviPolynomial_eq_zero_of_isOpen I (lowerAmbient_isConnectedReductive hG hi hν I)
    (fun w => (DG.val w * DM.val w * (C.denominator.val w * DG.val w * MM.val w)) •
        E.numerator w v -
      (DG.val w * DM.val w * (E.denominator.val w * MG.val w * DM.val w)) • C.numerator w v)
    hpoly isOpen_interior E.interior_nonempty
    (fun w hw => weightedValue_cleared_interior hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π
      PG PM hN E C MG DG MM DM hρG hρM v w hw) z

set_option maxHeartbeats 200000 in
/-- The unitary value of a weighted extension, applied to a vector. -/
theorem WeightedCExtension.unitaryValue_apply
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    (χ : unitaryUnramifiedCharacters νM)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    E.unitaryValue χ v =
      (E.denominator.val ⟨χ.val, χ.property.1⟩)⁻¹ • E.numerator ⟨χ.val, χ.property.1⟩ v :=
  LinearMap.smul_apply _ _ _

set_option maxHeartbeats 200000 in
/-- The value of an unweighted extension, applied to a vector. -/
theorem CExtensionAt.value_apply {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    C.value v =
      (C.denominator.val ⟨χ.val, χ.property.1⟩)⁻¹ • C.numerator ⟨χ.val, χ.property.1⟩ v :=
  LinearMap.smul_apply _ _ _

set_option maxHeartbeats 200000 in
/-- A scalar multiple of the unitary value of a weighted extension, applied to a vector. -/
theorem WeightedCExtension.smul_unitaryValue_apply (c : ℂ)
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    (χ : unitaryUnramifiedCharacters νM)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    (c • E.unitaryValue χ) v = c • E.unitaryValue χ v :=
  LinearMap.smul_apply _ _ _

set_option maxHeartbeats 200000 in
/-- A scalar multiple of the value of an unweighted extension, applied to a vector. -/
theorem CExtensionAt.smul_value_apply (c : ℂ) {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    (c • C.value) v = c • C.value v :=
  LinearMap.smul_apply _ _ _

set_option maxHeartbeats 1000000 in
/-- The value relation at `χ` applied to a vector, for presentations `MG/DG` and `MM/DM` of the
two densities whose denominators do not vanish at `χ`. -/
theorem weightedValue_relation_apply
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (MG DG MM DM : unramifiedRegularFunctions νM)
    (hρG : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DG.val w ≠ 0 → rationalValueAt (packageDensity PG) hw.2.1 = MG.val w / DG.val w)
    (hρM : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DM.val w ≠ 0 → rationalValueAt (packageDensity PM) hw.2.2.fst = MM.val w / DM.val w)
    (hdG : DG.val ⟨χ.val, χ.property.1⟩ ≠ 0) (hdM : DM.val ⟨χ.val, χ.property.1⟩ ≠ 0)
    (v : ProductInducedCompactPicture
        (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj) :
    (MM.val ⟨χ.val, χ.property.1⟩ / DM.val ⟨χ.val, χ.property.1⟩) • E.unitaryValue χ v =
      (MG.val ⟨χ.val, χ.property.1⟩ / DG.val ⟨χ.val, χ.property.1⟩) • C.value v := by
  have h1 := WeightedCExtension.unitaryValue_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN E χ v
  have h2 := CExtensionAt.value_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM C v
  have h3 := sub_eq_zero.mp (weightedValue_cleared hG hi hν I I' hζ hζ' n hn K hK hRefl hCST
    hPK π PG PM hN E C MG DG MM DM hρG hρM v ⟨χ.val, χ.property.1⟩)
  have h4 := smul_value_eq_of_cleared hdG hdM C.regular (E.unitary_regular χ) h3
  exact (congrArg (fun y => (MM.val ⟨χ.val, χ.property.1⟩ / DM.val ⟨χ.val, χ.property.1⟩) • y)
    h1).trans (h4.trans (congrArg
      (fun y => (MG.val ⟨χ.val, χ.property.1⟩ / DG.val ⟨χ.val, χ.property.1⟩) • y) h2).symm)

set_option maxHeartbeats 1000000 in
/-- The value relation at `χ`, for presentations `MG/DG` and `MM/DM` of the two densities whose
denominators do not vanish at `χ`. -/
theorem weightedValue_relation_of_presentations
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    {χ : unitaryUnramifiedCharacters νM}
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ)
    (MG DG MM DM : unramifiedRegularFunctions νM)
    (hρG : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DG.val w ≠ 0 → rationalValueAt (packageDensity PG) hw.2.1 = MG.val w / DG.val w)
    (hρM : ∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
      DM.val w ≠ 0 → rationalValueAt (packageDensity PM) hw.2.2.fst = MM.val w / DM.val w)
    (hdG : DG.val ⟨χ.val, χ.property.1⟩ ≠ 0) (hdM : DM.val ⟨χ.val, χ.property.1⟩ ≠ 0) :
    (MM.val ⟨χ.val, χ.property.1⟩ / DM.val ⟨χ.val, χ.property.1⟩) • E.unitaryValue χ =
      (MG.val ⟨χ.val, χ.property.1⟩ / DG.val ⟨χ.val, χ.property.1⟩) • C.value :=
  LinearMap.ext fun v =>
    (WeightedCExtension.smul_unitaryValue_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π
      PG PM hN _ E χ v).trans
    ((weightedValue_relation_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN E C
      MG DG MM DM hρG hρM hdG hdM v).trans
      (CExtensionAt.smul_value_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM _ C
        v).symm)

set_option maxHeartbeats 1000000 in
/-- A presentation `MG/DG` on `X(M_I)` of the density `µ^G` of `PG` whose denominator does not
vanish at the unitary character `χ`, together with the package weight at `χ`. -/
theorem exists_standardDensity_presentation (χ : unitaryUnramifiedCharacters νM) :
    ∃ MG DG : unramifiedRegularFunctions νM,
      DG.val ⟨χ.val, χ.property.1⟩ ≠ 0 ∧
      (∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
        DG.val w ≠ 0 → rationalValueAt (packageDensity PG) hw.2.1 = MG.val w / DG.val w) ∧
      PG.weight (standardLeviCharacterRestrict hG hi hν I hζ χ) =
        MG.val ⟨χ.val, χ.property.1⟩ / DG.val ⟨χ.val, χ.property.1⟩ := by
  have h := exists_packageWeight_presentation PG (standardLeviCharacterRestrict hG hi hν I hζ χ)
  obtain ⟨mG, dG, hdG, hfG, hwG⟩ := h
  have huG : zG ⟨χ.val, χ.property.1⟩ =
      unitaryToUnramified _ (standardLeviCharacterRestrict hG hi hν I hζ χ) :=
    Subtype.ext (ContinuousMonoidHom.ext fun _ => rfl)
  have hm := (standardTransport_val hG hi hν I hζ mG ⟨χ.val, χ.property.1⟩).trans
    (congrArg mG.val huG)
  have hd := (standardTransport_val hG hi hν I hζ dG ⟨χ.val, χ.property.1⟩).trans
    (congrArg dG.val huG)
  refine ⟨regularFunctionTransport (standardLeviParameterIso hG hi hν I hζ) eM mG,
    regularFunctionTransport (standardLeviParameterIso hG hi hν I hζ) eM dG,
    fun h0 => hdG (hd.symm.trans h0), fun w hw h0 => ?_, eq_div_of_eq_div hwG hm hd⟩
  have hm' := standardTransport_val hG hi hν I hζ mG w
  have hd' := standardTransport_val hG hi hν I hζ dG w
  exact eq_div_of_eq_div (rationalValueAt_eq hw.2.1 (fun h1 => h0 (hd'.trans h1)) hfG) hm' hd'

set_option maxHeartbeats 400000 in
/-- At a unitary character `χ`, the parameter of the lower density is the unitary character
`sχ` restricted to the parameter scheme of `χ_s`. -/
theorem lowerUnitaryParameter_eq (χ : unitaryUnramifiedCharacters νM) :
    zM ⟨χ.val, χ.property.1⟩ = unitaryToUnramified _ (DynamicInducedOrbit.leviCharacterRestrict χs
        (lowerCharacterConjugation hG hi hν I I' hζ n hn χ)) :=
  Subtype.ext (ContinuousMonoidHom.ext fun _ => rfl)

set_option hygiene false in
local notation "hpS" => DynamicOppositeCanonicalScalar.parameterProjection_continuous χs
set_option hygiene false in
local notation "hSS" =>
  parameterScheme_isConnectedReductive χs (lowerAmbient_isConnectedReductive hG hi hν I')

set_option maxHeartbeats 1000000 in
/-- A reduced presentation of the lower density on the unramified characters of the parameter
scheme of `χ_s`. -/
theorem lowerDensity_reducedFraction :
    ∃ a b : unramifiedRegularFunctions
        (fun ψ => (rationalNormCharacters (parameterScheme χs) ψ).toMul),
      (∀ z, RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM) z ↔
        b.val z ≠ 0) ∧
      ∀ z (hz : RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM) z),
      rationalValueAt (packageDensity PM) hz = a.val z / b.val z := by
  obtain ⟨a, b, -, hreg, hval⟩ :=
    exists_reducedFraction_regularAt (parameterScheme χs) hpS hSS (packageDensity PM)
  exact ⟨a, b, hreg, hval⟩

set_option maxHeartbeats 1000000 in
/-- The lower density is regular at the parameter of every unitary character. -/
theorem lowerDensity_regularAt_unitary (χ : unitaryUnramifiedCharacters νM) :
    RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM)
      (zM ⟨χ.val, χ.property.1⟩) :=
  (congrArg (fun x => RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM) x)
    (lowerUnitaryParameter_eq hG hi hν I I' hζ n hn χ)).mpr
    (packageDensity_regularAt_unitary PM _)

set_option maxHeartbeats 1000000 in
/-- The lower package weight at `sχ` is the value of the lower density at the parameter of
`χ`. -/
theorem lowerWeight_eq_rationalValueAt (χ : unitaryUnramifiedCharacters νM) :
    PM.weight (DynamicInducedOrbit.leviCharacterRestrict χs
        (lowerCharacterConjugation hG hi hν I I' hζ n hn χ)) =
      rationalValueAt (packageDensity PM)
        (lowerDensity_regularAt_unitary hG hi hν I I' hζ n hn hRefl hCST π PM χ) :=
  (packageWeight_eq_rationalValueAt PM _).trans
    (rationalValueAt_congr_point (S := parameterScheme χs) (hp := hpS) (hS := hSS)
      (f := packageDensity PM) (lowerUnitaryParameter_eq hG hi hν I I' hζ n hn χ).symm
      (packageDensity_regularAt_unitary PM _)
      (lowerDensity_regularAt_unitary hG hi hν I I' hζ n hn hRefl hCST π PM χ))

set_option hygiene false in
local notation "Rs" => unramifiedRegularFunctions
  (fun ψ => (rationalNormCharacters (parameterScheme χs) ψ).toMul)
set_option hygiene false in
local notation "TM" => regularFunctionTransport (lowerParameterIso hG hi hν I I' hζ n hn) eM

set_option maxHeartbeats 1000000 in
/-- A denominator vanishing nowhere on the regular locus of the lower density, transported to
`X(M_I)`, does not vanish at a unitary character. -/
theorem lowerDenominator_ne_zero (b : Rs)
    (hr : ∀ z, RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM) z →
      b.val z ≠ 0)
    (χ : unitaryUnramifiedCharacters νM) :
    (TM b).val ⟨χ.val, χ.property.1⟩ ≠ 0 :=
  fun h0 => hr _ (lowerDensity_regularAt_unitary hG hi hν I I' hζ n hn hRefl hCST π PM χ)
    ((lowerTransport_val hG hi hν I I' hζ n hn b ⟨χ.val, χ.property.1⟩).symm.trans h0)

set_option maxHeartbeats 4000000 in
/-- A presentation `a/b` of the lower density on its regular locus gives the presentation
`T a / T b` on `cWeightedDomain`. -/
theorem lowerDensity_transport_eq (a b : Rs)
    (hv : ∀ z (hz : RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM) z),
      rationalValueAt (packageDensity PM) hz = a.val z / b.val z)
    (w : X) (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM) :
    rationalValueAt (packageDensity PM) hw.2.2.fst = (TM a).val w / (TM b).val w :=
  eq_div_of_eq_div (hv _ hw.2.2.fst) (lowerTransport_val hG hi hν I I' hζ n hn a w)
    (lowerTransport_val hG hi hν I I' hζ n hn b w)

set_option maxHeartbeats 4000000 in
/-- A presentation `a/b` of the lower density on its regular locus gives the lower package
weight at `sχ` as `T a(χ) / T b(χ)`. -/
theorem lowerWeight_eq_transport (a b : Rs)
    (hv : ∀ z (hz : RationalFunctionRegularAt (parameterScheme χs) hpS hSS (packageDensity PM) z),
      rationalValueAt (packageDensity PM) hz = a.val z / b.val z)
    (χ : unitaryUnramifiedCharacters νM) :
    PM.weight (DynamicInducedOrbit.leviCharacterRestrict χs
        (lowerCharacterConjugation hG hi hν I I' hζ n hn χ)) =
      (TM a).val ⟨χ.val, χ.property.1⟩ / (TM b).val ⟨χ.val, χ.property.1⟩ :=
  eq_div_of_eq_div ((lowerWeight_eq_rationalValueAt hG hi hν I I' hζ n hn hRefl hCST π PM χ).trans
      (hv _ (lowerDensity_regularAt_unitary hG hi hν I I' hζ n hn hRefl hCST π PM χ)))
    (lowerTransport_val hG hi hν I I' hζ n hn a ⟨χ.val, χ.property.1⟩)
    (lowerTransport_val hG hi hν I I' hζ n hn b ⟨χ.val, χ.property.1⟩)

set_option maxHeartbeats 4000000 in
/-- A presentation `MM/DM` on `X(M_I)` of the lower density `µ^{M'}` of `PM`, read at `s·`,
whose denominator does not vanish at the unitary character `χ`, together with the package weight
at `sχ`. -/
theorem exists_lowerDensity_presentation (χ : unitaryUnramifiedCharacters νM) :
    ∃ MM DM : unramifiedRegularFunctions νM,
      DM.val ⟨χ.val, χ.property.1⟩ ≠ 0 ∧
      (∀ w (hw : w ∈ cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM),
        DM.val w ≠ 0 → rationalValueAt (packageDensity PM) hw.2.2.fst = MM.val w / DM.val w) ∧
      PM.weight (DynamicInducedOrbit.leviCharacterRestrict χs
          (lowerCharacterConjugation hG hi hν I I' hζ n hn χ)) =
        MM.val ⟨χ.val, χ.property.1⟩ / DM.val ⟨χ.val, χ.property.1⟩ :=
  match lowerDensity_reducedFraction hG hi hν I I' hζ n hn hRefl hCST π PM with
  | ⟨a, b, hr, hv⟩ => ⟨TM a, TM b,
      lowerDenominator_ne_zero hG hi hν I I' hζ n hn hRefl hCST π PM b (fun z hz => (hr z).mp hz) χ,
      fun w hw _ => lowerDensity_transport_eq hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
        a b hv w hw,
      lowerWeight_eq_transport hG hi hν I I' hζ n hn hRefl hCST π PM a b hv χ⟩

set_option maxHeartbeats 1000000 in
/-- **The weighted and the unweighted values for one Weyl index.** For an extension `E` of the
weighted c-family `c̃(s, ·)`, a unitary character `χ` and an extension `C` of `c(s, ·)` regular
at `χ`: `µ^{M'}(sχ) · E.unitaryValue χ = µ^G(χ) · C.value`, the weights being the package
weights at the restricted characters. -/
theorem weightedValue_relation
    (E : WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN)
    (χ : unitaryUnramifiedCharacters νM)
    (C : CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM χ) :
    PM.weight (DynamicInducedOrbit.leviCharacterRestrict χs
        (lowerCharacterConjugation hG hi hν I I' hζ n hn χ)) • E.unitaryValue χ =
      PG.weight (standardLeviCharacterRestrict hG hi hν I hζ χ) • C.value := by
  have hGp := exists_standardDensity_presentation hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG
    PM χ
  obtain ⟨MG, DG, hdG, hρG, hwG⟩ := hGp
  have hMp := exists_lowerDensity_presentation hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG
    PM χ
  obtain ⟨MM, DM, hdM, hρM, hwM⟩ := hMp
  exact smul_eq_smul_of_eq (weightedValue_relation_of_presentations hG hi hν I I' hζ hζ' n hn K
    hK hRefl hCST hPK π PG PM hN E C MG DG MM DM hρG hρM hdG hdM) hwM hwG

end Relation

/-! ### The value relation for every Weyl index -/

section Statement

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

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
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I

variable {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))

variable {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  (sc : Tc.toGrp ⟶ Standard.leviScheme i ν (rootSet i ν I)) (hs : IsSplitComponent sc)

set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I sc
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I sc hs

variable [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
  (PM : ∀ s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I'),
    LowerDensityPackage hG hi hν I I' hζ (R.normalizer s) (R.levi_le s) π hRefl hCST)

set_option hygiene false in
local notation "orbitMap" => discreteSeriesOrbitMap CM hCM mu νM
  (discreteSeriesClass CM hCM mu π hsq)
set_option hygiene false in
local notation "χ_" s => lowerCocharacter i ν (rootSet i ν I') ζ (R.normalizer s)
set_option hygiene false in
local notation "nₛ" => R.normalizer
set_option hygiene false in
local notation "hnₛ" => R.levi_le

set_option maxHeartbeats 1000000 in
/-- The lower density at `s(π ⊗ χ)` is the weight of the lower package at the restriction of
`sχ`. -/
theorem lowerPlancherelWeight_lowerOrbitMap_orbitMap
    (s : WeylIndex i ν (rootSet i ν I) (rootSet i ν I')) (χ : unitaryUnramifiedCharacters νM) :
    lowerPlancherelWeight hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq hRefl hCST (PM s)
        (lowerOrbitMap hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq (orbitMap χ)) =
      (PM s).weight (DynamicInducedOrbit.leviCharacterRestrict (χ_ s)
        (lowerCharacterConjugation hG hi hν I I' hζ (nₛ s) (hnₛ s) χ)) :=
  (congrArg (lowerPlancherelWeight hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq hRefl hCST
      (PM s))
    (lowerOrbitMap_orbitMap hG hi hν I I' hζ (nₛ s) (hnₛ s) CM hCM mu π hsq χ)).trans
    (LowerPacket.lowerPlancherelWeight_orbitMap hi I' ζ (nₛ s) hG hν I hζ (hnₛ s) sc mu hs π hsq hRefl hCST
      (PM s) (lowerCharacterConjugation hG hi hν I I' hζ (nₛ s) (hnₛ s) χ))

set_option maxHeartbeats 1000000 in
/-- **The weighted and the unweighted values** (Waldspurger V.2.3, printed p.294):
`WeightedCValueRelationStatement` holds. -/
theorem weightedCValueRelation :
    WeightedCValueRelationStatement hG hi hν I I' hζ hζ' hKc hPK sc hs π mu hsq hRefl hCST
      PG R PM := by
  intro hN s E χ C
  exact smul_eq_smul_of_eq
    (weightedValue_relation hG hi hν I I' hζ hζ' (nₛ s) (hnₛ s) K hKc hRefl hCST hPK π PG (PM s)
      (hN s) E χ C)
    (lowerPlancherelWeight_lowerOrbitMap_orbitMap hG hi hν I I' hζ sc hs π mu hsq hRefl hCST R PM
      s χ)
    (standardLeviPlancherelWeight_orbitMap hG hi hν I hζ π CM hCM mu hsq hRefl hCST PG.K PG.hK
      PG.hPK PG.hOppK PG.p PG.q PG.hDForward PG.hneForward PG.hDForwardΩ PG.hDReverse
      PG.hneReverse PG.hDReverseΩ PG.hD PG.hne PG.hirr PG.hreg χ)

end Statement

end Langlands.HarishChandraSchwartz.WeakExpansion
