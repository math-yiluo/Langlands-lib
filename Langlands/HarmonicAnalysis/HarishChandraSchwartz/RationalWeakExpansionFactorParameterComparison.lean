import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionFactorParameters

/-! # The characters of two auxiliary c-integrals agree on their common Levi -/

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

local instance factorComparisonAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance factorComparisonLeviAffineHom (J : Set (characterLattice T)) :
    IsAffineHom (Standard.leviScheme i ν J).X.hom :=
  leviScheme_isAffineHom i ν J
local instance factorComparisonLeviAffine (J : Set (characterLattice T)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom
local instance factorComparisonLeviFiniteType (J : Set (characterLattice T)) :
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

variable (α α' : cocharacterLattice T)
  (hα : Dynamic.centralizer (CommGroupScheme.groupHom α ≫ i) = standardLevi i ν (rootSet i ν I'))
  (hα' : Dynamic.centralizer (CommGroupScheme.groupHom α' ≫ i) =
    standardLevi i ν (rootSet i ν I'))

set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ψ[" a "]" =>
  CommGroupScheme.groupHom (auxiliaryCocharacter i a (conjugatedCocharacter i ζ n)) ≫ i

local instance factorComparisonPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "par[" a "," h "]" =>
  rationalUnramifiedCharacterTransport (factorParameterIso hG hi hν I I' hζ n hn a h).symm

include hG hi hν hζ hn hα hα' in
/-- **The two auxiliary characters agree on common points.** For two outer cocharacters `α`
and `α'` with the same Levi `M'`, the characters `z ∘ n⁻¹(·)n` that the scheme parameter `z` of
`M` induces on the Levi subgroups of `ψ_α` and `ψ_{α'}` (both equal to `n M n⁻¹`) take the same
value at the same point. -/
theorem factorParameterTransport_apply_eq_of_coe (z : unramifiedCharacters ν₀)
    (m : DynamicOppositeStandardIntertwining.levi ψ[α])
    (m' : DynamicOppositeStandardIntertwining.levi ψ[α'])
    (hm : (m : rationalPoints G) = m') :
    (parameterTransport ψ[α] (par[α, hα] z)).val m =
      (parameterTransport ψ[α'] (par[α', hα'] z)).val m' := by
  rw [factorParameterTransport_apply hG hi hν I I' hζ n hn α hα z m,
    factorParameterTransport_apply hG hi hν I I' hζ n hn α' hα' z m']
  congr 1
  apply Subtype.ext
  rw [conjugationEquiv_apply, conjugationEquiv_apply, hm]

include hG hi hν hζ hn hα hα' in
/-- **The inverse auxiliary character.** The inverse of the character induced by `z` on the
Levi of `ψ_α` agrees, at common points, with the character induced by `z⁻¹` on the Levi of
`ψ_{α'}`. -/
theorem factorParameterTransport_inv_apply_eq_of_coe (z : unramifiedCharacters ν₀)
    (m : DynamicOppositeStandardIntertwining.levi ψ[α])
    (m' : DynamicOppositeStandardIntertwining.levi ψ[α'])
    (hm : (m : rationalPoints G) = m') :
    (parameterTransport ψ[α] (par[α, hα] z)⁻¹).val m =
      (parameterTransport ψ[α'] (par[α', hα'] z⁻¹)).val m' := by
  rw [map_inv, factorParameterTransport_apply hG hi hν I I' hζ n hn α' hα' z⁻¹ m', map_inv]
  change ((parameterTransport ψ[α] (par[α, hα] z)).val m)⁻¹ = _
  rw [factorParameterTransport_apply hG hi hν I I' hζ n hn α hα z m]
  change _ = ((unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀ z).val _)⁻¹
  congr 2
  apply Subtype.ext
  rw [conjugationEquiv_apply, conjugationEquiv_apply, hm]

end Langlands.HarishChandraSchwartz.WeakExpansion
