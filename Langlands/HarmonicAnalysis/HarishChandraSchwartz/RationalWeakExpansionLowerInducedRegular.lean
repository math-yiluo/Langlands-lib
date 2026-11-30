import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularPointInputs

/-! # The lower induced representations of the weak expansion at a regular unitary twist -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily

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

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'
section Representations

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))

set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn

/-- **The twisted lower inducing representation** `s(π ⊗ z)` of `(s·M)(F)`: the conjugate
`sπ = π ∘ e⁻¹` twisted by the conjugate character `sz = z ∘ e⁻¹`. -/
abbrev lowerTwistedRepresentation (z : unitaryUnramifiedCharacters νM) :
    SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χs) :=
  (SmoothRep.pullback (eₛ).symm π.obj).twist
    (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
      ⟨z.val, z.property.1⟩).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker (leviNormCharacters χs)
      (lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn ⟨z.val, z.property.1⟩))

/-- **The lower induced representation** `I^{M'}_{M' ∩ s·P}(s(π ⊗ z))` of `M'(F)`: normalized
induction of `lowerTwistedRepresentation` along the dynamic parabolic of the lower cocharacter.
It is the representation whose coefficients `lowerCompactCoefficient` computes. -/
abbrev lowerInducedRepresentation (z : unitaryUnramifiedCharacters νM) :
    SmoothRep.{0, u, max u uV} ℂ (RationalPoint F 𝐋.X) :=
  (normalizedInductionFunctor (decomposition χs) (radical_isClosed χs)).obj
    (lowerTwistedRepresentation hG hi hν I I' hζ n hn π z)

end Representations

section Statement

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

set_option linter.overlappingInstances false in
omit [BorelSpace (𝐌 ⧸ CM)] in
/-- **The lower induced representations at a regular unitary twist** (Waldspurger V.1.1, proof,
with IV.2.2(i) and III.4.1). For `π` square integrable modulo the split centre and `z` a regular
unitary twist, each lower induced representation `I^{M'}_{M'∩s·P}(s(π ⊗ z))` is admissible and
irreducible; two of them are equivalent only for normalizer elements with the same class modulo
`W^{M'}`; and for a system of representatives of the Weyl indices they are pairwise
inequivalent. -/
def LowerInducedRegularStatement [BorelSpace (𝐌 ⧸ CM)] : Prop :=
  IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu →
  ∀ z ∈ regularUnitaryTwists i ν I π.obj,
    (∀ (n : normalizerPoints i)
      (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I')),
      (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).IsAdmissible ∧
      (lowerInducedRepresentation hG hi hν I I' hζ n hn π z).IsIrreducible) ∧
    (∀ (n₁ n₂ : normalizerPoints i)
      (hn₁ : conjugatedLevi i ν (rootSet i ν I) n₁ ≤ standardLevi i ν (rootSet i ν I'))
      (hn₂ : conjugatedLevi i ν (rootSet i ν I) n₂ ≤ standardLevi i ν (rootSet i ν I')),
      Nonempty ((lowerInducedRepresentation hG hi hν I I' hζ n₁ hn₁ π z).representation.Equiv
        (lowerInducedRepresentation hG hi hν I I' hζ n₂ hn₂ π z).representation) →
      (QuotientGroup.mk n₂ : relativeWeylGroup i) * (QuotientGroup.mk n₁)⁻¹ ∈
        lowerWeylSubgroup i ν (rootSet i ν I')) ∧
    ∀ (R : Representatives i ν (rootSet i ν I) (rootSet i ν I'))
      (s t : WeylIndex i ν (rootSet i ν I) (rootSet i ν I')), s ≠ t →
      IsEmpty ((lowerInducedRepresentation hG hi hν I I' hζ (R.normalizer s) (R.levi_le s)
          π z).representation.Equiv
        (lowerInducedRepresentation hG hi hν I I' hζ (R.normalizer t) (R.levi_le t)
          π z).representation)

end Statement

end Langlands.HarishChandraSchwartz.WeakExpansion
