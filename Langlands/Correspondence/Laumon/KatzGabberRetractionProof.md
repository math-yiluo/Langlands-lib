# The Katz–Gabber retraction theorem

Module `Langlands.Correspondence.Laumon.KatzGabberRetractionProof`, namespace
`Langlands.Henniart.Laumon`.

`katzGabberRetraction` has type `KatzGabberRetractionStatement.{u}` (module
`Langlands.Correspondence.Laumon.CanonicalExtension`). For every finite field `k : Type u` and
every end `e`, with `t = gmEndPoint k e`, `ρ = gmLocalMonodromy k e`,
`N = coverKernel t (IsTameCoverAt k e.opposite)` the kernel of the quotient of `π₁(𝔾_m, t)`
classifying the covers tame at the opposite end, and `I = (endUnramifiedField k).fixingSubgroup`
the inertia group:

1. every `σ` with `ρ σ ∈ N` is `1`;
2. there is a unique Katz–Gabber retraction `r` (`IsKatzGabberRetraction k e r`: `r` is
   continuous, trivial on `N`, satisfies `r (ρ σ) = σ`, and maps the geometric fundamental group
   `gmGeometricSubgroup k t` into `I`);
3. every Katz–Gabber retraction has kernel `coverKernel t (specialCover k e)`, the kernel of the
   quotient classifying the special covers relative to `e`;
4. every continuous homomorphism `r'` from the geometric fundamental group to `I` that is trivial
   on `N` and retracts `ρ` on inertia agrees with the Katz–Gabber retraction on the geometric
   fundamental group.

## Proof

The theorem is a composition of results of the Library; it has no proof steps of its own.

- `katzGabberRetractionStatement_of_specialCoverEquivalence` (module
  `Langlands.Correspondence.Laumon.KatzGabberRetraction`) proves
  `SpecialCoverEquivalenceStatement.{u} → KatzGabberRetractionStatement.{u}`. It is the proof of
  `KatzGabberRetractionReductionStatement`; the page of `KatzGabberRetraction` explains its
  proof. In short: the equivalence between special covers of `𝔾_m` and finite étale
  covers of the punctured end gives the retraction of `ρ` with kernel the special kernel, and
  uniqueness comes from a finite-quotient argument on the geometric fundamental group.
- `specialCoverEquivalence_of_cofinality_of_galoisLift` (module
  `Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction`) proves
  `SpecialCoverEquivalenceReduction.{u}`, that is,
  `GeometricTameKummerCofinalityStatement.{u} → LaurentKummerGaloisLiftStatement.{u} →
  SpecialCoverEquivalenceStatement.{u}`.
- `geometricTameKummerCofinality` (module
  `Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof`) proves
  `GeometricTameKummerCofinalityStatement.{u}`: over an algebraically closed field the Kummer
  covers of `𝔾_m` of degree prime to the characteristic are connected and tame at `0` and `∞`, and
  every connected cover tame at both ends is one of them.
- `laurentKummerGaloisLift` (module
  `Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof`) proves
  `LaurentKummerGaloisLiftStatement.{u}`: lifting of automorphisms of the algebraic closure of
  the end field along a Kummer and constant extension `endKummerMap k k' n`.

So `katzGabberRetraction` is
`katzGabberRetractionStatement_of_specialCoverEquivalence
  (specialCoverEquivalence_of_cofinality_of_galoisLift geometricTameKummerCofinality
    laurentKummerGaloisLift)`.

## Sources and route

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Théorème (2.2.2.2), p. 157, and Katz,
*Local-to-global extensions of representations of fundamental groups*, Ann. Inst. Fourier 36(4)
(1986), Corollaries (1.4.9)–(1.4.11), pp. 82–83. The route follows Katz: his Main Theorem
(1.4.1), p. 76 (the special-cover equivalence, in the henselian form of Laumon (2.2.2), p. 156)
gives the retraction theorem by Corollaries (1.4.7)–(1.4.11), pp. 81–83. Where Katz's proof of
Corollary (1.4.10), p. 83, uses that the geometric local group `π₁(Spec K^sep((T⁻¹)))` has a
unique `p`-Sylow subgroup, the proof in `KatzGabberRetraction` obtains the needed Sylow exponents
from special covers given by the equivalence itself (`exists_inertia_exponents`).

## Axioms

`#print axioms Langlands.Henniart.Laumon.katzGabberRetraction` reports `propext`,
`Classical.choice` and `Quot.sound`.
