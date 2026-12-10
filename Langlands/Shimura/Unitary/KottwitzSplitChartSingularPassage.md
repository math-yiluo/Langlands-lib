# Kottwitz's matching at all elements of the split charts from the regular semisimple elements

Let `E` be totally real, `K` a CM quadratic extension of `E`, `σ` a second kind involution of a
`K`-algebra `A`, and `c` an unramified chart of size `n` above a prime `p` at which every place of
`E` splits in `K` (`IsSplitAbovePrime E K p`). Let `D` be a local test datum (`TestDatum`) with
unramified extension `L` of `ℚ_p`, and `B` a spherical base change datum for `D`
(`SphericalBaseChange`). The functions are `f = complexHeckeFunction B.fj` on the base group
`G(ℚ_p)` and `φ = complexHeckeFunction D.phi` on the extension group `G(L)`.

`SplitChartSingularPassageStatement` (module `KottwitzSplitChartMatchingReduction`) says: if
Kottwitz's signed stable orbital matching `StableOrbitalMatchingAt B gamma` holds at every regular
semisimple element `gamma` of `G(ℚ_p)`, then it holds at every element of `G(ℚ_p)`. The source is
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §5, pp. 662–663, where the identity is deduced at all semisimple elements from
Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(Annals of Mathematics Studies 120, 1989), Chapter 1.

## Main theorem

- `splitChartSingularPassage : SplitChartSingularPassageStatement.{u, v, w, uU}`. At every split
  unramified chart, every test datum `D` with `0 < j` and every spherical base change `B`, at a
  prime `p` unramified in `K`: if `StableOrbitalMatchingAt B gamma` holds at every regular
  semisimple `gamma`, it holds at every `gamma` in `G(ℚ_p)`.

## Proof

The module `KottwitzSplitChartSingularParts` divides the passage into five statements and proves,
as `splitChartSingularPassage_of_parts`, that together they imply
`SplitChartSingularPassageStatement`. The proof of `splitChartSingularPassage` applies
`splitChartSingularPassage_of_parts` to the Library's proofs of the five statements:

| Statement | Proof | Module |
| --- | --- | --- |
| `SplitChartSemisimpleStableClassStatement` | `splitChartSemisimpleStableClass` | `KottwitzSplitChartSemisimpleStableClassProof` |
| `SplitChartSemisimpleNormFibreStatement` | `splitChartSemisimpleNormFibre` | `KottwitzSplitChartSemisimpleNormFibre` |
| `SplitChartSemisimpleIntegrabilityStatement` | `splitChartSemisimpleIntegrability` | `KottwitzSplitChartSemisimpleIntegrability` |
| `SplitChartSingularOrbitalIdentityStatement` | `splitChartSingularOrbitalIdentity` | `KottwitzSplitChartSingularIdentityProof` |
| `SplitChartSingularOrbitalVanishingStatement` | `splitChartSingularOrbitalVanishing` | `KottwitzSplitChartSingularVanishing` |

At each semisimple `gamma` these give the five predicates at `gamma`:

1. the stable class of `gamma` is its conjugacy class (`StableClassIsConjugacyClassAt`);
2. the norm fibre of `gamma` is one twisted conjugacy class (`NormFibreIsTwistedClassAt`);
3. the orbit function of `f` at each element of the stable class and that of `φ` at each element
   of the norm fibre are integrable for compatible quotient measures
   (`SemisimpleOrbitalIntegrabilityAt`);
4. given the regular matching, the orbital integral of `f` at `x` equals the twisted orbital
   integral of `φ` at `δ`, times `(-1)` to the difference of the split ranks of the centralizer
   and the twisted centralizer, for centralizer measures normalized by one tangent volume
   (`SingularOrbitalIdentityAt`);
5. given the regular matching, if `gamma` is not the norm of an element of `G(L)`, the orbital
   integral of `f` vanishes at every `x` stably conjugate to `gamma`
   (`SingularOrbitalVanishingAt`).

`stableOrbitalMatchingAt_of_singularParts` (module `KottwitzSplitChartSingularParts`) turns them
into `StableOrbitalMatchingAt B gamma`. At an element that is not semisimple the clause
`StableOrbitalMatchingAt B gamma` holds trivially, since it assumes that `gamma` is semisimple.

The proof uses no hypothesis beyond those of the statement; its axioms are `propext`,
`Classical.choice` and `Quot.sound`.
