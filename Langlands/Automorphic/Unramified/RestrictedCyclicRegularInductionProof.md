# Restricted cyclic automorphic induction at a conjugate pair of places

`Langlands.Automorphic.Unramified.restrictedCyclicRegularInduction` proves
`RestrictedCyclicRegularInductionStatement.{uF, uE, uV, uW}`. For the given
cuspidal realization `T` over `E`, it produces an index `r` and a cuspidal
class `c` over the CM field `F` satisfying `IsoClass.IsWeakInductionOf c T.isoClass`.
This is the existence and cuspidality conclusion of Arthur and Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
Chapter III, Theorem 6.2 and Lemma 6.4, printed pp. 215–217, under additional
hypotheses at two finite places.

The proof applies `Langlands.TraceFormula.restrictedCyclicRegularInduction_of_nonsplitPlaces`
to `Langlands.TraceFormula.cyclicRegularInductionAtNonsplitPlaces`, keeping
the two field universes and the two presentation universes independent.
The latter theorem uses the simple trace comparison for cuspidal classes.
The first special place supplies matching cusp forms. At the second, the
elliptic tests have the same nonzero trace on all conjugates of the upper
component. The resulting nonzero sum forces the family of weakly induced
cuspidal terms over `F` to be nonempty.

To specialize, take `Harris.conjPlace F v₀` as the second place. Symmetry of
`v₀ ≠ c(v₀)` gives the required order of the inequality. The unique places
`w₀` and `wc` and their supercuspidality hypotheses apply directly, even
when either place ramifies. At infinity, `F` is totally complex, so `E/F`
is unramified there.

Since `E/F` is Galois of prime degree, its Galois group has a generator `σ`
of order `[E : F]`. Every power `σ ^ i` with `0 < i < [E : F]` is nontrivial.
The hypothesis for this automorphism gives the conjugate presentation whose
component at `w₀` is supercuspidal and inequivalent to the original one.
This suffices without using the separate hypotheses of global non-stability
and weak automorphic induction from a unitary Hecke character.
