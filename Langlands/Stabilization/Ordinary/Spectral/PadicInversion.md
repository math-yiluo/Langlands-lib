# Inversion on a finite block of p-adic inducing characters

Arthur, *A stable trace formula I*, §6, pp. 84–85, explains after
(6.4)–(6.5) why data defined over the global field need not suffice
for inversion. The spectral versions on p. 88 replace the ordinary
geometric label by a representation. This module gives a test criterion
for that inversion on a finite block at one nonarchimedean place.

`PadicCharacters` fixes an ordinary source with identity twist and trivial
character and a finite family of pairwise inequivalent irreducible
admissible smooth complex representations of its rational point group.
`trace` uses the Haar measure of the source and the finite-rank trace of
the integrated action on Schwartz–Bruhat tests. The representation spaces
may have infinite dimension. The independence theorem in
`Langlands.Representation.Character.FiniteFamilyProof` makes the map from
coefficients to distributions injective. The source of this map is finite
dimensional, so the transposed pairing is surjective. Evaluating it on
coordinate vectors gives `interpolate` for arbitrary trace values.

For each index \(t\), `Rows` supplies a `LocalWeightedDatum` over the
local Weil group and a linear form on the stable target quotient.
Write \(R_t\) for the pullback along its matched transfer and the source
orbital projection. The support hypothesis says that \(R_t\) annihilates
the joint kernel of the chosen characters \(T_a\). By finite linear
algebra it has an expansion
\[
 R_t(f)=\sum_a \Delta_{ta} T_a(f).
\]
`coefficients` constructs it and `unique` proves uniqueness by independence.
`match_test` evaluates `transform` on an actual test.

For one label \(a\), assume every test annihilated by all \(R_t\) has
\(T_a(f)=0\). Interpolation transfers this implication to the space of
character values. The coordinate functional there belongs to the span
of the rows of \(\Delta\) by finite dimensionality of the value space.
`exists_inverse` extracts a finitely supported combination even if the
index set of local data is infinite. Conversely, `recover` proves that
**any** combination inverting on tests recovers the coordinate on every
value vector, by interpolating that vector first.

The two kernel hypotheses remain inputs. In particular, the argument
does not establish that a specified set of endoscopic parameters detects
a character, or identify any chosen stable linear form with a packet
character. No weighted comparison is used to obtain the inverse.
