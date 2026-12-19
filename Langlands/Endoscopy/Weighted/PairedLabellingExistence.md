# Simultaneous regular labels at a common residue cardinality

Let $F,L$ have residue cardinality $|k|$ for a finite field $k$. Fix a
nonstandard Levi pair with common finite action group $\Gamma$, an
unramified quotient onto $\Gamma$ over $F$, and an upper bound $N$ for
both absolute character ranks. Impose `WaldspurgerGood N (ringChar k)`
and exclude the prime divisors of `parameterModulus ψ`. These conditions
use the rank bound and the fixed isogeny data and are independent of the
ramification indices of $F$ and $L$.

`RealizesRegularLabels` requests `RegularLabellingStatement` for one datum
at every choice of tame grading and quotients. `LabellingInputs` asks for
this on each side in the indicated field together with the field results
on tame frames, gradings and quotients in the relevant universes.

`PairedLabellingExistenceStatement` is the following implication from these
inputs in both fields. One can choose frames and gradings for both fields,
a surjective quotient of the absolute Galois group of $k$ with open kernel
realizing the given quotient over $F$, and an unramified quotient over
$L$ realizing that same residue quotient. On these data one obtains both
pairs of labellings and all conclusions of `PairedLabellingStatement`.
In particular every first-side regular parameter over $L$ has a match over
$F$ whose nonstandard image also matches. The conclusion concerns the
parameter comparison. It asserts no equality of orbital integral values.

The statement combines `FieldComparison`, `TameQuotient`, `JointAction`,
`ParameterPrime` and `PairedLabelling`. The common finite field and the
successive leading terms are the single-datum ingredients of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales pondérées*,
§§6.1–2 and 7.1, pp. 1795–1796 and 1809–1811. The nonstandard comparison
uses the character transport of Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, Definitions 17.1, 17.3–4 and Proposition 17.5,
pp. 172–173. The simultaneous assertion is derived here from the indicated
single-datum inputs. The precise prime tests are given in `GoodPrime` and
`ParameterPrime`.
