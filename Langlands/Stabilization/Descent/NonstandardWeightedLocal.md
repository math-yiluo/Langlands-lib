# Weighted local comparison near the origin

Mœglin–Waldspurger, vol. 2, VII.9.2, pp. 924–925, pass from the regular
Lie algebra identity to the comparison of the two stable weighted group
functions on geometric distributions near the origin.
`NonstandardWeightedLocalStatement` gives this implication in the orbital
quotient and weighted tower formalism.

Fix a Levi pair for a common action, with a simple coroot matching `q`.
Over a nonarchimedean local field of characteristic zero with residue
characteristic greater than five, take an unramified quotient and paired
Lie evaluations `Y`. Assume `PairedRegularIdentity` for these evaluations.
This is the regular weighted fundamental lemma input from
`Langlands.Endoscopy.Weighted.PairedRegularIdentity`. The residue
characteristic bound here is used for logarithmic germs and by itself
does not establish that input.

Let \(T\) transfer tests from the second quotient to the first. The
regular set is dense and evaluation on the first side is continuous.
The common roots have small coordinates. `Neighborhood` and `Deformation`
of `NonstandardWeightedGerm` specify the semisimple classes \(Z\), admissible
region \(U\), central shifts, translated rows and auxiliary expansions.
For the two chosen nodes, `ExponentialRows` asks that each regular
\(i\in U\) have a Lie parameter \(b\), a second index \(k\), and nonzero
normalizing factors \(d,e\) with

\[
 m_i=(e/d)[k],\qquad
 d\,s_1(\mathrm{ev}_i)=Y.S(b),\qquad
 e\,s_2(\mathrm{ev}_k)=Y.T(Y.j(b)).
\]

The factors allow for the choice of generators in exponential coordinates.
The existence and compatibility of these coordinates are hypotheses.

A clearing of the matched coroot scales exists. Every such clearing
\(N\) gives the same coefficient as the common action on the Levi pair,
and for every element of the geometric submodule over \(Z\),

\[
 s_1(\delta)=N.\mathrm{coefficient}\;s_2(T^\vee\delta).
\]
