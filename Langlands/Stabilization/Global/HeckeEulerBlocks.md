# Recovering Arthur blocks from cuspidal Euler factors

`HeckeEulerBlocksStatement` derives `HeckeParameter.Rigid` from the
recovery of cuspidal constituents by their Euler polynomials and a
realization of individual twists. The motivation is Arthur, *The Endoscopic
Classification of Representations*, §§1.3–1.4, pp. 20–28, especially the
determination of formal sums by unramified data in Theorems 1.3.2–1.3.3,
as used in §3.3 for the contribution of a parameter. Here the assertion is
the uniqueness of a formal sum fitting one family. It applies before imposing
self-duality. It makes no assertion of automorphic existence for an arbitrary
formal sum or of uniqueness of representatives at a fixed level.

## Inputs

Work over a number field $F$ with GL labels over $E$. For each cuspidal
label $\pi$ of rank $m$ and $e\in\mathbb Q$, `Twists` supplies a cuspidal
class of rank $m$ over $E$ with an attached spectral system. The map from
the triples $(m,\pi,e)$ to these classes is injective. This is a GL input
on **single** twists. Its intended interpretation uses unitary base labels
and twisting by the real power $e$ of the norm of the determinant.

The required local formula identifies the Euler polynomial of this system at
almost every finite place $w$ with the reversal of the characteristic
polynomial of
\[
  (\mathrm{N}w)^{-e}\,\phi_{\pi,w}(\mathrm{Fr}_w).
\]
The matrix uses the finite component in `HeckeParameter` and geometric
Frobenius. Reversal takes $\det(XI-M)$ to $\det(I-XM)$ for these invertible
matrices. The formula is assumed individually, with the exceptional places
allowed to depend on the twist.

The other input, `Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt E`,
is the automorphic theory's statement for arbitrary finite lists of cuspidal
classes with attached spectral systems. Equality of the Euler polynomials
of the two finite sums almost everywhere gives a matching of the classes
with multiplicity.

## Reduction

* `expand` replaces each block $(m,\pi,d)$ by the string of triples with
  exponents $(d-1)/2-j$ for $0\le j<d$, retaining the rank and cuspidal
  label. `expand_injective` recovers a longest block from its top
  exponent. A block on the opposite side containing that triple has length
  at least $d$. Its own top exponent must occur back on the first side,
  so its length is at most $d$. Cancel the common string and use strong
  induction on the remaining multiset. This handles equal lengths, repeated
  labels and repeated blocks.
* `common` uses the same Frobenius lift for two descriptions fitting the
  same family. Its characteristic polynomial on the indicated standard
  summand, after taking the inertia-degree power, gives equality of
  `HeckeParameter.poly` for every $w$ above a good $v$. Finiteness of
  the fibres of restriction takes the cofinite assertion from $F$ to $E$.
* `poly` writes the characteristic polynomial product using the expanded
  multiset. `Twists.euler` multiplies the local formulas over the finite
  type of its occurrences. Reversal is multiplicative over $\mathbb C$.
  The finite sum of attached spectral systems therefore has the desired
  Euler polynomial almost everywhere.
* `Twists.rigid` uses
  `TraceFormula.HeckeIsolation.exists_equiv_of_sameEulerPolynomials` to
  match these occurrences. Injectivity on the individual twists recovers
  the expanded multiset, and `expand_injective` gives equality of formal
  sums. In particular `HeckeParameter.Rigid.injective` and
  `HeckeParameter.Rigid.separatesBlocks` can be applied under these hypotheses.
