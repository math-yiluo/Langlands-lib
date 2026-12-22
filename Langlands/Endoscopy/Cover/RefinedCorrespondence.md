# Refined local correspondence for the finite covers

`RefinedCorrespondenceStatement` states the implication in T. Kaletha,
*Covers of reductive groups and functoriality*, arXiv 2209.14357v2,
Theorem 2.6.2, pp. 33–37, for the quasi-split group and the finite
covers attached to its pseudo-fundamental group. The source is
`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
This is a proposition for specified local models. It neither proves
nor assumes the correspondence for covers.

## Local inputs

Take a characteristic-zero local field $F$ with separable closure $K$,
a quasi-split connected reductive group $G$, the extension $U$ of
(2.1.1) from the quasi-split construction, and the map $q$ from the Weil
group $W$ to the absolute Galois group. Use $W\times J$ for the local
Langlands group, with $J=\mathrm{SL}_2(\mathbb C)$ in the nonarchimedean
case and $J=1$ in the archimedean case. The field, groups, map, central
extension and local models are arguments of the proposition. The Lean
types allow other topological fields and groups. The intended
specialization uses these local objects.

* `Refined.Ordinary` supplies the ordinary split L-group with its dual
  centre identification, Whittaker data and the two sets to be related.
  `Spectrum` uses a supplied test for irreducible admissible models and
  representatives unique up to complex linear intertwining. These models
  must realize the local equivalence classes. The definition does not
  construct the archimedean or smooth representation category.
* `Parameters` uses representatives of homomorphisms over $W$, continuous
  on $W$, with supplied tests for algebraicity on $J$ and compatibility
  with Jordan decomposition. Every such homomorphism has a unique class
  up to conjugation by the dual group.
* For each $\phi$, the quotient defining the finite label group has source
  $S_\phi$, the centralizer of the image inside $\widehat G$. Its kernel
  is $S_\phi^\circ Z(\widehat G)^\Gamma$. Indeed the kernel condition tests
  membership in the centre of the L-group after division by an element of
  the identity component. In the dual group this centrality is precisely
  membership in the fixed centre for the Weil action. This is the
  quasi-split label group $\pi_0(S_\phi/Z(\widehat G)^\Gamma)$ used in
  the proof on pp. 36–37. The formulation does not range over rigid inner
  forms. `Irr` uses the characters of finite-dimensional irreducible
  complex representations of this finite group.

## The implication

The hypothesis `OrdinaryHypothesis` is the refined packet assertion for
connected reductive groups with the same adjoint group. `SameAdjoint`
uses a common algebraic quotient, requiring both maps on geometric points
to be surjective with kernel the centre. In characteristic zero this tests
the adjoint quotients on the algebraic closure. This hypothesis includes
the $z$-extensions used in Theorem 2.6.2. The input models supply neither
an ordinary parameter assignment nor one for the covers.

A `Twist` records $(n,x,t)$ with $n>0$ and $x$ represented by evaluation
at $t$. The representation side uses the actual finite pushout by $x$.
`Genuine` imposes the standard scalar action of every $n$-th root of
unity. The parameter side uses `CoveredLGroup` for $t$ and $q$. For each
such twist the conclusion asks for a surjection from the genuine classes
to parameter classes. For every Whittaker datum, the labels inject each
fiber into the irreducible characters of its component group. They also
surject when $F$ is totally disconnected, the nonarchimedean case.

The assignments must work simultaneously for every specified change of
cochain. For a bounded Weil cochain giving a transition from $b$ to $a$
on the L-side, `Change` supplies the cover comparison from $a$ to $b$
of Construction 2.3.7, its pullback on the representation classes, the
pushforward on parameter classes and the induced component isomorphisms.
The comparison uses the circle pushouts so the two moduli may differ
(Remark 2.1.8). The intertwining equation tests pullback on the image of
$U$, accounting for the remaining circle scalar. On parameters it tests
multiplication by the central cochain up to conjugacy as in (2.6.3).
`Compatible` requires equality of the resulting parameter classes and
of the two labels after transport. These comparison data are inputs to
the conditional assertion. It addresses the central cocycle case and
does not construct the hypercocycle limit of (2.6.2) or state an
endoscopic transfer identity.
