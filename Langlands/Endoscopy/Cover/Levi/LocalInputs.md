# Signed covers and genuine characters in arbitrary characteristic

The source is T. Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. 148 (2026), `kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
Section 2, p. 1235, allows local fields of arbitrary characteristic. The
characteristic-zero restriction in §3.7 concerns the exponential map.
`SignedLocalInputsStatement` joins three assertions from §§3.1–3.4 in the
same finite splitting field model as [DoubleCover](../DoubleCover.md),
[AdmissibleCharacter](../AdmissibleCharacter.md) and
[GenuineCorrespondence](../GenuineCorrespondence.md). Each assertion
removes `CharZero` from the corresponding statement and keeps its remaining
hypotheses and conclusion. This module states the assertions.

Use a locally compact nontrivially normed field $F$, a normed finite Galois
extension $K/F$ splitting the torus $T$, and a `CoverDatum` whose finite
signed set $R$ carries the action of $\operatorname{Gal}(K/F)$. The label
map can repeat characters or take value zero. At a symmetric index $a$ the
stabilizers of $a$ and $\{a,-a\}$ give a separable quadratic extension
$F_a/F_{\pm a}$ even in characteristic two. Its sign is a character into
$\mu_2(\mathbb C)$, which has two distinct elements in all cases here.
There is no ramification bound.

* `DoubleCoverAnyCharStatement` gives `IsDoubleCover` for the presentation
  in Definition 3.1.1 and Remark 3.1.3, pp. 1236–1238. The representatives
  include an explicit sign and an orbit coordinate $x_a$ with
  $x_a/\tau_a(x_a)=\bar a(t)$ in the symmetric case and $x_a=\bar a(t)$
  otherwise. Over $1$ the sign times the product of the quadratic signs
  tests triviality. The assertion includes openness and surjectivity of
  the map forgetting the coordinates, the Hausdorff locally compact group
  structure on the quotient, topological exactness and the covering map
  property. These topological details spell out consequences of the
  presentation. The explicit sign also covers $R=\varnothing$.
* `AdmissibleCharacterAnyCharStatement` gives `CharacterFormulas` for
  Definition 3.2.1 and Fact 3.2.2, pp. 1240–1241. The character associated
  to continuous χ-data evaluates as the sign times $\prod_a\chi_a(x_a)$,
  one factor per signed orbit. Continuous ζ-data give the ordinary character
  with value $\prod_a\zeta_a(x_a)$. Both are unique. The ratio of two
  continuous χ-data gives continuous ζ-data, and multiplying by ζ-data
  twists the genuine character by the pullback of the ordinary character.
* `GenuineCorrespondenceAnyCharStatement` asserts existence of continuous
  χ-data unconditionally. For a continuous surjection $q$ from a topological
  group $W$ to $\operatorname{Gal}(K/F)$ it takes `IsArtinFamily`,
  `IsOrdinaryTorusLLC` and `IsInductionCompatible` as hypotheses. These
  specify reciprocity on stabilizers including the square of a reversing
  element, the ordinary correspondence on cocycles with its boundedness
  criterion, and the induced orbit formula used on pp. 1244–1245. Construction
  of these inputs for a local Weil group is separate from this implication.

The last conclusion first identifies the ordinary ζ-parameter by the
product over right cosets in Lemma 3.4.4. For each Tits system of §3.3,
pp. 1241–1243, it gives a unique family of bijections from genuine
characters to parameter classes, indexed by gauges. The equivalence on
parameters is dual torus conjugacy (Definition 3.4.1). The normalization
uses the cochain of Definition 3.4.5 for every choice of representatives
and the prescribed gauge transitions. Twisting by ordinary characters and
multiplying two genuine characters give the two product laws of Theorem
3.4.3, p. 1244. Uniqueness expresses the independence argument in its
proof on p. 1246. No functoriality under a change of signed set is part
of this statement.
