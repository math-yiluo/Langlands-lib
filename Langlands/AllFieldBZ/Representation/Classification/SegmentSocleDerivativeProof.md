# Derivatives of a segment socle over local fields

`Langlands.AllFieldBZ.Classification.segmentSocleDerivative` proves
`SegmentSocleDerivativeStatement.{uF,uV}`. Over any nonarchimedean local
field package `F` with topological data `T`, any continuous, nontrivial
unitary additive character \(\psi\) of \(F\) (the Lean type
`Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter`, whose fields require
continuity and nontriviality), any segment \(\Delta\) of length \(m\) and cuspidal
rank \(r\) (so of degree \(n=mr\)) and any actual socle \(\pi\) of
\(\Delta\) (`IsSegmentSocle`), it proves three clauses:

1. for \(0<k\le n\) with \(k\ne r\), the \(k\)-th derivative of \(\pi\)
   has a subsingleton carrier;
2. if \(m=1\), the \(r\)-th derivative of \(\pi\) has complex dimension one;
3. if \(m\ge 2\), the \(r\)-th derivative of \(\pi\), transported along
   \(n-r=(m-1)r\) by `generalLinearRankCast`, is an actual socle of the
   segment with the same base and length \(m-1\), that is, of \(\Delta\)
   with its last member removed.

All derivatives are `generalLinearDerivative T ψ`, and the top derivative
of a representation of \(\mathrm{GL}_b\) is `topDerivative T ψ b`.

## Dependencies

The theorem is `segmentSocleDerivative_of_jacquet` applied to two Library
results:

- `segmentSocleTopDerivativeVanishing`, which proves
  `SegmentSocleTopDerivativeVanishingStatement`: the top derivative of an
  actual socle of a segment of length at least two is subsingleton;
- `divisibleBlockSegmentJacquet F T`, which proves
  `DivisibleBlockSegmentJacquetStatement F T`: for a block shape \(B\) of
  \(n\) whose sizes are all divisible by \(r\), the normalized Jacquet
  module of an actual socle along \(B\) is equivalent to an external tensor
  of actual socles of the consecutive subsegments of \(\Delta\) with
  \(B_i/r\) members each, in increasing order.

The proof also uses:

- `SegmentSingleton.isSupercuspidal_of_isSegmentSocle_length_one`: an
  actual socle of a segment of length one is supercuspidal;
- `supercuspidalDerivatives`: an irreducible supercuspidal representation
  of \(\mathrm{GL}_{N}\), \(N>0\), has a top derivative of dimension one;
- `CuspidalSupport.glCuspidalTensor` and
  `CuspidalSupport.uniformJacquetVanishing`: the external tensor of
  irreducible supercuspidal blocks of size \(r\) is quasicuspidal on the
  Levi subgroup, and the normalized Jacquet module of any subquotient of
  its normalized induction vanishes along a shape with a block size not
  divisible by \(r\);
- the two-block comparison lemmas of the module
  `Langlands.AllFieldBZ.Representation.Derivative.TwoBlockDerivativeComparison`:
  `subsingleton_derivative_of_jacquet`,
  `subsingleton_derivative_of_twoBlockJacquet` and
  `derivative_iso_first_of_twoBlockJacquet`.

## The implemented argument

Fix \(\pi\) and write \(r=\Delta.\mathrm{rank}\), \(n=\Delta.\mathrm{degree}\).

**Singleton dimension (clause 2).** The private lemma
`topOrder_finrank_singleton` shows that for \(m=1\) the derivative of
order \(n\) has dimension one: \(\pi\) is irreducible as a socle,
supercuspidal by `isSupercuspidal_of_isSegmentSocle_length_one`, and
`supercuspidalDerivatives` (applied after writing the positive degree as
\(N+1\)) gives the dimension. Since \(m=1\) gives \(r=n\), the order-\(r\)
derivative is the order-\(n\) derivative.

**Top order, \(k=n\) (clause 1).** If \(k=n\ne r\), then \(m\ne 1\), so
\(m\ge 2\) and `segmentSocleTopDerivativeVanishing` applies directly.

**Proper orders, \(0<k<n\), \(k\ne r\) (clause 1).** The private lemma
`proper_derivative_vanish` uses the two-block shape
\(C=(n-k,k)\) (`BlockShape.ofPair`).

- If \(r\nmid k\): the socle hypothesis gives a representative \(A\) of the
  segment base and an embedding \(j\) of \(\pi\) into the normalized
  induction of the external tensor \(\tau\) of the segment factors
  `segmentFactor Δ A` along the uniform shape \((r,\dots,r)\). So \(\pi\)
  is a subquotient of that induction. `glCuspidalTensor` shows \(\tau\) is
  quasicuspidal, and `uniformJacquetVanishing` (at the second block of
  \(C\), of size \(k\)) shows that the normalized Jacquet module of
  \(\pi\) along \(C\) vanishes. `subsingleton_derivative_of_jacquet` turns
  this into vanishing of the \(k\)-th derivative.
- If \(r\mid k\), write \(k=qr\). Then \(r\mid n-k\), and
  `divisibleBlockSegmentJacquet` gives segments \(\Gamma_0,\Gamma_1\) with
  degrees \(n-k\), \(k\), socles \(A_0,A_1\) of them, and an equivalence of
  the normalized Jacquet module of \(\pi\) along \(C\) with
  \(A_0\otimes A_1\). The length of \(\Gamma_1\) is \(k/r=q\). Here
  \(q\ne 0\) because \(k>0\), and \(q\ne 1\) because \(k\ne r\); so
  \(\Gamma_1\) has length at least two and
  `segmentSocleTopDerivativeVanishing` makes the top derivative of
  \(A_1\) vanish (after the rank cast along \(\deg\Gamma_1=k\), handled by
  the private lemma `topDerivative_subsingleton_of_cast`).
  `subsingleton_derivative_of_twoBlockJacquet` then makes the \(k\)-th
  derivative of \(\pi\) vanish.

**Order \(r\) for \(m\ge 2\) (clause 3).** The private lemma
`derivative_at_cuspidal_rank` uses the shape \(C=(n-r,r)\), where
\(n-r=(m-1)r>0\). Both blocks are divisible by \(r\), so
`divisibleBlockSegmentJacquet` gives \(\Gamma_0,\Gamma_1\), socles
\(A_0,A_1\) and \(J_C(\pi)\cong A_0\otimes A_1\). The segment \(\Gamma_1\)
has length \(r/r=1\), so `topOrder_finrank_singleton` and the private
lemma `topDerivative_finrank_of_cast` give
\(\dim \mathrm{topDerivative}(A_1)=1\).
`derivative_iso_first_of_twoBlockJacquet` gives an isomorphism of the
cast \(r\)-th derivative of \(\pi\) with \(A_0\). The segment \(\Gamma_0\)
has length \((n-r)/r=m-1\) and base the member of \(\Delta\) at index
\(0\), which is the base of \(\Delta\); the private lemma
`segment_eq_of_base_length` identifies \(\Gamma_0\) with
\(\langle\Delta.\mathrm{base},m-1\rangle\). Finally
`isSegmentSocle_of_rankIso` transports the socle property of \(A_0\)
across the isomorphism and the rank casts, using
`Langlands.Classification.IsIrreducibleSocle.of_targetEquiv`.

## Source

The result is Zelevinsky (1980), Theorem 3.5, printed p. 182: exactly one
positive derivative of \(\langle\Delta\rangle\) is nonzero, and it equals
\(\langle\Delta^-\rangle\), where \(\Delta^-=\Delta\setminus\{\rho'\}\)
removes the last member (and \(\langle\varnothing\rangle\) is the trivial
representation of \(\mathrm{GL}_0\), a line). The derivative conventions
are those of Proposition 3.7, printed p. 182. Zelevinsky deduces the
theorem in 3.10 from Proposition 3.4 (the Jacquet modules of
\(\langle\Delta\rangle\), printed p. 181), Proposition 3.8 and Lemma 3.9
(printed p. 183). The Lean proof follows the same ingredients, in the
two-block form above: divisibility vanishing and the divisible-block
Jacquet formula play the role of Proposition 3.4, the two-block
comparison lemmas the role of Propositions 3.7–3.8, and the top derivative
vanishing the role of Lemma 3.9. For a singleton the line is the top
derivative of a supercuspidal representation, Bernstein–Zelevinsky (1977),
§4.4, printed p. 454, as recorded in `supercuspidalDerivatives`.

[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`
- `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`
