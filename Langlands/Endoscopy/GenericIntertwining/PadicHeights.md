# Determinant heights and restricted coroots over a p-adic field

`ArthurNormalization.PadicHeights` collects two properties of the same
family of block weights $w_i$. They are used to vary the inducing
data in the comparison of intertwining operators in AGIKMS, Theorem
1.8.1 and §§2.1–2.3.

* For parameters $q_F,t$ satisfying [the torus conditions](PadicTorus.md),
  the weights lie in the split center. For every split central $x$ there
  is a Levi element read as $x(t)$ on which the unramified character of
  parameter $s$ equals
  $$\exp\left(-\log(q_F)\sum_i s_i\langle w_i,x\rangle\right).$$
  The same $q_F$ and $t$ work for the torus generation and character
  calculations. The character itself is defined using $q$, which can
  be a nontrivial power of $q_F$.
* Each nonzero restriction $\beta$ of a coroot satisfies
  $\beta(w_i)\ne 0$ for some $i$.

For the general linear group, `linear` uses the
[determinant exponents](LinearExponents.md). The level of the flag
is the sum of the block indicators with coefficients $-j$, numbering
blocks from zero. Thus `detect_of_level` gives the second property,
including when the indexing set is empty.

For split types B and C, unitary groups, and the connected and full
even orthogonal models, `splitBC`, `unitary`, `even` and `even_full`
combine [the signed weights and their detection property](ClassicalBlockTwistsProof.md)
with the corresponding torus results. They assume
[`ClassicalSignedExponentStatement`](ClassicalSignedExponentStatement.md).
The full orthogonal case also assumes `Even.FullParabolicStatement`.

For a countable collection of parabolics, `dense` applies the
[regular direction theorem](RegularDirections.md) under its meromorphy,
flat extension and Iwasawa hypotheses. Each positive weight comes from
a coroot and survives deletion of zero. Detection therefore gives a
nonzero coefficient of its linear form. The real directions for which
all these forms are nonzero and the line entries satisfy `CurveEntries`
are dense.
