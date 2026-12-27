# Finite interpolation by compactly supported functions

Arthur, *A stable trace formula I*, §§1–3, pp. 13–15, 24–26, 38–39
and 45–46, uses integrated actions of test functions to evaluate the
ordinary spectral terms. A useful step for distinguishing the labels
of (3.11)–(3.12) in a distributional comparison as in §10, pp. 144–146,
Proposition 10.7, is to interpolate operators after compression.
This derivation concerns the full space of compactly supported
continuous functions on the group.

Let $G$ be a group with a second countable locally compact Hausdorff
topology and its Borel measurable structure. Take a measure $dg$ finite
on compact sets and positive on nonempty open sets. Let the labels
$a$ index distinct unitary classes $r(a)$ and fix a finite-dimensional
subspace $V_a$ in each model's irreducible space. `compact` takes a
function $f$ to the restrictions of the integrated actions followed
by orthogonal projection $P_a$ onto $V_a$. Thus its value on $v\in V_a$
is
$$
  \int_G f(g)\,P_a r(a)(g)v\,dg.
$$
The formula follows from `UnitaryModel.integrated_apply` by commuting
the bounded projection with integration. No normalization of $dg$
beyond the given measure enters this formula.

`compact_interpolate` gives one $f$ realizing arbitrary endomorphisms
of these spaces on any prescribed finite set of labels.

First, `mem_of_integrals` considers a continuous function $F$ into a
finite-dimensional complex normed space. If every integral of $fF$
lies in a subspace, so does every $F(x)$. Otherwise choose a linear
functional vanishing on the subspace and nonzero at $F(x)$. Write
$p$ for its composition with $F$. Take $f=b\overline p$ with $b$ a
nonnegative continuous compactly supported function equal to one at
$x$. Applying the functional gives zero, while the integral of
$b|p|^2$ is positive by continuity and the open-set hypothesis.

For `compact_translates`, observe the compressed group actions on
finite bases of all the chosen spaces. This tuple is continuous.
Its integrals against compact tests lie in the subspace of tuples
obtained by evaluating `compact` on those bases. The preceding lemma
puts every group observation in the same subspace. Equality on the
bases gives `Translates`, and `Translates.interpolate` proves the
claim. Passing from these functions to a prescribed Hecke test space
requires further hypotheses.
