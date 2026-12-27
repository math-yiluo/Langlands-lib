# Finite interpolation from compressed group translates

For the ordinary unitary classes in Arthur, *A stable trace formula I*,
§3, pp. 45–46, (3.11)–(3.12), it is useful to have test operators with
full image and distinct kernels after compression. These properties
enter the separation criterion `MatrixIdentification` motivated by the
distributional formulas of §10, pp. 144–146, Proposition 10.7. The
following sufficient condition is derived from `UnitaryOrbit`.

Let $r$ inject the labels into the unitary dual. In the irreducible
space of each label $a$ take a finite-dimensional subspace $V_a$,
with orthogonal projection $P_a$. Let the action $R_a$ of a complex
test space be linear with values in the endomorphisms of $V_a$.
`Translates` on a finite set $s$ means that for each group element $g$
one test gives $P_a r(a)(g)|_{V_a}$ simultaneously for $a\in s$.
The test can depend on $s$ and $g$.

`Translates.interpolate` realizes any prescribed family of endomorphisms
on $s$ by a single test. Extend each prescribed endomorphism to the
Hilbert space by first projecting to $V_a$ and then including the
output. Form a tuple of all basis vectors of all $V_a$ for $a\in s$.
Take as observation the coordinatewise projection to those spaces.
The observations of the group orbit lie in the image of the linear
map evaluating tests on the tuple. `UnitaryOrbit.observe` puts the
prescribed observation in the same image. Equality on basis vectors
gives equality of operators.

On a singleton this proves surjectivity. On a pair of distinct
labels the identity at the first label and zero at the second give
distinct kernels whenever the first space has positive dimension.
The argument allows zero-dimensional spaces and does not require a
uniform dimension bound or a test algebra structure. Realizing the
compressed translates remains a hypothesis.
