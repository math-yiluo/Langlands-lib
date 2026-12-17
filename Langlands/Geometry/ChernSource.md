# The tensor unit and the source of the rational Chern class

In the proof of Ngô, Proposition 7.5.1 (§7.5, printed p. 122), cup product
with a hyperplane class acts on cohomology with algebraic ℓ-adic
coefficients. The class constructed in `RationalChern` starts with the
free module on the constant integer sheaf. `ChernSourceStatement` is an
auxiliary comparison that allows this class to be viewed as a class from
the tensor unit.

Fix a prime ℓ. On a scheme $X$ let $R_X$ be the condensed coefficient ring
and $F_X$ the free $R_X$-module functor. The tensor unit for abelian sheaves
is the sheafification of the constant integer presheaf. The right unitor
thus gives `basic`, an isomorphism from $F_X(\mathbf Z_X)$ to the regular
module. Its compatibility with the action follows by the unit and
associativity laws for the tensor product.

For a common normalization let $p:X\to S$ be the unique map to the terminal
scheme. Starting with the module tensor unit on $X$, use the inverse of
the unit comparison for $p^*$, then pull back the inverse of `basic` on
$S$, and finally apply `RationalChern.pullSource` for $p$. Call the
resulting map $e_X:\mathbf 1_X\to F_X(\mathbf Z_X)$ `generator`.

The statement asserts that every $e_X$ is an isomorphism. For every
scheme morphism $g:X\to Y$, applying $g^*$ to $e_Y$ and then using the
free module source comparison gives the unit comparison for $g^*$
followed by $e_X$. No hypothesis on the Kummer sequence is needed here.
