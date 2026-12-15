# Integral descent at one infinitesimal character

`characterGenerationReduction` proves `CharacterGenerationReductionStatement`.
It implements the integral triangular inversion of Vogan, *Representations
of Real Reductive Lie Groups* (1981), Lemma 6.6.6 and Proposition 6.6.7(c),
printed pp. 414–416, by ruling out a missing class with least squared
parameter norm. The positive chamber convention places the distinguished
simple factor at the end of the composition series.

## The descent

Fix a character $\xi$ and a submodule $L$ containing the classes of standard
modules with character $\xi$. As in the statement, assume each standard
module is admissible, of finite length and has some infinitesimal character.
Suppose that some simple class at $\xi$ is missing from $L$.
`irreducible_mem` applies `finite_representatives` to exactly those missing
objects. Choose one minimal parabolic pair for all their standard
presentations. Among the finitely many representatives select a $Y$ whose
chosen parameter has least squared trace norm, and take its standard module
$X$ with the canonical surjection onto $Y$.

The character of $X$ descends to $Y$, hence equals $\xi$ by uniqueness.
Thus $[X]$ belongs to $L$. For a simple quotient $Z$ of any proper stable
submodule of $X$, restriction and passage to the quotient give the same
character $\xi$. If $[Z]$ were missing, compose its quotient map with an
isomorphism to a chosen representative. `LanglandsSubquotientBoundStatement`
then gives that representative a strictly smaller squared norm than the one
chosen for $Y$, contradicting minimality. By `quotient_mem` the composition
series identity now places $[Y]$ in $L$, another contradiction.

## The two conclusions

For each simple module take its character from
`GKModule.irreducibleGKInfinitesimalCharacter` and apply the descent with
$L$ the integral span of the members of `S` having that character. Every
standard module of this character belongs to that span by the hypothesis
on `S`. `finite_expansion` converts membership into the prescribed sum over
`Fin n`, retaining the common character of every term. Enlarging to the
span of all members of `S` gives the class of every simple module, so
`eq_top_of_irreducibles` proves generation of the entire group.
