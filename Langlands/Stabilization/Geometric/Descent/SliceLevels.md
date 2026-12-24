# Adelic conjugators and the levels on a rational slice

In Arthur, *A stable trace formula II. Global descent formulas*, §1,
(1.4)–(1.5), the unipotent coefficient is taken at the level obtained by
intersecting the descendant with a conjugate of the ambient level. This
module compares the conjugator in a bounded rational representative with the
finite-support lift used in `InvariantTerm.DescendantLevels`.

`adelicLevels_of_integral` deduces the adelic property from containment of
the integral levels almost everywhere. For a bounded semisimple lift, assume
that $S$ contains the archimedean places, the ambient levels $K_v$ are
hyperspecial away from $S$ and the family is adelic. Let $g$ conjugate the
lift into the levels away from $S$.

`GlobalDescendant.exists_levelLift` replaces $g_v$ by $1$ whenever $g_v$
already belongs to $K_v$. The resulting tuple is $1$ almost everywhere,
so `restricted_integralLevels` realizes it by an adelic point. For every
local element $u$, the condition $g_v u g_v^{-1}\in K_v$ is unchanged,
since conjugation by a member of a subgroup preserves the subgroup. Applying
this first to the semisimple element and then to the image of every point
of the descendant proves the quotient lift condition by `levelLifts_eq`
and equality of the pulled-back levels by `mem_levels`. Equality holds even
at places in $S$.

`InvariantSliceData.descendantLevels` thus uses the original level family
on the rational slice. Hyperspeciality of this family outside $S$ and the
unipotent representative systems remain explicit inputs. Independently,
`GlobalDescendant.character_trivial_iff` uses the equality of the adelic
characters on the same torus to identify their triviality conditions on
bounded subgroups outside $S$.
