# Simultaneous finite observations of unitary classes

The ordinary coefficient sum in Arthur, *A stable trace formula I*,
§3, pp. 45–46, (3.11)–(3.12), involves equivalence classes of
representations. To separate coefficients in the distributional
comparison of §10, pp. 144–146, Proposition 10.7, it is useful to
prescribe the effects of a single linear combination of group elements
on several finite-dimensional compressions. This auxiliary result
extends the projection argument of `UnitaryFiniteTupleDensity` to
several unitary classes.

Let $r$ label pairwise distinct `UnitaryClass` values of a group $G$
with a topology. `Space` uses each model's closed irreducible
subrepresentation. `action` restricts the isometric group operators
to that space. For a finite index type and an arbitrary list of labels
$l_i$, possibly with repetitions, `Tuple` is the finite Hilbert sum
of the corresponding spaces. `joint` acts by the same group element
everywhere. `diagonal` applies a bounded linear operator $T_a$ chosen
separately for each label $a$, using the same operator on all copies
of that label.

`joint_closure` places the tuple $(T_{l_i} x_i)_i$ in the closed
linear span of the joint orbit of $x$. The span is invariant, so its
orthogonal projection commutes with the group. Each block of the
projection intertwines the corresponding representations. For equal
labels the bounded Schur lemma makes the block scalar. For different
labels a nonzero block would give a unitary equivalence by
`exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner`, contradicting
injectivity of $r$. Hence the projection commutes with every such
diagonal operator. It fixes $x$ and thus fixes the prescribed tuple.

For `observe`, let $q$ be a continuous linear map into a finite-dimensional
complex normed space. If the images of the orbit lie in a linear
subspace, the image of the prescribed tuple lies there too, since the
preimage is a closed subspace. In particular one can take the span of
the observed orbit. No choice of Hecke tests realizing those orbit
observations is part of the result.
