# The Lie equivalence induced by a finite central covering

Let $p:H\to G$ be a finite central covering between two linear real
reductive groups. `IsFiniteCentralCover.lieEquiv` is the real Lie algebra
isomorphism $D$ determined by
$$p(\exp_H X)=\exp_G(DX).$$
It intertwines $\operatorname{Ad}(h)$ and $\operatorname{Ad}(p(h))$.
This construction supplies the infinitesimal identification used in
descent along a finite cover, as in Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 9.20, printed p. 311. For the covering
setting compare Wallach, *Real Reductive Groups I* (1988), §2.1.1,
printed p. 42. The construction here uses both linear realizations and
the given topological covering.

The proof represents a continuous one-parameter subgroup in the ambient
algebra by `exists_exp_of_continuous_add_mul`. Its generator belongs to
the real Lie algebra by the exponential description of that algebra.
Differentiating at zero proves uniqueness. Apply this to
$t\mapsto p(\exp_H(tX))$ to define $DX$. Reparametrization gives scalar
linearity. The Lie–Trotter formula, transported from the ambient algebra
by the embedding of each group, gives additivity by uniqueness of limits.
Conjugating one-parameter subgroups gives adjoint equivariance, whose
derivative gives bracket preservation.

Two generators with the same image give lifts of the same exponential
curve starting at the identity. Uniqueness of lifts and then of generators
gives injectivity. Conversely the continuous lift `coverExp` on each
line is a one-parameter subgroup by its law on commuting directions.
Its generator maps to the prescribed vector, proving surjectivity.

For `IsCompactCartanCover`, uniqueness of generators identifies the
restriction of $D$ with the supplied Cartan equivalence. Membership in
the compact Lie algebra is equivalent to membership of every exponential
on the line in the maximal compact subgroup. For the reverse implication
differentiate $u(t)^\dagger u(t)=1$ at zero. The preimage condition on
maximal compacts now identifies the two compact Lie algebras under $D$.
