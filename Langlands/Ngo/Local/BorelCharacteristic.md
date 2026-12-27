# Toral components in a Borel Lie algebra

`Langlands.Ngo.Local.BorelCharacteristicStatement` concerns a split pinned
affine group over an algebraically closed field and a characteristic map
in the sense of `IsCharacteristicMap`. Write $\mathfrak u$ for the Lie
algebra of the positive unipotent radical. For $\xi$ in the Lie algebra
of the pinned torus and $z\in\mathfrak u$, one has
$$
\chi(\xi+z)=\chi(\xi).
$$
Here `toralVector` embeds the toral tangent in the ambient Lie algebra.
For each Lie element $X$ the set of $\xi$ with $\chi(\xi)=\chi(X)$ is
finite.

This is an auxiliary result for the finiteness over the regular locus
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 3.7.1, pp. 46–47. The first assertion extends the single
homogeneous term in `PrincipalToralInvariantsStatement` to all positive
grades by contraction along the grading cocharacter. The second comes
from the finite toral quotient in `ToralCoverFiniteStatement`. Neither
assertion requires regularity of $X$.
