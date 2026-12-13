# Transport of the Iwasawa weight

This comparison is derived from the Iwasawa factorization and the trace
definition of $\rho$. It prepares the restriction of Schwartz functions
to the identity component in the vanishing argument of Wallach,
*Real Reductive Groups I* (1988), §7.6.6, printed p. 257.

Suppose $i:H\to G$ takes the chosen compact subgroup into $K$, and
$E:\mathfrak h\simeq\mathfrak g$ is a Lie algebra isomorphism identifying
the two noncompact Cartan summands. Assume that for $k\in K$,
$k i(\exp X)=\exp(E X)k$ for every $X$. Given Iwasawa coordinates $d$
on $G$, `pullbackIwasawaSplit` takes the inverse image of their split
subalgebra under $E$. The inverse image of the regular direction has
the same centralizer property, proving regularity and maximality of the
abelian subspace. This gives coordinates $e$ on $H$.

The isomorphism carries each positive eigenspace of the adjoint of the
regular direction to its counterpart, hence identifies the nilpotent
spaces. It conjugates the adjoint actions on these spaces, so invariance
of trace gives $\rho_d(E X)=\rho_e(X)$ for split $X$. Moving $k$ through
the two exponential factors of $i(x)$ now identifies the exponential
weights $w_d(k i(x))=w_e(x)$ in `exists_iwasawaWeight_transport`.
