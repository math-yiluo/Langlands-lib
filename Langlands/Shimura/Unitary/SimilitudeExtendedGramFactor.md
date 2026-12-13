# Gram factorization over an extension of the ground field

Let $M/k$ be quadratic and $B$ a finite dimensional central simple algebra over $M$ with an involution inducing the nonidentity automorphism of $M/k$. Let $L/k$ be a finite extension of number fields such that $L\otimes_k M$ is a field.

`ExtendedGramFactor` states that a symmetric unit of $L\otimes_k B$ is of the form $xx^*c$ with $c\in L^\times$ if it has this form after extending coefficients along $L\to L\otimes_k\mathbb A_k$. The scalar in the hypothesis may be any unit of the latter coefficient ring.

This is the extension-field version of the Gram factorization in `SchemeModel.exists_similitudeGramFactor`. It isolates the Hasse principle used to realize twisted coordinates in the similitude setting of the fibre calculation in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. **61** (1990), pp. 285–286, (6.6)–(6.11). The formulation in terms of coefficient tensors is derived from the Gram description of similitudes.
